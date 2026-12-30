import { cubicleId } from "./cubicle-worker";
import { createHmac, randomUUID } from "node:crypto";
import { z } from "zod";
import {
  githubLoginSchema,
  recordsSchema,
  competitionIncumbent, competitionTrackSchema, type CompetitionTrack,
  submissionSchema,
} from "@/lib/challenge";
import { RECORDS_BRANCH, RECORDS_REPOSITORY } from "@/lib/github-promotion";
import {
  isSubmissionArchiveConfigured,
  sealSubmissionArchive,
  sealVerifierLog,
  type RetainedVerifierOutput,
  submissionArchivePath,
  verifierLogPath,
} from "@/lib/submission-archive";
import { verifierFeedbackSchema } from "@/lib/verifier-feedback";

const GITHUB_API = "https://api.github.com";
const GITHUB_API_VERSION = "2026-03-10";
export const SUBMISSION_QUEUE_BRANCH = "automation-queue";
export const SUBMISSION_QUEUE_PATH = "runtime/submission-queue.json";
export const MAX_DAILY_SUBMISSIONS = 5;
export const MAX_QUEUED_SUBMISSIONS = 100;
export const MAX_COMPLETED_RECEIPTS = 200;
const MAX_CAS_ATTEMPTS = 8;

const shaSchema = z.string().regex(/^[0-9a-f]{40}$/);
const digestSchema = z.string().regex(/^[0-9a-f]{64}$/);
const sandboxIdSchema = z
  .string()
  .min(10)
  .max(160)
  .regex(/^[A-Za-z0-9-]+$/);
const utcDaySchema = z.string().regex(/^\d{4}-\d{2}-\d{2}$/);
const MAX_RECOVERED_JOB_IDS = 8;
// Admin recovery restages the active proof under a new job ID. Earlier IDs are
// kept as aliases so the submitter's signed handle still resolves to the job
// and, after completion, to its receipt.
const recoveredJobIdsSchema = z
  .array(z.string().uuid())
  .max(MAX_RECOVERED_JOB_IDS)
  .optional();

const boatJobSchema = z.object({
  memoryReplayOf: z.string().uuid().optional(),
  checkerReplayOf: z.string().uuid().optional(),
  setupLease: z.number().int().positive().optional(),
  retryAt: z.number().int().nonnegative().optional(),
  setupIssue: z.string().max(160).optional(),
  assignedAt: z.number().int().positive().optional(),
  stagedAt: z.number().int().positive().optional(),
  lastProviderStatus: z.number().int().min(100).max(599).optional(),
  retiredWorkerId: z.string().regex(/^bx_[23456789abcdefghjkmnpqrstuvwxyz]{8}$/).or(cubicleId).optional(),
  allocationPinned: z.literal(true).optional(),
  baseCommitSha: shaSchema,
  track: competitionTrackSchema.optional(),
  previousRecordId: z.string().min(1).max(160),
  issuedAt: z.number().int().positive(),
  startedAt: z.number().int().positive().optional(),
  workerId: z.string().regex(/^bx_[23456789abcdefghjkmnpqrstuvwxyz]{8}$/).or(cubicleId).optional(),
  uploaded: z.literal(true).optional(),
}).strict();

export const queuedVerificationJobSchema = z
  .object({
    sandboxId: sandboxIdSchema,
    jobId: z.string().uuid(),
    proofDigest: digestSchema,
    ownerKey: digestSchema,
    submissionKey: digestSchema,
    enqueuedAt: z.string().datetime({ offset: true }),
    recoveredJobIds: recoveredJobIdsSchema,
    boat: boatJobSchema.optional(),
  })
  .strict();

export const queueCompletionReceiptSchema = z
  .object({
    jobId: z.string().uuid(),
    proofDigest: digestSchema,
    outcome: z.enum(["rejected", "promoted", "superseded", "publication-blocked"]),
    promotionStatus: z.enum(["promoted", "already-promoted"]).nullable(),
    message: z.string().min(1).max(2_000).nullable(),
    feedback: verifierFeedbackSchema.optional(),
    evidenceUrl: z.url().max(1_000).nullable(),
    completedAt: z.string().datetime({ offset: true }),
    recoveredJobIds: recoveredJobIdsSchema,
    // An encrypted verifier log for this job exists at verifierLogPath(jobId).
    logArchived: z.literal(true).optional(),
    firstAttemptLogId: z.string().uuid().optional(),
  })
  .strict()
  .superRefine((receipt, context) => {
    if (receipt.outcome === "promoted" && !receipt.promotionStatus) {
      context.addIssue({
        code: "custom",
        message: "Promoted queue receipts require a promotion status",
      });
    }
    if (receipt.outcome !== "promoted" && receipt.promotionStatus) {
      context.addIssue({
        code: "custom",
        message: "Only promoted queue receipts may have a promotion status",
      });
    }
    if (receipt.outcome !== "rejected" && receipt.feedback) {
      context.addIssue({
        code: "custom",
        message: "Only rejected queue receipts may include verifier feedback",
      });
    }
  });

export const submissionQueueStateSchema = z
  .object({
    schemaVersion: z.union([z.literal(1), z.literal(2), z.literal(3)]),
    active: queuedVerificationJobSchema.nullable(),
    pending: z.array(queuedVerificationJobSchema).max(MAX_QUEUED_SUBMISSIONS),
    completed: z.array(queueCompletionReceiptSchema).max(MAX_COMPLETED_RECEIPTS),
    daily: z
      .object({
        day: utcDaySchema,
        attempts: z.record(digestSchema, z.number().int().min(0).max(MAX_DAILY_SUBMISSIONS)),
      })
      .strict(),
  })
  .strict()
  .superRefine((state, context) => {
    const jobs = state.active ? [state.active, ...state.pending] : state.pending;
    if (jobs.length > MAX_QUEUED_SUBMISSIONS) {
      context.addIssue({
        code: "custom",
        message: "The formal verification queue exceeds its capacity",
      });
    }
    const jobIds = new Set<string>();
    const sandboxIds = new Set<string>();
    const submissionKeys = new Set<string>();
    for (const job of jobs) {
      if (jobIds.has(job.jobId)) {
        context.addIssue({ code: "custom", message: "Queue job IDs must be unique" });
      }
      if (sandboxIds.has(job.sandboxId)) {
        context.addIssue({ code: "custom", message: "Queue sandbox IDs must be unique" });
      }
      if (submissionKeys.has(job.submissionKey)) {
        context.addIssue({ code: "custom", message: "Queued record names must be unique" });
      }
      jobIds.add(job.jobId);
      sandboxIds.add(job.sandboxId);
      submissionKeys.add(job.submissionKey);
    }
    const completedIds = new Set<string>();
    for (const receipt of state.completed) {
      if (jobIds.has(receipt.jobId) || completedIds.has(receipt.jobId)) {
        context.addIssue({ code: "custom", message: "Queue receipt IDs must be unique" });
      }
      completedIds.add(receipt.jobId);
    }
  });

export type QueuedVerificationJob = z.infer<typeof queuedVerificationJobSchema>;
export type QueueCompletionReceipt = z.infer<typeof queueCompletionReceiptSchema>;
export type SubmissionQueueState = z.infer<typeof submissionQueueStateSchema>;

const MAX_PARALLEL_BOARDS = 3;
export function orderedJobs(state: SubmissionQueueState): QueuedVerificationJob[] {
  return state.active ? [state.active, ...state.pending] : [...state.pending];
}

function boardOf(job: QueuedVerificationJob): CompetitionTrack {
  return job.boat?.track ?? "critical-line";
}

// Keep the first job per board in order, even while it waits for the large slot.
// Legacy jobs are a barrier. They do not have the Boat isolation contract.
export function runnableJobs(state: SubmissionQueueState): QueuedVerificationJob[] {
  if (!state.active) return [];
  const running: QueuedVerificationJob[] = [];
  const seen = new Set<CompetitionTrack>();
  let large = false;
  for (const job of orderedJobs(state)) {
    if (!job.boat) {
      if (!running.length) running.push(job);
      break;
    }
    const board = boardOf(job);
    if (seen.has(board)) continue;
    seen.add(board);
    if (job.boat.memoryReplayOf) {
      if (large) continue;
      large = true;
    }
    running.push(job);
    if (running.length === MAX_PARALLEL_BOARDS) break;
  }
  return running;
}

function withJobs(state: SubmissionQueueState, jobs: QueuedVerificationJob[]): SubmissionQueueState {
  return { ...state, active: jobs[0] ?? null, pending: jobs.slice(1) };
}

function queuePosition(state: SubmissionQueueState, job: QueuedVerificationJob): number {
  if (runnableJobs(state).some(active => active.jobId === job.jobId)) return 0;
  const jobs = orderedJobs(state);
  const ahead = jobs.slice(0, jobs.findIndex(entry => entry.jobId === job.jobId));
  if (!job.boat) return ahead.length;
  let blockers = 0;
  for (const [index, entry] of ahead.entries()) {
    if (!entry.boat) blockers = index + 1;
    else if (boardOf(entry) === boardOf(job) || (job.boat.memoryReplayOf && entry.boat.memoryReplayOf)) blockers++;
  }
  return Math.max(1, blockers, ahead.length - MAX_PARALLEL_BOARDS + 1);
}

function updateLiveJob(state: SubmissionQueueState, originalId: string, replacement: QueuedVerificationJob) {
  return withJobs(state, orderedJobs(state).map(job => job.jobId === originalId ? replacement : job));
}

export type QueueJobInput = {
  boat?: Pick<z.infer<typeof boatJobSchema>, "baseCommitSha" | "previousRecordId" | "issuedAt" | "track">;
  sandboxId: string;
  jobId: string;
  proofDigest: string;
  submissionId: string;
};

export type QueueArchiveInput = {
  manifest: string;
  solution: string;
};

export type ActiveQueueJobReplacement = Pick<
  QueueJobInput,
  "sandboxId" | "jobId" | "proofDigest"
>;

export type QueueAdmission = {
  job: QueuedVerificationJob;
  position: number;
  dailyUsed: number;
  dailyLimit: number;
  shouldStart: boolean;
};

export type QueueInspection =
  | { status: "active"; position: 0; job: QueuedVerificationJob }
  | { status: "queued"; position: number; job: QueuedVerificationJob }
  | { status: "completed"; receipt: QueueCompletionReceipt }
  | { status: "missing" };

export type OwnerQueueInspection =
  | { status: "active"; position: 0; job: QueuedVerificationJob }
  | { status: "queued"; position: number; job: QueuedVerificationJob }
  | { status: "missing" };

export type QueueAdvance = {
  advanced: boolean;
  additionalNext?: QueuedVerificationJob[];
  next: QueuedVerificationJob | null;
  receipt: QueueCompletionReceipt | null;
};

export type QueueCompletionInput = Omit<
  QueueCompletionReceipt,
  "jobId" | "proofDigest" | "completedAt"
> & { completedAt?: string };

type FetchImplementation = typeof fetch;
type QueueOptions = {
  githubId?: string;
  token?: string;
  ownerSecret?: string;
  archiveKey?: string;
  fetchImplementation?: FetchImplementation;
  now?: Date;
};

type CommitFile = {
  path: string;
  content: string;
};

type QueueMutation<T> = {
  state: SubmissionQueueState;
  result: T;
  changed: boolean;
  // Extra files written, and paths removed, in the same commit as the state.
  files?: CommitFile[];
};

export class DailySubmissionLimitError extends Error {
  constructor(public readonly retryAt: string, public readonly limit: number) {
    super(`This GitHub account may submit at most ${limit} proofs per UTC day`);
    this.name = "DailySubmissionLimitError";
  }
}

export class SubmissionQueueFullError extends Error {
  constructor() {
    super("The formal verification queue is currently full");
    this.name = "SubmissionQueueFullError";
  }
}

export class SubmissionAlreadyQueuedError extends Error {
  constructor() {
    super("That record name is already queued for verification");
    this.name = "SubmissionAlreadyQueuedError";
  }
}

// A lost PATCH acknowledgement does not prove that queue admission failed.
// Callers must preserve the sandbox until durable state can be reconciled.
export class QueueCommitUncertainError extends Error {
  constructor() {
    super("Queue admission could not be confirmed. Check your active submissions before retrying.");
    this.name = "QueueCommitUncertainError";
  }
}

class QueueGitHubError extends Error {
  constructor(
    message: string,
    public readonly status: number,
  ) {
    super(message);
    this.name = "QueueGitHubError";
  }
}

const objectShaSchema = z.object({ sha: shaSchema }).passthrough();
const referenceSchema = z.object({ object: objectShaSchema }).passthrough();
const commitSchema = z
  .object({ sha: shaSchema, tree: objectShaSchema })
  .passthrough();

function utcDay(now: Date): string {
  return now.toISOString().slice(0, 10);
}

function nextUtcDay(now: Date): string {
  const next = new Date(Date.UTC(
    now.getUTCFullYear(),
    now.getUTCMonth(),
    now.getUTCDate() + 1,
  ));
  return next.toISOString();
}

function hmacKey(kind: "owner" | "account" | "submission", value: string, secret: string): string {
  return createHmac("sha256", secret)
    .update(`riemann-fail-queue-${kind}-v1\0`)
    .update(value.toLowerCase())
    .digest("hex");
}

export function historyOwnerKey(github: string, secret = requiredOwnerSecret({})): string {
  return hmacKey("owner", githubLoginSchema.parse(github), secret);
}

export function historyOwnerKeys(github: string, githubId?: string, secret = requiredOwnerSecret({})): string[] {
  const legacy = historyOwnerKey(github, secret);
  if (!githubId) return [legacy];
  const validId = z.string().regex(/^[1-9][0-9]{0,19}$/).parse(githubId);
  return [legacy, hmacKey("account", validId, secret)];
}

export function createEmptyQueueState(day: string): SubmissionQueueState {
  return submissionQueueStateSchema.parse({
    schemaVersion: 1,
    active: null,
    pending: [],
    completed: [],
    daily: { day, attempts: {} },
  });
}

function copyForDay(state: SubmissionQueueState, day: string): SubmissionQueueState {
  return {
    schemaVersion: 1,
    active: state.active ? { ...state.active } : null,
    pending: state.pending.map((job) => ({ ...job })),
    completed: state.completed.map((receipt) => ({ ...receipt })),
    daily:
      state.daily.day === day
        ? { day, attempts: { ...state.daily.attempts } }
        : { day, attempts: {} },
  };
}

export function enqueueQueueState(
  state: SubmissionQueueState,
  input: QueueJobInput,
  github: string,
  ownerSecret: string,
  now: Date,
  githubId?: string,
): QueueMutation<QueueAdmission> {
  const parsedState = submissionQueueStateSchema.parse(state);
  const login = githubLoginSchema.parse(github).toLowerCase();
  const day = utcDay(now);
  const next = copyForDay(parsedState, day);
  const owners = historyOwnerKeys(login, githubId, ownerSecret);
  const ownerKey = owners.at(-1)!;
  const submissionKey = hmacKey("submission", input.submissionId, ownerSecret);
  const existingJobs = next.active ? [next.active, ...next.pending] : next.pending;
  const existing = existingJobs.find((job) => job.jobId === input.jobId);
  const used = Math.max(...owners.map(key => next.daily.attempts[key] ?? 0));
  const dailyLimit = MAX_DAILY_SUBMISSIONS;
  if (existing) {
    if (
      existing.sandboxId !== input.sandboxId ||
      existing.proofDigest !== input.proofDigest ||
      existing.ownerKey !== ownerKey ||
      existing.submissionKey !== submissionKey
    ) {
      throw new Error("Queue retry does not match the admitted job identity");
    }
    return {
      state: next,
      changed: false,
      result: {
        job: existing,
        position: queuePosition(next, existing),
        dailyUsed: used,
        dailyLimit,
        shouldStart: false,
      },
    };
  }
  if (existingJobs.some((job) => job.submissionKey === submissionKey)) {
    throw new SubmissionAlreadyQueuedError();
  }
  if (used >= dailyLimit) {
    throw new DailySubmissionLimitError(nextUtcDay(now), dailyLimit);
  }
  if (existingJobs.length >= MAX_QUEUED_SUBMISSIONS) {
    throw new SubmissionQueueFullError();
  }

  const job = queuedVerificationJobSchema.parse({
    sandboxId: input.sandboxId,
    jobId: input.jobId,
    proofDigest: input.proofDigest,
    ownerKey,
    submissionKey,
    ...(input.boat ? {boat: input.boat} : {}),
    enqueuedAt: now.toISOString(),
  });
  next.daily.attempts[ownerKey] = used + 1;
  if (next.active) next.pending.push(job);
  else next.active = job;
  const position = queuePosition(next, job);
  const shouldStart = position === 0;
  return {
    state: submissionQueueStateSchema.parse(next),
    changed: true,
    result: {
      job,
      position,
      dailyUsed: used + 1,
      dailyLimit,
      shouldStart,
    },
  };
}

export function completeQueueState(
  state: SubmissionQueueState,
  jobId: string,
  completion: QueueCompletionInput,
  now = new Date(),
  logArchived = false,
  setupFailure = false,
): QueueMutation<QueueAdvance> {
  const parsed = submissionQueueStateSchema.parse(state);
  const existingReceipt = parsed.completed.find((receipt) => receipt.jobId === jobId);
  if (existingReceipt) {
    return {
      state: parsed,
      changed: false,
      result: { advanced: false, next: parsed.active, receipt: existingReceipt },
    };
  }
  const running = runnableJobs(parsed);
  const active = running.find(job => job.jobId === jobId);
  if (!active) {
    return {
      state: parsed,
      changed: false,
      result: { advanced: false, next: parsed.active, receipt: null },
    };
  }
  const receipt = queueCompletionReceiptSchema.parse({
    ...completion,
    jobId,
    proofDigest: active.proofDigest,
    completedAt: completion.completedAt ?? now.toISOString(),
    ...(active.recoveredJobIds
      ? { recoveredJobIds: active.recoveredJobIds }
      : {}),
    ...(logArchived ? { logArchived: true } : {}),
    ...(active.boat?.checkerReplayOf ? { firstAttemptLogId: active.boat.checkerReplayOf } : {}),
    ...(active.boat?.retiredWorkerId
      ? { firstAttemptLogId: active.boat.memoryReplayOf }
      : {}),
  });
  const survivors = running.filter(job => job.jobId !== jobId);
  const waiting = orderedJobs(parsed).filter(job => !running.some(activeJob => activeJob.jobId === job.jobId));
  let daily = parsed.daily;
  if (setupFailure && completion.outcome === "rejected" && active.boat && !active.boat.uploaded &&
      !active.boat.memoryReplayOf && !active.boat.checkerReplayOf &&
      utcDay(new Date(active.enqueuedAt)) === daily.day) {
    const used = daily.attempts[active.ownerKey] ?? 0;
    daily = { ...daily, attempts: { ...daily.attempts, [active.ownerKey]: Math.max(0, used - 1) } };
  }
  const updated = submissionQueueStateSchema.parse({
    ...withJobs(parsed, [...survivors, ...waiting]),
    daily,
    completed: [receipt, ...parsed.completed].slice(0, MAX_COMPLETED_RECEIPTS),
  });
  const [next, ...additionalNext] = runnableJobs(updated).filter(job => !survivors.some(other => other.jobId === job.jobId));
  return {
    state: updated,
    changed: true,
    result: { advanced: true, next: next ?? null, ...(additionalNext.length > 0 && { additionalNext }), receipt },
    files: [{
      path: `runtime/history/${active.ownerKey}/${receipt.completedAt}_${receipt.outcome}_${receipt.proofDigest}_${jobId}.json`,
      content: JSON.stringify(receipt),
    }],
  };
}

export function replaceActiveQueueState(
  state: SubmissionQueueState,
  expected: QueuedVerificationJob,
  replacement: ActiveQueueJobReplacement,
): QueueMutation<QueuedVerificationJob> {
  const parsed = submissionQueueStateSchema.parse(state);
  const active = runnableJobs(parsed).find(job => job.jobId === expected.jobId);
  if (
    !active ||
    active.sandboxId !== expected.sandboxId ||
    active.jobId !== expected.jobId ||
    active.proofDigest !== expected.proofDigest ||
    active.ownerKey !== expected.ownerKey ||
    active.submissionKey !== expected.submissionKey
  ) {
    throw new Error("The active verification job changed before recovery");
  }
  if (replacement.proofDigest !== expected.proofDigest) {
    throw new Error("A recovered verification job must preserve the proof digest");
  }

  const recovered = queuedVerificationJobSchema.parse({
    ...expected,
    sandboxId: replacement.sandboxId,
    jobId: replacement.jobId,
    proofDigest: replacement.proofDigest,
    recoveredJobIds: [...(expected.recoveredJobIds ?? []), expected.jobId].slice(
      -MAX_RECOVERED_JOB_IDS,
    ),
  });
  return {
    state: submissionQueueStateSchema.parse(updateLiveJob(parsed, expected.jobId, recovered)),
    result: recovered,
    changed: true,
  };
}

export function inspectQueueState(
  state: SubmissionQueueState,
  jobId: string,
): QueueInspection {
  const parsed = submissionQueueStateSchema.parse(state);
  const matches = (candidate: { jobId: string; recoveredJobIds?: string[] }) =>
    candidate.jobId === jobId || Boolean(candidate.recoveredJobIds?.includes(jobId));
  const job = orderedJobs(parsed).find(matches);
  if (job) {
    const position = queuePosition(parsed, job);
    return position === 0 ? { status: "active", position: 0, job } : { status: "queued", position, job };
  }
  const receipt = parsed.completed.find(matches);
  return receipt ? { status: "completed", receipt } : { status: "missing" };
}

export function inspectOwnerQueueState(
  state: SubmissionQueueState,
  github: string,
  ownerSecret: string,
  githubId?: string,
  track?: CompetitionTrack,
): OwnerQueueInspection {
  const parsed = submissionQueueStateSchema.parse(state);
  const owners = historyOwnerKeys(github, githubId, ownerSecret);
  const matches = (job: QueuedVerificationJob) =>
    owners.includes(job.ownerKey) && (!track || (job.boat?.track ?? "critical-line") === track);
  const job = runnableJobs(parsed).find(matches) ?? parsed.pending.find(matches);
  if (!job) return { status: "missing" };
  const position = queuePosition(parsed, job);
  return position === 0 ? { status: "active", position: 0, job } : { status: "queued", position, job };
}

function requiredToken(options: QueueOptions): string {
  const token = options.token ?? process.env.GITHUB_RECORDS_TOKEN;
  if (!token) throw new Error("The durable submission queue is not configured");
  return token;
}

function requiredOwnerSecret(options: QueueOptions): string {
  const secret = options.ownerSecret ?? process.env.AUTH_SECRET;
  if (!secret) throw new Error("The durable submission queue owner key is not configured");
  return secret;
}

function requiredArchiveKey(options: QueueOptions): string {
  const key = options.archiveKey ?? process.env.SUBMISSION_ARCHIVE_KEY;
  if (!key) throw new Error("The encrypted submission archive is not configured");
  return key;
}

class QueueGitHubClient {
  constructor(
    private readonly token: string,
    private readonly fetchImplementation: FetchImplementation,
  ) {}

  async request(
    path: string,
    init: RequestInit = {},
    allowedStatuses: number[] = [],
  ): Promise<Response> {
    const response = await this.fetchImplementation(`${GITHUB_API}${path}`, {
      ...init,
      cache: "no-store",
      headers: {
        Accept: "application/vnd.github+json",
        Authorization: `Bearer ${this.token}`,
        "Content-Type": "application/json",
        "User-Agent": "riemann-fail-queue",
        "X-GitHub-Api-Version": GITHUB_API_VERSION,
        ...init.headers,
      },
    });
    if (!response.ok && !allowedStatuses.includes(response.status)) {
      const detail = (await response.text()).slice(0, 500).replace(/\s+/g, " ");
      throw new QueueGitHubError(
        `GitHub queue API ${response.status}: ${detail || response.statusText}`,
        response.status,
      );
    }
    return response;
  }

  async json(path: string, init: RequestInit = {}): Promise<unknown> {
    return (await this.request(path, init)).json();
  }
}

function repositoryPath(path: string): string {
  return `/repos/${RECORDS_REPOSITORY}/${path}`;
}

async function getRef(
  client: QueueGitHubClient,
  branch: string,
): Promise<string | null> {
  const response = await client.request(
    repositoryPath(`git/ref/heads/${branch}`),
    {},
    [404],
  );
  if (response.status === 404) return null;
  return referenceSchema.parse(await response.json()).object.sha;
}

async function getCommit(client: QueueGitHubClient, sha: string) {
  return commitSchema.parse(
    await client.json(repositoryPath(`git/commits/${sha}`)),
  );
}

async function readState(
  client: QueueGitHubClient,
  head: string,
): Promise<SubmissionQueueState> {
  const response = await client.request(
    repositoryPath(
      `contents/${SUBMISSION_QUEUE_PATH}?ref=${encodeURIComponent(head)}`,
    ),
    { headers: { Accept: "application/vnd.github.raw+json" } },
  );
  return submissionQueueStateSchema.parse(JSON.parse(await response.text()));
}

async function readBranchState(
  client: QueueGitHubClient,
): Promise<SubmissionQueueState | null> {
  const response = await client.request(
    repositoryPath(
      `contents/${SUBMISSION_QUEUE_PATH}?ref=${encodeURIComponent(SUBMISSION_QUEUE_BRANCH)}`,
    ),
    { headers: { Accept: "application/vnd.github.raw+json" } },
    [404],
  );
  return response.status === 404
    ? null
    : submissionQueueStateSchema.parse(JSON.parse(await response.text()));
}

async function createBlob(client: QueueGitHubClient, content: string): Promise<string> {
  return objectShaSchema.parse(
    await client.json(repositoryPath("git/blobs"), {
      method: "POST",
      body: JSON.stringify({ content, encoding: "utf-8" }),
    }),
  ).sha;
}

async function createTree(
  client: QueueGitHubClient,
  baseTree: string,
  files: Array<{ path: string; blob: string }>,
): Promise<string> {
  return objectShaSchema.parse(
    await client.json(repositoryPath("git/trees"), {
      method: "POST",
      body: JSON.stringify({
        base_tree: baseTree,
        tree: files.map((file) => ({
          path: file.path,
          mode: "100644",
          type: "blob",
          sha: file.blob,
        })),
      }),
    }),
  ).sha;
}

async function createCommit(
  client: QueueGitHubClient,
  tree: string,
  parent: string,
  message: string,
  now: Date,
): Promise<string> {
  const identity = {
    name: "Riemann.fail Queue",
    email: "queue@riemann.fail",
    date: now.toISOString(),
  };
  return objectShaSchema.parse(
    await client.json(repositoryPath("git/commits"), {
      method: "POST",
      body: JSON.stringify({
        message,
        tree,
        parents: [parent],
        author: identity,
        committer: identity,
      }),
    }),
  ).sha;
}

async function writeStateCommit(
  client: QueueGitHubClient,
  head: string,
  state: SubmissionQueueState,
  message: string,
  now: Date,
  additionalFiles: CommitFile[] = [],
): Promise<string> {
  const commit = await getCommit(client, head);
  // Older publishers cannot safely recover a third worker or a mixed-size pool.
  const running = runnableJobs(state);
  const schemaVersion = running.length <= 1 ? 1 :
    running.length === 2 && !running.some(job => job.boat?.memoryReplayOf) ? 2 : 3;
  const files = [
    {
      path: SUBMISSION_QUEUE_PATH,
      content: `${JSON.stringify({ ...state, schemaVersion }, null, 2)}\n`,
    },
    ...additionalFiles,
  ];
  if (new Set(files.map((file) => file.path)).size !== files.length) {
    throw new Error("A queue commit cannot write the same path twice");
  }
  const blobs = await Promise.all(
    files.map(async (file) => ({
      path: file.path,
      blob: await createBlob(client, file.content),
    })),
  );
  const tree = await createTree(client, commit.tree.sha, blobs);
  return createCommit(client, tree, head, message, now);
}

async function initializeQueue(
  client: QueueGitHubClient,
  now: Date,
): Promise<string> {
  const main = await getRef(client, RECORDS_BRANCH);
  if (!main) throw new Error("The records branch is unavailable");
  const initial = createEmptyQueueState(utcDay(now));
  const commit = await writeStateCommit(
    client,
    main,
    initial,
    "queue: initialize durable submission FIFO",
    now,
  );
  try {
    await client.json(repositoryPath("git/refs"), {
      method: "POST",
      body: JSON.stringify({
        ref: `refs/heads/${SUBMISSION_QUEUE_BRANCH}`,
        sha: commit,
      }),
    });
    return commit;
  } catch (error) {
    if (error instanceof QueueGitHubError && error.status === 422) {
      const raced = await getRef(client, SUBMISSION_QUEUE_BRANCH);
      if (raced) return raced;
    }
    throw error;
  }
}

async function queueHead(
  client: QueueGitHubClient,
  now: Date,
  initialize: boolean,
): Promise<string | null> {
  return (
    (await getRef(client, SUBMISSION_QUEUE_BRANCH)) ??
    (initialize ? await initializeQueue(client, now) : null)
  );
}

async function mutateQueue<T>(
  options: QueueOptions,
  message: string,
  mutate: (state: SubmissionQueueState) => QueueMutation<T>,
  additionalFiles: CommitFile[] = [],
): Promise<T> {
  const now = options.now ?? new Date();
  const client = new QueueGitHubClient(
    requiredToken(options),
    options.fetchImplementation ?? fetch,
  );
  for (let attempt = 0; attempt < MAX_CAS_ATTEMPTS; attempt += 1) {
    const head = await queueHead(client, now, true);
    if (!head) throw new Error("The durable submission queue is unavailable");
    const mutation = mutate(await readState(client, head));
    if (!mutation.changed) return mutation.result;
    const commit = await writeStateCommit(
      client,
      head,
      mutation.state,
      message,
      now,
      [...additionalFiles, ...(mutation.files ?? [])],
    );
    try {
      await client.json(
        repositoryPath(`git/refs/heads/${SUBMISSION_QUEUE_BRANCH}`),
        {
          method: "PATCH",
          body: JSON.stringify({ sha: commit, force: false }),
        },
      );
      return mutation.result;
    } catch (error) {
      if (
        error instanceof QueueGitHubError &&
        (error.status === 409 || error.status === 422)
      ) {
        continue;
      }
      // Reconcile the exact commit, including a newer head descended from it.
      try {
        const latest = await getRef(client, SUBMISSION_QUEUE_BRANCH);
        if (latest === commit) return mutation.result;
        if (latest) {
          const comparison = z.object({
            merge_base_commit: objectShaSchema,
          }).parse(await client.json(repositoryPath(`compare/${commit}...${latest}`)));
          if (comparison.merge_base_commit.sha === commit) return mutation.result;
        }
      } catch {
        // An unavailable reconciliation read must not turn into data loss.
      }
      throw new QueueCommitUncertainError();
    }
  }
  throw new Error("The durable submission queue changed too many times; retry shortly");
}

export function isSubmissionQueueConfigured(): boolean {
  return Boolean(
    process.env.GITHUB_RECORDS_TOKEN &&
      process.env.AUTH_SECRET &&
      isSubmissionArchiveConfigured(),
  );
}

export async function getDailySubmissionUsage(
  github: string,
  options: QueueOptions = {},
): Promise<{ used: number; limit: number; retryAt: string }> {
  const now = options.now ?? new Date();
  const client = new QueueGitHubClient(
    requiredToken(options),
    options.fetchImplementation ?? fetch,
  );
  const state = await readBranchState(client);
  const limit = MAX_DAILY_SUBMISSIONS;
  if (!state) {
    return { used: 0, limit, retryAt: nextUtcDay(now) };
  }
  const owners = historyOwnerKeys(github, options.githubId, requiredOwnerSecret(options));
  return {
    used: state.daily.day === utcDay(now) ? Math.max(...owners.map(key => state.daily.attempts[key] ?? 0)) : 0,
    limit,
    retryAt: nextUtcDay(now),
  };
}

export function enqueueVerificationJob(
  input: QueueJobInput,
  github: string,
  archive: QueueArchiveInput,
  options: QueueOptions = {},
): Promise<QueueAdmission> {
  const now = options.now ?? new Date();
  const secret = requiredOwnerSecret(options);
  const login = githubLoginSchema.parse(github).toLowerCase();
  const submission = submissionSchema.parse(JSON.parse(archive.manifest));
  if (
    submission.id !== input.submissionId ||
    submission.author.github.toLowerCase() !== login
  ) {
    throw new Error("The archived source does not match its queue identity");
  }
  const envelope = sealSubmissionArchive(
    {
      schemaVersion: 1,
      jobId: input.jobId,
      proofDigest: input.proofDigest,
      submittedAt: now.toISOString(),
      manifest: archive.manifest,
      solution: archive.solution,
    },
    requiredArchiveKey(options),
  );
  return mutateQueue(
    { ...options, now },
    "queue: enqueue formal verification",
    (state) => enqueueQueueState(state, input, github, secret, now, options.githubId),
    [
      {
        path: submissionArchivePath(
          input.jobId,
          input.proofDigest,
          now.toISOString(),
        ),
        content: `${JSON.stringify(envelope, null, 2)}\n`,
      },
    ],
  );
}

export function completeVerificationJob(
  jobId: string,
  completion: QueueCompletionInput,
  options: QueueOptions = {},
  verifierLog?: RetainedVerifierOutput,
  setupLease?: number,
): Promise<QueueAdvance> {
  z.string().uuid().parse(jobId);
  const now = options.now ?? new Date();
  const archiveKey = verifierLog === undefined ? undefined : requiredArchiveKey(options);
  return mutateQueue(
    { ...options, now },
    "queue: complete and advance formal verification FIFO",
    (state) => {
      const assigned = runnableJobs(state).find(job => job.jobId === jobId);
      if (setupLease !== undefined && assigned &&
          (assigned.boat?.setupLease !== setupLease || assigned.boat.uploaded)) {
        throw new Error("Boat setup has moved on");
      }
      const mutation = completeQueueState(state, jobId, completion, now, archiveKey !== undefined, setupLease !== undefined);
      const receipt = mutation.result.receipt;
      if (!mutation.changed || archiveKey === undefined || !receipt) return mutation;
      // The log is committed atomically with the receipt that points at it.
      const envelope = sealVerifierLog(
        { jobId: receipt.jobId, proofDigest: receipt.proofDigest, completedAt: receipt.completedAt, ...(typeof verifierLog === "string" ? { log: verifierLog } : verifierLog!) },
        archiveKey,
      );
      return {
        ...mutation,
        files: [...(mutation.files ?? []), { path: verifierLogPath(receipt.jobId), content: `${JSON.stringify(envelope, null, 2)}\n` }],
      };
    },
  );
}

export function replaceActiveVerificationJob(
  expected: QueuedVerificationJob,
  replacement: ActiveQueueJobReplacement,
  options: QueueOptions = {},
): Promise<QueuedVerificationJob> {
  return mutateQueue(
    options,
    "queue: recover active formal verification",
    (state) => replaceActiveQueueState(state, expected, replacement),
  );
}

/** Keep the FIFO position and daily charge while giving the second VM a fresh
 * idempotency key. Its notification, archived log and receipt have distinct IDs. */
export function retryBoatMemoryState(
  state: SubmissionQueueState, expected: QueuedVerificationJob, nextId: string, issuedAt: number,
): QueueMutation<QueuedVerificationJob> {
  const running = runnableJobs(state);
  const active = orderedJobs(state).find(job => job.boat?.memoryReplayOf === expected.jobId) ??
    running.find(job => job.jobId === expected.jobId);
  if (active?.boat?.memoryReplayOf === expected.jobId &&
      active.proofDigest === expected.proofDigest && active.ownerKey === expected.ownerKey) {
    return { state, result: active, changed: false };
  }
  const boat = active?.boat;
  if (!active || active.jobId !== expected.jobId || !boat?.uploaded ||
      !boat.workerId || boat.memoryReplayOf || boat.workerId !== expected.boat?.workerId) {
    throw new Error("The standard worker is no longer eligible for a memory retry");
  }
  const replacement = replaceActiveQueueState(state, expected, {
    sandboxId: `boat-${nextId}`, jobId: nextId, proofDigest: expected.proofDigest,
  });
  const retry = queuedVerificationJobSchema.parse({
    ...replacement.result,
    boat: { track: boat.track, baseCommitSha: boat.baseCommitSha, previousRecordId: boat.previousRecordId,
      issuedAt, memoryReplayOf: active.jobId, retiredWorkerId: boat.workerId },
  });
  // Preserve running peers and earlier retries. Keep this retry ahead of
  // subsequent uploads on its board, even when the large slot is occupied.
  const peers = running.filter(job => job.jobId !== expected.jobId);
  const waiting = orderedJobs(state).filter(job => !running.some(activeJob => activeJob.jobId === job.jobId));
  const insertAt = waiting.findIndex(job => !job.boat?.memoryReplayOf);
  waiting.splice(insertAt < 0 ? waiting.length : insertAt, 0, retry);
  return { state: withJobs(state, [...peers, ...waiting]), result: retry, changed: true };
}

export function retryBoatAfterOom(
  expected: QueuedVerificationJob, nextId: string, log: string, completedAt: string,
) {
  const issuedAt = Date.now();
  return mutateQueue({}, "queue: retry confirmed memory exhaustion on a larger worker", state => {
    const mutation = retryBoatMemoryState(state, expected, nextId, issuedAt);
    if (!mutation.changed) return mutation;
    const envelope = sealVerifierLog({
      jobId: expected.jobId, proofDigest: expected.proofDigest, completedAt, log,
    }, requiredArchiveKey({}));
    return { ...mutation, files: [{ path: verifierLogPath(expected.jobId), content: JSON.stringify(envelope) + "\n" }] };
  });
}

/** Operator-only recovery. The original admission supplies identity and archive coordinates.
 * The public submission route cannot request this operation or supply these fields.
 */
export async function requeueCheckerFailure(admissionRevision: string, originalId: string, release: string, options: QueueOptions) {
  shaSchema.parse(admissionRevision);
  shaSchema.parse(release);
  z.string().uuid().parse(originalId);
  const client = new QueueGitHubClient(requiredToken(options), options.fetchImplementation ?? fetch);
  if (await getRef(client, RECORDS_BRANCH) !== release) throw new Error("Deploy the current main revision first");
  const lineage = z.object({ status: z.enum(["ahead", "identical"]) });
  lineage.parse(await client.json(repositoryPath(`compare/${admissionRevision}...${SUBMISSION_QUEUE_BRANCH}`)));
  const historical = await readState(client, admissionRevision);
  const original = runnableJobs(historical).find(job => job.jobId === originalId);
  if (original?.jobId !== originalId || !original.boat?.uploaded || original.boat.checkerReplayOf || original.boat.memoryReplayOf) {
    throw new Error("Select the original staged Boat admission");
  }
  const incumbent = await readPublishedRecordId(options, original.boat.track);
  if (!incumbent || incumbent !== original.boat.previousRecordId) throw new Error("The incumbent changed since admission");
  const id = randomUUID();
  const now = Date.now();
  return mutateQueue<string>(options, "queue: replay archived proof once after checker upgrade", state => {
    const prior = state.completed.find(r => r.jobId === originalId);
    if (prior?.outcome !== "rejected" || prior.feedback?.code !== "nanoda-stack-overflow" || prior.proofDigest !== original.proofDigest) {
      throw new Error("The archived job must have a confirmed independent-checker stack overflow");
    }
    const jobs = state.active ? [state.active, ...state.pending] : state.pending;
    const existing = [...jobs, ...state.completed].find(entry => entry.recoveredJobIds?.includes(originalId));
    if (existing) return { state, changed: false, result: existing.jobId };
    if (jobs.length >= MAX_QUEUED_SUBMISSIONS || jobs.some(job => job.submissionKey === original.submissionKey)) {
      throw new Error("Queue already contains this submission or is full");
    }
    const job = queuedVerificationJobSchema.parse({
      jobId: id, sandboxId: `boat-${id}`, ownerKey: original.ownerKey, submissionKey: original.submissionKey,
      proofDigest: original.proofDigest, recoveredJobIds: [originalId], enqueuedAt: new Date(now).toISOString(),
      boat: { track: original.boat?.track, checkerReplayOf: originalId, baseCommitSha: release, previousRecordId: incumbent, issuedAt: now },
    });
    const next = state.active ? { ...state, pending: [...state.pending, job] } : { ...state, active: job };
    return { state: submissionQueueStateSchema.parse(next), changed: true, result: id };
  });
}

export async function inspectVerificationJob(
  jobId: string,
  options: QueueOptions = {},
): Promise<QueueInspection> {
  z.string().uuid().parse(jobId);
  const client = new QueueGitHubClient(
    requiredToken(options),
    options.fetchImplementation ?? fetch,
  );
  const state = await readBranchState(client);
  return state
    ? inspectQueueState(state, jobId)
    : { status: "missing" };
}

export async function inspectVerificationJobForOwner(
  github: string,
  options: QueueOptions & { track?: CompetitionTrack } = {},
): Promise<OwnerQueueInspection> {
  const client = new QueueGitHubClient(
    requiredToken(options),
    options.fetchImplementation ?? fetch,
  );
  const state = await readBranchState(client);
  return state
    ? inspectOwnerQueueState(
        state,
        github,
        requiredOwnerSecret(options),
        options.githubId,
        options.track,
      )
    : { status: "missing" };
}

/**
 * The current kernel-verified record on the published branch. This is read
 * from GitHub rather than the bundled data because a deployment still serves
 * the previous record for a minute or so after a promotion.
 */
export async function readPublishedRecordId(
  options: QueueOptions = {}, track: CompetitionTrack = "critical-line",
): Promise<string | null> {
  const client = new QueueGitHubClient(
    requiredToken(options),
    options.fetchImplementation ?? fetch,
  );
  return (await readIncumbentAt(client, RECORDS_BRANCH, track)).id;
}

// Read the score and the revision that contains it as a single immutable target.
export async function readPublishedTarget(track: CompetitionTrack = "critical-line", options: QueueOptions = {}) {
  const client = new QueueGitHubClient(requiredToken(options), options.fetchImplementation ?? fetch);
  const revision = await getRef(client, RECORDS_BRANCH);
  if (!revision) throw new Error("Published verifier revision unavailable");
  return { revision, incumbent: await readIncumbentAt(client, revision, track) };
}

async function readIncumbentAt(client: QueueGitHubClient, ref: string, track: CompetitionTrack) {
  const response = await client.request(repositoryPath(`contents/data/records.json?ref=${encodeURIComponent(ref)}`),
    { headers: { Accept: "application/vnd.github.raw+json" } });
  return competitionIncumbent(recordsSchema.parse(JSON.parse(await response.text())), track);
}

export async function getActiveVerificationJob(
  options: QueueOptions = {},
): Promise<QueuedVerificationJob | null> {
  const client = new QueueGitHubClient(
    requiredToken(options),
    options.fetchImplementation ?? fetch,
  );
  return (await readBranchState(client))?.active ?? null;
}

export async function getRunnableVerificationJobs(options: QueueOptions = {}) {
  const client = new QueueGitHubClient(requiredToken(options), options.fetchImplementation ?? fetch);
  const state = await readBranchState(client);
  return state ? runnableJobs(state) : [];
}

type BoatState = NonNullable<QueuedVerificationJob["boat"]>;

export function claimBoatSetup(jobId: string, now = Date.now(), options: QueueOptions = {}) {
  return mutateQueue(options, "queue: reserve Boat setup attempt", state => {
    const running = runnableJobs(state);
    const eligibleIds = running.map(entry => entry.jobId);
    const job = running.find(entry => entry.jobId === jobId);
    if (!job?.boat) throw new Error("Boat job is no longer active");
    if (job.boat.uploaded || (job.boat.retryAt ?? 0) > now) {
      return { changed: false, state, result: { job, claimed: false, eligibleIds } };
    }
    // The lease outlives a setup request. If its caller disappears another
    // checker can resume with the job's original Boat idempotency key.
    const boat = { ...job.boat, startedAt: job.boat.startedAt ?? now, setupLease: now, retryAt: now + 90_000 };
    const active = { ...job, boat };
    return { changed: true, state: updateLiveJob(state, jobId, active), result: { job: active, claimed: true, eligibleIds } };
  });
}

export function updateBoatJob(jobId: string, setupLease: number, update: Partial<Pick<BoatState,
  "workerId" | "uploaded" | "assignedAt" | "stagedAt" | "lastProviderStatus" | "setupIssue" | "startedAt" | "retryAt"
>> | { allocationPinned: true; baseCommitSha: string; previousRecordId: string }) {
  return mutateQueue({}, "queue: update Boat setup", state => {
    const job = runnableJobs(state).find(entry => entry.jobId === jobId);
    if (!job?.boat || job.boat.setupLease !== setupLease) throw new Error("Boat setup has moved on");
    if ("allocationPinned" in update && (job.boat.workerId || job.boat.uploaded || job.boat.allocationPinned)) {
      throw new Error("Boat allocation target already locked");
    }
    if (job.boat.workerId && "workerId" in update && update.workerId && job.boat.workerId !== update.workerId) throw new Error("Boat worker mismatch");
    const boat = boatJobSchema.parse({ ...job.boat, ...update });
    const active = { ...job, boat };
    return { changed: true, state: updateLiveJob(state, jobId, active), result: active };
  });
}
