import { createHash } from "node:crypto";
import { describe, expect, it } from "vitest";
import { computeDirectProofDigest } from "@/lib/direct-submission";
import {
  openSubmissionArchive,
  openVerifierLog,
  submissionArchivePath,
  verifierLogPath,
} from "@/lib/submission-archive";
import {
  claimBoatSetup,
  completeQueueState,
  completeVerificationJob,
  createEmptyQueueState,
  retryBoatMemoryState,
  runnableJobs,
  MAX_COMPLETED_RECEIPTS,
  DailySubmissionLimitError,
  enqueueVerificationJob,
  enqueueQueueState,
  getDailySubmissionUsage,
  inspectOwnerQueueState,
  inspectQueueState,
  MAX_DAILY_SUBMISSIONS,
  QueueCommitUncertainError,
  replaceActiveQueueState,
  SubmissionAlreadyQueuedError,
} from "@/lib/submission-queue";

const ownerSecret = "queue-test-secret";
const archiveKey = Buffer.alloc(32, 9).toString("base64");
const firstDay = new Date("2026-08-11T10:30:00.000Z");

function input(index: number, submissionId = `record-${index}`) {
  return {
    sandboxId: `sandbox-${String(index).padStart(10, "0")}`,
    jobId: `00000000-0000-4000-8000-${String(index).padStart(12, "0")}`,
    proofDigest: index.toString(16).padStart(64, "0"),
    submissionId,
  };
}

function sha(value: string): string {
  return createHash("sha1").update(value).digest("hex");
}

function archivedInput(
  index: number,
  github: string,
  submissionId = `record-${index}`,
) {
  const solution = `import Challenge\n\n-- archive test ${index}\n`;
  const manifest = `${JSON.stringify(
    {
      schemaVersion: 1,
      id: submissionId,
      track: "critical-line",
      author: { github, displayName: "Queue Tester" },
      score: { numerator: "672500704", denominator: "1000000000" },
      proof: {
        solution: "proof/Solution.lean",
        theorem: "candidate_critical_line_bound",
        cumulativeTheorem: "candidate_critical_line_bound_cumulative",
        improvementTheorem: "candidate_strict_improvement",
      },
      summary: "A complete formal queue archive integration test proof.",
      method: "Queue archive integration test",
      model: null,
      harness: null,
      license: "Apache-2.0",
    },
    null,
    2,
  )}\n`;
  return {
    input: {
      ...input(index, submissionId),
      proofDigest: computeDirectProofDigest(manifest, solution),
    },
    archive: { manifest, solution },
  };
}

function fakeQueueGitHub() {
  const main = "a".repeat(40);
  let queueHead: string | null = null;
  let sequence = 0;
  let requestCount = 0;
  const blobs = new Map<string, string>();
  const trees = new Map<string, Map<string, string>>([
    ["b".repeat(40), new Map()],
  ]);
  const commits = new Map<string, { tree: string; parent: string | null }>([
    [main, { tree: "b".repeat(40), parent: null }],
  ]);
  let patchBarrier:
    | {
        remaining: number;
        promise: Promise<void>;
        release: () => void;
      }
    | undefined;

  const fetchImplementation: typeof fetch = async (request, init = {}) => {
    requestCount += 1;
    const url = new URL(
      typeof request === "string" ? request : request.toString(),
    );
    const method = init.method ?? "GET";
    const body = typeof init.body === "string" ? JSON.parse(init.body) : undefined;
    const response = (value: unknown, status = 200) =>
      new Response(JSON.stringify(value), {
        status,
        headers: { "Content-Type": "application/json" },
      });

    if (url.pathname.endsWith("/git/ref/heads/main") && method === "GET") {
      return response({ object: { sha: main } });
    }
    if (
      url.pathname.endsWith("/git/ref/heads/automation-queue") &&
      method === "GET"
    ) {
      return queueHead
        ? response({ object: { sha: queueHead } })
        : response({ message: "Not Found" }, 404);
    }
    if (url.pathname.includes("/git/commits/") && method === "GET") {
      const commit = url.pathname.split("/").at(-1) ?? "";
      return response({ sha: commit, tree: { sha: commits.get(commit)?.tree } });
    }
    if (url.pathname.endsWith("/git/blobs") && method === "POST") {
      const content = String((body as { content: string }).content);
      const blob = sha(`blob-${sequence += 1}-${content}`);
      blobs.set(blob, content);
      return response({ sha: blob }, 201);
    }
    if (url.pathname.endsWith("/git/trees") && method === "POST") {
      const parsed = body as {
        base_tree: string;
        tree: Array<{ path: string; sha: string | null }>;
      };
      const files = new Map(trees.get(parsed.base_tree) ?? []);
      for (const entry of parsed.tree) {
        // As on GitHub, a null sha removes the path, and removing a path
        // that is not in the base tree rejects the whole tree.
        if (entry.sha === null && !files.has(entry.path)) {
          return response({ message: "GitRPC::BadObjectState" }, 422);
        }
        if (entry.sha === null) files.delete(entry.path);
        else files.set(entry.path, entry.sha);
      }
      const tree = sha(
        `tree-${sequence += 1}-${JSON.stringify([...files.entries()].sort())}`,
      );
      trees.set(tree, files);
      return response({ sha: tree }, 201);
    }
    if (url.pathname.endsWith("/git/commits") && method === "POST") {
      const tree = String((body as { tree: string }).tree);
      const commit = sha(`commit-${sequence += 1}-${tree}`);
      const parent = String((body as { parents: string[] }).parents[0]);
      commits.set(commit, { tree, parent });
      return response({ sha: commit }, 201);
    }
    if (url.pathname.endsWith("/git/refs") && method === "POST") {
      queueHead = String((body as { sha: string }).sha);
      return response({ object: { sha: queueHead } }, 201);
    }
    if (
      url.pathname.endsWith("/git/refs/heads/automation-queue") &&
      method === "PATCH"
    ) {
      const barrier = patchBarrier;
      if (barrier) {
        barrier.remaining -= 1;
        if (barrier.remaining === 0) {
          patchBarrier = undefined;
          barrier.release();
        }
        await barrier.promise;
      }
      const candidate = String((body as { sha: string }).sha);
      if (queueHead && commits.get(candidate)?.parent !== queueHead) {
        return response({ message: "Update is not a fast forward" }, 422);
      }
      queueHead = candidate;
      return response({ object: { sha: queueHead } });
    }
    if (url.pathname.includes("/contents/")) {
      const ref = url.searchParams.get("ref") ?? "";
      const commit = ref === "automation-queue" ? queueHead ?? "" : ref;
      const tree = commits.get(commit)?.tree ?? "";
      const path = decodeURIComponent(url.pathname.split("/contents/")[1] ?? "");
      const blob = trees.get(tree)?.get(path);
      if (!blob) return response({ message: "Not Found" }, 404);
      return new Response(blobs.get(blob) ?? "", { status: 200 });
    }
    return response({ message: `Unhandled ${method} ${url.pathname}` }, 500);
  };

  return {
    fetchImplementation,
    synchronizeNextPatches(count: number) {
      let release: () => void = () => {};
      const promise = new Promise<void>((resolve) => {
        release = resolve;
      });
      patchBarrier = { remaining: count, promise, release };
    },
    /** Commit an edited queue state directly, as if written by earlier jobs. */
    seedState(edit: (state: Record<string, unknown>) => Record<string, unknown>) {
      const tree = commits.get(queueHead ?? "")?.tree ?? "";
      const files = new Map(trees.get(tree) ?? []);
      const current = JSON.parse(blobs.get(files.get("runtime/submission-queue.json") ?? "") ?? "{}");
      const blob = sha(`seed-blob-${sequence += 1}`);
      blobs.set(blob, `${JSON.stringify(edit(current), null, 2)}\n`);
      files.set("runtime/submission-queue.json", blob);
      const newTree = sha(`seed-tree-${sequence += 1}`);
      trees.set(newTree, files);
      const commit = sha(`seed-commit-${sequence += 1}`);
      commits.set(commit, { tree: newTree, parent: queueHead });
      queueHead = commit;
    },
    latestState: () => {
      const tree = commits.get(queueHead ?? "")?.tree ?? "";
      const blob = trees.get(tree)?.get("runtime/submission-queue.json");
      return blob ? blobs.get(blob) ?? "" : "";
    },
    latestPath: (path: string) => {
      const tree = commits.get(queueHead ?? "")?.tree ?? "";
      const blob = trees.get(tree)?.get(path);
      return blob ? blobs.get(blob) ?? "" : "";
    },
    requestCount: () => requestCount,
  };
}

describe("durable formal verification queue", () => {
  it("reconciles an admission whose successful PATCH acknowledgement was lost", async () => {
    const github = fakeQueueGitHub();
    const candidate = archivedInput(91, "solver");
    let loseAcknowledgement = true;
    const fetchImplementation: typeof fetch = async (request, init) => {
      const response = await github.fetchImplementation(request, init);
      if (init?.method === "PATCH" && loseAcknowledgement) {
        loseAcknowledgement = false;
        throw new TypeError("Connection reset after commit");
      }
      return response;
    };
    const admission = await enqueueVerificationJob(candidate.input, "solver", candidate.archive, {
      token: "test-token", ownerSecret, archiveKey, now: firstDay, fetchImplementation,
    });
    expect(admission.job.proofDigest).toBe(candidate.input.proofDigest);
    expect(admission.dailyUsed).toBe(1);
    expect(JSON.parse(github.latestState()).active.jobId).toBe(candidate.input.jobId);
  });

  it("reports an uncertain admission if both the acknowledgement and reconciliation fail", async () => {
    const github = fakeQueueGitHub();
    const candidate = archivedInput(92, "solver");
    let disconnected = false;
    const fetchImplementation: typeof fetch = async (request, init) => {
      if (disconnected) throw new TypeError("Offline");
      const response = await github.fetchImplementation(request, init);
      if (init?.method === "PATCH") {
        disconnected = true;
        throw new TypeError("Connection reset after commit");
      }
      return response;
    };
    await expect(enqueueVerificationJob(candidate.input, "solver", candidate.archive, {
      token: "test-token", ownerSecret, archiveKey, now: firstDay, fetchImplementation,
    })).rejects.toBeInstanceOf(QueueCommitUncertainError);
    expect(JSON.parse(github.latestState()).active.jobId).toBe(candidate.input.jobId);
  });

  it("rejects idempotent retries with a different sandbox, digest, record name, or owner", () => {
    const state = enqueueQueueState(createEmptyQueueState("2026-08-11"), input(1), "solver", ownerSecret, firstDay).state;
    for (const retry of [
      { ...input(1), sandboxId: input(2).sandboxId },
      { ...input(1), proofDigest: input(2).proofDigest },
      { ...input(1), submissionId: "different-record" },
    ]) {
      expect(() => enqueueQueueState(state, retry, "solver", ownerSecret, firstDay)).toThrow("identity");
    }
    expect(() => enqueueQueueState(state, input(1), "other-solver", ownerSecret, firstDay)).toThrow("identity");
  });

  it("admits one active job and preserves FIFO order", () => {
    let state = createEmptyQueueState("2026-08-11");
    const first = enqueueQueueState(
      state,
      input(1),
      "Example-Solver",
      ownerSecret,
      firstDay,
    );
    state = first.state;
    expect(first.result).toMatchObject({
      position: 0,
      dailyUsed: 1,
      dailyLimit: MAX_DAILY_SUBMISSIONS,
      shouldStart: true,
    });

    const second = enqueueQueueState(
      state,
      input(2),
      "another-solver",
      ownerSecret,
      firstDay,
    );
    state = second.state;
    const third = enqueueQueueState(
      state,
      input(3),
      "third-solver",
      ownerSecret,
      firstDay,
    );
    state = third.state;

    expect(second.result).toMatchObject({ position: 1, shouldStart: false });
    expect(third.result).toMatchObject({ position: 2, shouldStart: false });
    expect(inspectQueueState(state, input(2).jobId)).toMatchObject({
      status: "queued",
      position: 1,
    });
    expect(
      inspectOwnerQueueState(state, "ANOTHER-SOLVER", ownerSecret),
    ).toMatchObject({
      status: "queued",
      position: 1,
      job: { jobId: input(2).jobId },
    });
    expect(
      inspectOwnerQueueState(state, "missing-solver", ownerSecret),
    ).toEqual({ status: "missing" });

    const completion = completeQueueState(
      state,
      input(1).jobId,
      {
        outcome: "rejected",
        promotionStatus: null,
        message: "Lean could not elaborate the proof.",
        feedback: {
          code: "lean-elaboration-failed",
          stage: "lean-compilation",
          title: "Lean could not elaborate the proof",
          detail: "Lean found a type or elaboration error.",
          action: "Fix the first Lean error and submit again.",
          retryable: false,
        },
        evidenceUrl: null,
      },
      firstDay,
    );
    expect(completion.result).toMatchObject({
      advanced: true,
      next: { jobId: input(2).jobId },
      receipt: { outcome: "rejected" },
    });
    expect(inspectQueueState(completion.state, input(2).jobId).status).toBe(
      "active",
    );
    expect(inspectQueueState(completion.state, input(1).jobId)).toMatchObject({
      status: "completed",
      receipt: {
        outcome: "rejected",
        feedback: {
          code: "lean-elaboration-failed",
          retryable: false,
        },
      },
    });
  });

  it("keeps a memory retry in the original FIFO slot and coalesces overlapping completions", () => {
    const admission = enqueueQueueState(
      createEmptyQueueState("2026-08-11"),
      {
        ...input(1),
        boat: {
          baseCommitSha: "a".repeat(40),
          previousRecordId: "previous",
          issuedAt: firstDay.getTime(),
        },
      },
      "solver",
      ownerSecret,
      firstDay,
    );
    const state = enqueueQueueState(
      admission.state,
      input(2),
      "other",
      ownerSecret,
      firstDay,
    ).state;
    const active = state.active!;
    active.boat = { ...active.boat!, workerId: "bx_23456789", uploaded: true };
    const retry = retryBoatMemoryState(
      state,
      active,
      input(3).jobId,
      firstDay.getTime() + 3600000,
    );
    expect(retry.result).toMatchObject({
      proofDigest: active.proofDigest,
      ownerKey: active.ownerKey,
      enqueuedAt: active.enqueuedAt,
      recoveredJobIds: [active.jobId],
      boat: { memoryReplayOf: active.jobId },
    });
    expect(retry.result.boat?.uploaded).toBeUndefined();
    expect(retry.result.boat?.startedAt).toBeUndefined();
    expect(retry.result.boat?.issuedAt).toBe(firstDay.getTime() + 3600000);
    const finished = completeQueueState(
      retry.state,
      retry.result.jobId,
      {
        outcome: "rejected",
        promotionStatus: null,
        message: "finished",
        evidenceUrl: null,
      },
      firstDay,
    );
    expect(finished.result.receipt?.firstAttemptLogId).toBe(active.jobId);
    expect(retry.state.daily).toEqual(state.daily);
    expect(retry.state.pending).toEqual(state.pending);
    expect(
      retryBoatMemoryState(
        retry.state,
        active,
        input(4).jobId,
        firstDay.getTime() + 3600001,
      ),
    ).toMatchObject({ changed: false, result: retry.result });
    expect(() =>
      retryBoatMemoryState(
        retry.state,
        retry.result,
        input(4).jobId,
        firstDay.getTime() + 3600002,
      ),
    ).toThrow();
  });
  it("binds new attempts to the numeric GitHub ID while honoring existing daily usage", () => {
    const legacy = enqueueQueueState(createEmptyQueueState("2026-08-11"), input(1), "solver", ownerSecret, firstDay);
    const first = enqueueQueueState(legacy.state, input(2), "solver", ownerSecret, firstDay, "123");
    expect(first.result.dailyUsed).toBe(2);
    const advanced = completeQueueState(first.state, input(1).jobId, { outcome: "rejected", promotionStatus: null, evidenceUrl: null, message: "test" });
    expect(inspectOwnerQueueState(advanced.state, "solver", ownerSecret, "456").status).toBe("missing");
    expect(inspectOwnerQueueState(advanced.state, "solver", ownerSecret, "123").status).toBe("active");
  });
  it("enforces five admissions per GitHub account per UTC day", () => {
    let state = createEmptyQueueState("2026-08-11");
    for (let index = 1; index <= MAX_DAILY_SUBMISSIONS; index += 1) {
      const admission = enqueueQueueState(
        state,
        input(index),
        "Rate-Limited-Solver",
        ownerSecret,
        firstDay,
      );
      state = admission.state;
      expect(admission.result.dailyUsed).toBe(index);
    }

    expect(() =>
      enqueueQueueState(
        state,
        input(6),
        "rate-limited-solver",
        ownerSecret,
        firstDay,
      ),
    ).toThrow(DailySubmissionLimitError);

    expect(() =>
      enqueueQueueState(
        state,
        input(7, "record-1"),
        "different-solver",
        ownerSecret,
        firstDay,
      ),
    ).toThrow(SubmissionAlreadyQueuedError);

    expect(() =>
      enqueueQueueState(
        state,
        input(8),
        "different-solver",
        ownerSecret,
        firstDay,
      ),
    ).not.toThrow();
  });

  it("admits five owner uploads and rejects the sixth against the same UTC counter", () => {
    let state = createEmptyQueueState("2026-08-11");
    for (let index = 1; index <= 5; index += 1) {
      const admission = enqueueQueueState(state, input(index), "JosuSanMartin", ownerSecret, firstDay);
      state = admission.state;
      expect(admission.result).toMatchObject({ dailyUsed: index, dailyLimit: 5 });
    }
    expect(() => enqueueQueueState(state, input(6), "josusanmartin", ownerSecret, firstDay))
      .toThrow("at most 5 proofs");
  });

  it("keeps rejected receipts from before structured feedback readable", () => {
    const admission = enqueueQueueState(
      createEmptyQueueState("2026-08-11"),
      input(1),
      "legacy-solver",
      ownerSecret,
      firstDay,
    );
    const completion = completeQueueState(
      admission.state,
      input(1).jobId,
      {
        outcome: "rejected",
        promotionStatus: null,
        message: "The formal verifier exited with status 1.",
        evidenceUrl: null,
      },
      firstDay,
    );

    expect(completion.result.receipt).toMatchObject({
      outcome: "rejected",
      message: "The formal verifier exited with status 1.",
    });
    expect(completion.result.receipt?.feedback).toBeUndefined();
  });

  it("resets admission counts at the UTC day boundary", () => {
    let state = createEmptyQueueState("2026-08-11");
    for (let index = 1; index <= MAX_DAILY_SUBMISSIONS; index += 1) {
      state = enqueueQueueState(
        state,
        input(index),
        "daily-solver",
        ownerSecret,
        firstDay,
      ).state;
    }

    const nextDay = enqueueQueueState(
      state,
      input(10),
      "daily-solver",
      ownerSecret,
      new Date("2026-08-12T00:00:00.000Z"),
    );
    expect(nextDay.result.dailyUsed).toBe(1);
    expect(nextDay.state.daily.day).toBe("2026-08-12");
  });

  it("recovers an active upload without changing its identity or rate limit", () => {
    const admission = enqueueQueueState(
      createEmptyQueueState("2026-08-11"),
      input(1),
      "recovering-solver",
      ownerSecret,
      firstDay,
    );
    const original = admission.result.job;
    const recovered = replaceActiveQueueState(admission.state, original, {
      sandboxId: input(99).sandboxId,
      jobId: input(99).jobId,
      proofDigest: original.proofDigest,
    });

    expect(recovered.result).toMatchObject({
      sandboxId: input(99).sandboxId,
      jobId: input(99).jobId,
      proofDigest: original.proofDigest,
      ownerKey: original.ownerKey,
      submissionKey: original.submissionKey,
      enqueuedAt: original.enqueuedAt,
    });
    expect(recovered.state.daily).toEqual(admission.state.daily);
    expect(recovered.state.pending).toEqual([]);
    expect(recovered.state.completed).toEqual([]);
    expect(() =>
      replaceActiveQueueState(admission.state, original, {
        sandboxId: input(98).sandboxId,
        jobId: input(98).jobId,
        proofDigest: input(98).proofDigest,
      }),
    ).toThrow("preserve the proof digest");
  });

  it("keeps the submitter's original job handle resolvable through recovery and completion", () => {
    const admission = enqueueQueueState(
      createEmptyQueueState("2026-08-11"),
      input(1),
      "recovering-solver",
      ownerSecret,
      firstDay,
    );
    const original = admission.result.job;
    const first = replaceActiveQueueState(admission.state, original, {
      ...input(99),
      proofDigest: original.proofDigest,
    });
    const second = replaceActiveQueueState(first.state, first.result, {
      ...input(98),
      proofDigest: original.proofDigest,
    });
    expect(second.result.recoveredJobIds).toEqual([input(1).jobId, input(99).jobId]);

    for (const handle of [input(1).jobId, input(99).jobId, input(98).jobId]) {
      expect(inspectQueueState(second.state, handle)).toMatchObject({
        status: "active",
        job: { jobId: input(98).jobId },
      });
    }

    const completed = completeQueueState(
      second.state,
      input(98).jobId,
      {
        outcome: "promoted",
        promotionStatus: "promoted",
        message: null,
        evidenceUrl: "https://github.com/josusanmartin/riemann/tree/abc/submissions/record-1",
      },
      firstDay,
    );
    const receipt = inspectQueueState(completed.state, input(1).jobId);
    expect(receipt).toMatchObject({
      status: "completed",
      receipt: { jobId: input(98).jobId, outcome: "promoted" },
    });
  });

  it("allows one setup caller at a time and prevents a stale timeout from rejecting the job", async () => {
    const github = fakeQueueGitHub();
    const options = { token: "fixture", ownerSecret, archiveKey, now: firstDay, fetchImplementation: github.fetchImplementation };
    const archived = archivedInput(43, "Log-Solver", "log-record");
    const boat = { baseCommitSha: "a".repeat(40), previousRecordId: "old", issuedAt: firstDay.getTime() };
    await enqueueVerificationJob({ ...archived.input, boat }, "Log-Solver", archived.archive, options);
    const id = archived.input.jobId, start = firstDay.getTime();
    github.synchronizeNextPatches(2);
    const claims = await Promise.all([claimBoatSetup(id, start, options), claimBoatSetup(id, start + 1, options)]);
    expect(claims.filter(claim => claim.claimed)).toHaveLength(1);
    const first = claims.find(claim => claim.claimed)!.job;
    expect((await claimBoatSetup(id, start + 91_000, options)).claimed).toBe(true);
    await expect(completeVerificationJob(id, {
      outcome: "rejected", promotionStatus: null, message: "old timeout", evidenceUrl: null,
    }, options, "setup failed", first.boat!.setupLease)).rejects.toThrow("setup has moved on");
    expect(JSON.parse(github.latestState()).active.jobId).toBe(id);
  });

  it("commits the encrypted verifier log with its receipt", async () => {
    const github = fakeQueueGitHub();
    const options = {
      token: "test-token",
      ownerSecret,
      archiveKey,
      fetchImplementation: github.fetchImplementation,
      now: firstDay,
    };
    const archived = archivedInput(43, "Log-Solver", "log-record");
    await enqueueVerificationJob(archived.input, "Log-Solver", archived.archive, options);
    const log = "Building Solution.Candidate\nerror: Solution.lean:9:4: unknown identifier 'secretLemma'\n";

    const advance = await completeVerificationJob(
      archived.input.jobId,
      { outcome: "rejected", promotionStatus: null, message: "rejected", evidenceUrl: null },
      options,
      log,
    );

    expect(advance.receipt).toMatchObject({ jobId: archived.input.jobId, logArchived: true });
    const raw = github.latestPath(verifierLogPath(archived.input.jobId));
    expect(raw).not.toContain("secretLemma");
    expect(openVerifierLog(JSON.parse(raw), archiveKey)).toMatchObject({
      jobId: archived.input.jobId,
      proofDigest: archived.input.proofDigest,
      omittedBytes: 0,
      log,
    });
    expect(github.latestState()).not.toContain("secretLemma");
  });

  it("keeps a durable history entry while bounding the live receipt ledger", () => {
    const admission = enqueueQueueState(
      createEmptyQueueState("2026-08-11"),
      input(1),
      "pruning-solver",
      ownerSecret,
      firstDay,
    );
    const receipt = (index: number, logArchived: boolean) => ({
      jobId: `10000000-0000-4000-8000-${String(index).padStart(12, "0")}`,
      proofDigest: "e".repeat(64),
      outcome: "rejected" as const,
      promotionStatus: null,
      message: "rejected",
      evidenceUrl: null,
      completedAt: "2026-08-10T00:00:00.000Z",
      ...(logArchived ? { logArchived: true as const, firstAttemptLogId: input(42).jobId } : {}),
    });
    // A full ledger whose oldest receipt has a retained log.
    const completed = Array.from({ length: MAX_COMPLETED_RECEIPTS }, (_, index) =>
      receipt(index, index === MAX_COMPLETED_RECEIPTS - 1),
    );
    const mutation = completeQueueState(
      { ...admission.state, completed },
      input(1).jobId,
      { outcome: "rejected", promotionStatus: null, message: "rejected", evidenceUrl: null },
      firstDay,
      true,
    );

    expect(mutation.state.completed).toHaveLength(MAX_COMPLETED_RECEIPTS);
    expect(mutation.files?.[0].path).toContain(`runtime/history/${admission.state.active!.ownerKey}/`);
    expect(JSON.parse(mutation.files![0].content).jobId).toBe(input(1).jobId);

  });

  it("still completes a job when an older log is missing", async () => {
    const github = fakeQueueGitHub();
    const options = {
      token: "test-token",
      ownerSecret,
      archiveKey,
      fetchImplementation: github.fetchImplementation,
      now: firstDay,
    };
    const archived = archivedInput(44, "Prune-Solver", "prune-record");
    await enqueueVerificationJob(archived.input, "Prune-Solver", archived.archive, options);
    // A full ledger whose oldest receipt claims a log that is not in the tree.
    const missingJobId = "20000000-0000-4000-8000-000000000199";
    github.seedState((state) => ({
      ...state,
      completed: Array.from({ length: MAX_COMPLETED_RECEIPTS }, (_, index) => ({
        jobId: `20000000-0000-4000-8000-${String(index).padStart(12, "0")}`,
        proofDigest: "e".repeat(64),
        outcome: "rejected",
        promotionStatus: null,
        message: "rejected",
        evidenceUrl: null,
        completedAt: "2026-08-10T00:00:00.000Z",
        ...(index === MAX_COMPLETED_RECEIPTS - 1 ? { logArchived: true } : {}),
      })),
    }));

    await expect(
      completeVerificationJob(
        archived.input.jobId,
        { outcome: "rejected", promotionStatus: null, message: "rejected", evidenceUrl: null },
        options,
        "error: boom\n",
      ),
    ).resolves.toMatchObject({ receipt: { jobId: archived.input.jobId, logArchived: true } });
    expect(github.latestState()).not.toContain(missingJobId);
    expect(github.latestPath(verifierLogPath(archived.input.jobId))).not.toBe("");
  });

  it("atomically archives encrypted source without publishing identity or plaintext", async () => {
    const github = fakeQueueGitHub();
    const options = {
      token: "test-token",
      ownerSecret,
      archiveKey,
      fetchImplementation: github.fetchImplementation,
      now: firstDay,
    };
    const archived = archivedInput(42, "Visible-Solver", "private-record-name");
    const admission = await enqueueVerificationJob(
      archived.input,
      "Visible-Solver",
      archived.archive,
      options,
    );
    expect(admission).toMatchObject({ position: 0, dailyUsed: 1 });
    const requestsBeforeUsage = github.requestCount();
    await expect(
      getDailySubmissionUsage("visible-solver", options),
    ).resolves.toMatchObject({ used: 1, limit: MAX_DAILY_SUBMISSIONS });
    expect(github.requestCount() - requestsBeforeUsage).toBe(1);

    const ledger = github.latestState();
    expect(ledger).toContain(input(42).jobId);
    expect(ledger).not.toContain("Visible-Solver");
    expect(ledger).not.toContain("visible-solver");
    expect(ledger).not.toContain("private-record-name");
    expect(ledger).not.toContain("Solution.lean");

    const rawArchive = github.latestPath(
      submissionArchivePath(
        archived.input.jobId,
        archived.input.proofDigest,
        firstDay.toISOString(),
      ),
    );
    expect(rawArchive).not.toContain("Visible-Solver");
    expect(rawArchive).not.toContain("private-record-name");
    expect(rawArchive).not.toContain(archived.archive.solution);
    expect(
      openSubmissionArchive(JSON.parse(rawArchive), archiveKey),
    ).toMatchObject({
      jobId: archived.input.jobId,
      proofDigest: archived.input.proofDigest,
      manifest: archived.archive.manifest,
      solution: archived.archive.solution,
    });
  });

  it("serializes concurrent admissions and enforces the daily limit once", async () => {
    const github = fakeQueueGitHub();
    const options = {
      token: "test-token",
      ownerSecret,
      archiveKey,
      fetchImplementation: github.fetchImplementation,
      now: firstDay,
    };
    const first = archivedInput(1, "concurrent-solver");
    await enqueueVerificationJob(
      first.input,
      "concurrent-solver",
      first.archive,
      options,
    );

    github.synchronizeNextPatches(5);
    const candidates = [2, 3, 4, 5, 6].map((index) =>
      archivedInput(index, "CONCURRENT-SOLVER"),
    );
    const results = await Promise.allSettled(
      candidates.map((candidate) =>
        enqueueVerificationJob(
          candidate.input,
          "CONCURRENT-SOLVER",
          candidate.archive,
          options,
        ),
      ),
    );
    const admitted = results.filter(
      (result): result is PromiseFulfilledResult<Awaited<ReturnType<typeof enqueueVerificationJob>>> =>
        result.status === "fulfilled",
    );
    const rejected = results.filter(
      (result): result is PromiseRejectedResult => result.status === "rejected",
    );

    expect(admitted).toHaveLength(4);
    expect(rejected).toHaveLength(1);
    expect(rejected[0].reason).toBeInstanceOf(DailySubmissionLimitError);
    const state = JSON.parse(github.latestState());
    expect(state.active.jobId).toBe(first.input.jobId);
    expect(state.pending).toHaveLength(4);
    expect(new Set(state.pending.map((job: { jobId: string }) => job.jobId))).toEqual(
      new Set(admitted.map((result) => result.value.job.jobId)),
    );
    await expect(
      getDailySubmissionUsage("concurrent-solver", options),
    ).resolves.toMatchObject({ used: MAX_DAILY_SUBMISSIONS });
    for (const result of admitted) {
      expect(
        github.latestPath(
          submissionArchivePath(
            result.value.job.jobId,
            result.value.job.proofDigest,
            firstDay.toISOString(),
          ),
        ),
      ).not.toBe("");
    }
  });
});

it("releases only the original day's setup reservation, exactly once", () => {
  const day = "2026-08-11";
  const req = { ...input(1), boat: { baseCommitSha: "a".repeat(40), previousRecordId: "first", issuedAt: firstDay.getTime() } };
  const { state } = enqueueQueueState(createEmptyQueueState(day), req, "solver", ownerSecret, firstDay);
  const key = state.active!.ownerKey;
  const failure = { outcome: "rejected" as const, promotionStatus: null, evidenceUrl: null, message: "Boat declined worker setup." };
  const finish = (s: typeof state, setup: boolean) => completeQueueState(s, req.jobId, failure, firstDay, true, setup).state;
  const refunded = finish(state, true);
  expect(refunded.daily.attempts[key]).toBe(0);
  expect(finish(refunded, true).daily.attempts[key]).toBe(0);
  expect(finish(state, false).daily.attempts[key]).toBe(1);
  expect(finish({ ...state, daily: { day: "2026-08-12", attempts: { [key]: 3 } } }, true).daily.attempts[key]).toBe(3);
  for (const metadata of [{ uploaded: true as const }, { memoryReplayOf: input(2).jobId }, { checkerReplayOf: input(2).jobId }]) {
    const active = { ...state.active!, boat: { ...state.active!.boat!, ...metadata } };
    expect(finish({ ...state, active }, true).daily.attempts[key]).toBe(1);
  }
});

describe("parallel leaderboard scheduling", () => {
  const tracks = ["critical-line", "critical-line", "simple-zeros", "simple-zeros"] as const;
  const finish = { outcome: "rejected" as const, promotionStatus: null, message: "test", evidenceUrl: null };
  function fixture() {
    let state = createEmptyQueueState("2026-08-11");
    for (const [i, track] of tracks.entries()) {
      const req = { ...input(i + 1), boat: { track, previousRecordId: "previous", baseCommitSha: "a".repeat(40), issuedAt: firstDay.getTime() } };
      const admission = enqueueQueueState(state, req, "solver", ownerSecret, firstDay);
      expect(admission.result.shouldStart).toBe(i === 0 || i === 2);
      state = admission.state;
    }
    return state;
  }
  it("recovers the signed-in owner's job for the requested leaderboard", () => {
    const state = fixture();
    const lookup = (track?: "critical-line" | "simple-zeros") =>
      inspectOwnerQueueState(state, "solver", ownerSecret, undefined, track);
    expect(lookup()).toMatchObject({ status: "active", job: { jobId: input(1).jobId } });
    expect(lookup("simple-zeros")).toMatchObject({ status: "active", job: { jobId: input(3).jobId } });
    expect(lookup("critical-line")).toMatchObject({ status: "active", job: { jobId: input(1).jobId } });
    state.pending = state.pending.filter(job => job.boat?.track !== "simple-zeros");
    expect(lookup("simple-zeros")).toEqual({ status: "missing" });
  });

  it("limits five independent boards to three workers", () => {
    let state = createEmptyQueueState("2026-08-11");
    const boards = ["critical-line", "simple-zeros", "second-moment", "simple-or-double", "simple-on-line"] as const;
    for (const [index, track] of boards.entries()) {
      const job = { ...input(index + 1), boat: { track, previousRecordId: "previous", baseCommitSha: "a".repeat(40), issuedAt: firstDay.getTime() } };
      state = enqueueQueueState(state, job, "solver", ownerSecret, firstDay).state;
    }
    expect(boards.map((_, i) => inspectQueueState(state, input(i + 1).jobId).status))
      .toEqual(["active", "active", "active", "queued", "queued"]);
    state = completeQueueState(state, input(2).jobId, finish).state;
    expect(inspectQueueState(state, input(4).jobId).status).toBe("active");
  });

  it("starts the other board immediately and advances only the board that finished", () => {
    const state = fixture();
    const second = inspectQueueState(state, input(3).jobId);
    expect(second.status).toBe("active");
    const next = completeQueueState(state, input(3).jobId, finish);
    expect(next.result.next?.jobId).toBe(input(4).jobId);
    expect(inspectQueueState(next.state, input(1).jobId).status).toBe("active");
    expect(inspectQueueState(next.state, input(2).jobId)).toMatchObject({status: "queued", position: 1});
    expect(completeQueueState(next.state, input(3).jobId, finish).changed).toBe(false);
    expect(inspectQueueState(next.state, input(3).jobId).status).toBe("completed");
    expect(next.state.daily.attempts).toEqual(state.daily.attempts);
  });
  it.each([1, 3])("runs the memory retry of job %i beside a different board", i => {
    const state = fixture();
    const original = runnableJobs(state).find(job => job.jobId === input(i).jobId)!;
    original.boat = { ...original.boat!, uploaded: true, workerId: "bx_23456789" };
    const peer = input(i === 1 ? 3 : 1).jobId;
    const retry = retryBoatMemoryState(state, original, input(8).jobId, firstDay.getTime());
    expect(inspectQueueState(retry.state, original.jobId).status).toBe("active");
    expect(retryBoatMemoryState(retry.state, original, input(9).jobId, firstDay.getTime()).changed).toBe(false);
    expect(inspectQueueState(retry.state, peer).status).toBe("active");
    expect(inspectQueueState(retry.state, input(i + 1).jobId).status).toBe("queued");
    const advanced = completeQueueState(retry.state, peer, finish);
    expect(advanced.result.next?.jobId).toBe(input(i === 1 ? 4 : 2).jobId);
    expect(inspectQueueState(advanced.state, input(8).jobId).status).toBe("active");
    const after = completeQueueState(advanced.state, input(8).jobId, finish);
    expect(after.result.next?.jobId).toBe(input(i + 1).jobId);
    expect(after.state.daily).toEqual(state.daily);
  });

  it("reserves each retry’s board and serves other boards while the large worker is busy", () => {
    let state = fixture();
    const retry = (id: number, next: number) => {
      const job = runnableJobs(state).find(j => j.jobId === input(id).jobId)!;
      job.boat = { ...job.boat!, uploaded: true, workerId: "bx_23456789" };
      state = retryBoatMemoryState(state, job, input(next).jobId, firstDay.getTime()).state;
    };
    retry(1, 8);
    retry(3, 9);
    expect(runnableJobs(state).map(job => job.jobId)).toEqual([input(8).jobId]);
    for (const [i, track] of (["simple-or-double", "second-moment"] as const).entries()) {
      state = enqueueQueueState(state, { ...input(i+5), boat: { track, previousRecordId: "previous",
        baseCommitSha: "a".repeat(40), issuedAt: firstDay.getTime() } }, "other", ownerSecret, firstDay).state;
    }
    const ids = () => runnableJobs(state).map(job => job.jobId).sort();
    expect(ids()).toEqual([5,6,8].map(i => input(i).jobId));
    retry(5, 10);
    expect(ids()).toEqual([6,8].map(i => input(i).jobId));
    for (const current of [8, 9]) {
      state = completeQueueState(state, input(current).jobId, finish).state;
      expect(ids()).toContain(input(current + 1).jobId);
      expect(ids()).toContain(input(6).jobId);
      expect(runnableJobs(state).filter(job => job.boat?.memoryReplayOf)).toHaveLength(1);
    }
  });

  it("dispatches all three boards when a legacy job releases its exclusive slot", () => {
    let state = enqueueQueueState(createEmptyQueueState("2026-08-11"), input(1), "solver", ownerSecret, firstDay).state;
    for (const [i, track] of (["critical-line", "simple-zeros", "second-moment"] as const).entries()) {
      state = enqueueQueueState(state, { ...input(i+2), boat: { track, previousRecordId: "previous",
        baseCommitSha: "a".repeat(40), issuedAt: firstDay.getTime() } }, "solver", ownerSecret, firstDay).state;
    }
    expect(runnableJobs(state)).toHaveLength(1);
    const { result } = completeQueueState(state, input(1).jobId, finish);
    expect([result.next, ...result.additionalNext ?? []].map(j => j?.jobId)).toEqual([2,3,4].map(i=>input(i).jobId));
  });
});

it("persists independent setup leases and receipts when three boards update concurrently", async () => {
  const github = fakeQueueGitHub();
  const options = { token: "fixture", ownerSecret, archiveKey, now: firstDay, fetchImplementation: github.fetchImplementation };
  const ids: string[] = [];
  for (const [i, track] of (["critical-line", "simple-zeros", "second-moment"] as const).entries()) {
    const archived = archivedInput(i + 1, "solver");
    const manifest = JSON.stringify({ ...JSON.parse(archived.archive.manifest), track });
    const boat = { track, baseCommitSha: "a".repeat(40), previousRecordId: "old", issuedAt: firstDay.getTime() };
    const input = { ...archived.input, boat, proofDigest: computeDirectProofDigest(manifest, archived.archive.solution) };
    await enqueueVerificationJob(input, "solver", { ...archived.archive, manifest }, options);
    ids.push(input.jobId);
  }
  github.synchronizeNextPatches(2);
  const claims = await Promise.all(ids.map(id => claimBoatSetup(id, firstDay.getTime(), options)));
  expect(claims.every(claim => claim.claimed)).toBe(true);
  expect(claims[0].eligibleIds).toEqual(ids);
  expect(JSON.parse(github.latestState()).schemaVersion).toBe(3);
  github.synchronizeNextPatches(2);
  await Promise.all(ids.map(id => completeVerificationJob(id, {
    outcome: "rejected", promotionStatus: null, message: "test", evidenceUrl: null,
  }, options)));
  const final = JSON.parse(github.latestState());
  expect(final.active).toBeNull();
  expect(final.pending).toHaveLength(0);
  expect(final.completed.map((r: { jobId: string }) => r.jobId).sort()).toEqual(ids);
});
