import type { RetainedVerifierOutput } from "./submission-archive";
import { scheduleBoatSetup } from "./boat-queue";
import {
  launchQueuedE2BVerification,
  pauseQueuedE2BVerification,
  readQueuedE2BJobMetadata,
  type QueuedE2BRunnerState,
} from "@/lib/e2b-queue";
import { killE2BSandbox } from "@/lib/e2b-verifier";
import {
  completeVerificationJob,
  inspectVerificationJob,
  readPublishedRecordId,
  type QueueAdvance,
  type QueueCompletionInput,
  type QueueInspection,
  type QueueAdmission,
  type QueuedVerificationJob,
} from "@/lib/submission-queue";
import {
  describeVerifierRejection,
  recordSupersededFeedback,
} from "@/lib/verifier-feedback";

type QueueCoordinates = {
  sandboxId: string;
  jobId: string;
  proofDigest: string;
};

export class VerifierOccupiedByFlowTestError extends Error {
  constructor() {
    super("The operator flow test currently owns the linear verifier");
    this.name = "VerifierOccupiedByFlowTestError";
  }
}

export function assertQueueJobMatches(
  queued: QueuedVerificationJob,
  coordinates: QueueCoordinates,
): void {
  if (
    queued.sandboxId !== coordinates.sandboxId ||
    queued.jobId !== coordinates.jobId ||
    queued.proofDigest !== coordinates.proofDigest
  ) {
    throw new Error(
      "The durable queue entry does not match the verification job",
    );
  }
}

export async function ensureQueuedJobRunning(
  job: QueuedVerificationJob,
): Promise<QueuedE2BRunnerState> {
  if (job.boat) {
    scheduleBoatSetup(job);
    return "running";
  }
  const { hasActiveE2BFlowTest } = await import("@/lib/e2b-flow-test");
  if (await hasActiveE2BFlowTest()) {
    throw new VerifierOccupiedByFlowTestError();
  }
  return launchQueuedE2BVerification(job);
}

export function ensureQueuedJobPaused(
  job: QueuedVerificationJob,
): Promise<void> {
  if (job.boat) return Promise.resolve();
  return pauseQueuedE2BVerification(job.sandboxId);
}

export async function reconcileQueuedJobPause(
  job: QueuedVerificationJob,
): Promise<QueueInspection> {
  await ensureQueuedJobPaused(job);
  const latest = await inspectVerificationJob(job.jobId);
  if (latest.status === "active") {
    assertQueueJobMatches(latest.job, job);
    await ensureQueuedJobRunning(latest.job);
  }
  return latest;
}

type InitialQueueTransitionDependencies = {
  start: (job: QueuedVerificationJob) => Promise<unknown>;
  reconcile: (job: QueuedVerificationJob) => Promise<QueueInspection>;
};

export async function applyInitialQueueTransition(
  admission: QueueAdmission,
  dependencies: InitialQueueTransitionDependencies = {
    start: ensureQueuedJobRunning,
    reconcile: reconcileQueuedJobPause,
  },
): Promise<boolean> {
  if (admission.shouldStart) {
    await dependencies.start(admission.job);
    return true;
  }
  return (await dependencies.reconcile(admission.job)).status === "active";
}

// A queued proof is attested against the record that was current when it was
// admitted. Once another record lands, promotion is certain to fail, so running
// it would only occupy that leaderboard’s worker. Any lookup
// failure answers "not stale" so the job runs exactly as it would have before.
async function isSupersededBeforeStart(
  job: QueuedVerificationJob,
  publishedRecordId: string | null,
): Promise<boolean> {
  if (!publishedRecordId) return false;
  // Boat checks the incumbent while holding the setup lease, immediately before allocation.
  if (job.boat) return false;
  try {
    const metadata = await readQueuedE2BJobMetadata(job.sandboxId);
    if (metadata.jobId !== job.jobId) return false;
    return metadata.previousRecordId !== publishedRecordId;
  } catch {
    return false;
  }
}

export async function advanceVerificationQueue(
  jobId: string,
  completion: QueueCompletionInput,
  verifierLog?: RetainedVerifierOutput,
  setupLease?: number,
): Promise<QueueAdvance & { nextStarted: boolean }> {
  const advance = setupLease === undefined
    ? await completeVerificationJob(jobId, completion, {}, verifierLog)
    : await completeVerificationJob(jobId, completion, {}, verifierLog, setupLease);
  if (advance.advanced && advance.receipt) {
    const receipt = advance.receipt;
    console.info("Verification completed", {
      jobId: receipt.jobId, outcome: receipt.outcome, completedAt: receipt.completedAt,
      stage: receipt.feedback?.stage, code: receipt.feedback?.code, logArchived: Boolean(receipt.logArchived),
    });
  }
  if (!advance.advanced) return { ...advance, nextStarted: false };
  const ready: QueuedVerificationJob[] = [];
  const collect = (transition: QueueAdvance) => {
    if (!transition.advanced) return;
    if (transition.next) ready.push(transition.next);
    if (transition.additionalNext) ready.push(...transition.additionalNext);
  };
  collect(advance);
  let started: QueuedVerificationJob | null = null;
  const incumbents = new Map<string, string | null>();
  for (let considered = 0; ready.length && considered < 12; considered++) {
    const next = ready.shift()!;
    const track = next.boat?.track ?? "critical-line";
    let publishedRecordId = incumbents.get(track);
    if (!next.boat && publishedRecordId === undefined) {
      publishedRecordId = await readPublishedRecordId({}, track).catch((error) => {
        console.error("Unable to read the published record before starting a job", error);
        return null;
      });
    }
    if (publishedRecordId !== undefined) incumbents.set(track, publishedRecordId);
    if (await isSupersededBeforeStart(next, publishedRecordId ?? null)) {
      console.warn("Skipping a queued verification superseded by a new record", {
        jobId: next.jobId,
      });
      const stale = next;
      const feedback = recordSupersededFeedback();
      collect(await completeVerificationJob(stale.jobId, {
        outcome: "rejected",
        promotionStatus: null,
        message: feedback.detail,
        feedback,
        evidenceUrl: null,
      }));
      if (!stale.boat) await killE2BSandbox(stale.sandboxId).catch(() => undefined);
      continue;
    }
    try {
      await ensureQueuedJobRunning(next);
      started ??= next;
    } catch (error) {
      const { SandboxNotFoundError } = await import("e2b");
      if (!(error instanceof SandboxNotFoundError)) {
        console.error(
          "Unable to start the next durable verification job",
          error,
        );
        continue;
      }
      console.error("Skipping an expired queued verification sandbox", {
        jobId: next.jobId,
      });
      const feedback = describeVerifierRejection(
        "",
        "The isolated verifier expired before producing a result.",
      );
      collect(await completeVerificationJob(next.jobId, {
        outcome: "rejected",
        promotionStatus: null,
        message: feedback.detail,
        feedback,
        evidenceUrl: null,
      }));
    }
  }
  return { ...advance, next: started ?? ready[0] ?? null, nextStarted: Boolean(started) };
}
