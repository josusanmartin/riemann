import type { QueuedVerificationJob } from "./submission-queue";

export const setupLimitMs = 3 * 60_000;
export const setupRetryMs = 10_000;

export function boatProgress(job: QueuedVerificationJob) {
  const b = job.boat!;
  const stage = b.uploaded ? "checking" : b.workerId ? "staging" : "allocation";
  const info = {
    allocation: "Requesting an isolated worker. Setup and transfer have a 3-minute retry window.",
    staging: "Confirming the pinned source revision and transferring the proof. Large projects may take longer.",
    checking: b.track === "simple-on-line"
      ? "The worker checks the submitted source without the supplied RH proof, then replays the exported certificate in two kernels. Replay time depends on the proof."
      : "The worker checks the submitted source, links the compact RH proof, then replays the exported certificate in two kernels. Replay time depends on the proof.",
  };
  const diagnostic = !b.uploaded && b.setupIssue ? ` Last setup issue: ${b.setupIssue}.` : "";
  return {
    status: "running" as const, stage,
    stageStartedAt: (b.uploaded ? b.stagedAt : b.workerId ? b.assignedAt : b.startedAt) ?? null,
    proofDigest: job.proofDigest,
    message: info[stage] + diagnostic + (b.memoryReplayOf ? " This is the larger memory-retry worker." : ""),
  };
}
