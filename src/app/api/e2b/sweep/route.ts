import { reapCubicle } from "@/lib/cubicle-worker";
import { reconcileBoat } from "@/lib/boat-queue";
import { timingSafeEqual } from "node:crypto";
import {
  inspectE2BVerificationProgress,
  killE2BSandbox,
  readE2BVerification,
} from "@/lib/e2b-verifier";
import { readQueuedE2BJobMetadata } from "@/lib/e2b-queue";
import {
  describePromotionError,
  isGitHubPromotionConfigured,
  UnpublishableResultError,
} from "@/lib/github-promotion";
import {
  assertE2BResultMatchesJob,
  promoteE2BResult,
} from "@/lib/submission-finalization";
import {
  advanceVerificationQueue,
  assertQueueJobMatches,
  ensureQueuedJobRunning,
} from "@/lib/queue-orchestration";
import {
  getRunnableVerificationJobs,
  type QueuedVerificationJob,
} from "@/lib/submission-queue";
import { describeVerifierRejection } from "@/lib/verifier-feedback";

export const runtime = "nodejs";
export const maxDuration = 60;

function noStore(status: number, body: object): Response {
  return Response.json(body, {
    status,
    headers: { "Cache-Control": "no-store" },
  });
}

function authorized(request: Request): boolean {
  const secret = process.env.CRON_SECRET;
  const supplied = request.headers.get("authorization");
  if (!secret || !supplied) return false;
  const expected = Buffer.from(`Bearer ${secret}`, "utf8");
  const actual = Buffer.from(supplied, "utf8");
  return expected.length === actual.length && timingSafeEqual(expected, actual);
}

export async function GET(request: Request): Promise<Response> {
  if (!authorized(request)) return noStore(401, { error: "unauthorized" });
  if (!isGitHubPromotionConfigured()) {
    return noStore(503, { error: "promotion_not_configured" });
  }

  let activeQueueJob: QueuedVerificationJob | null = null;
  try {
    const running = await getRunnableVerificationJobs();
    await reapCubicle(running.map(j => j.jobId)).catch(() => console.error("Cubicle cleanup pending"));
    activeQueueJob = running[0] ?? null;
    if (!activeQueueJob) return noStore(200, { status: "idle" });
    if (activeQueueJob.boat) {
      const results = await Promise.allSettled(running.map(async job => {
        if (!job.boat?.uploaded) {
          // Keep retrying the same assignment within the setup window even
          // when nobody is polling and a sweep first discovers this board.
          await ensureQueuedJobRunning(job);
          return { jobId: job.jobId, track: job.boat?.track ?? "critical-line", status: "running" };
        }
        const result = await reconcileBoat(job);
        const status = result.status === "running" ? "running" : result.status === "rejected"
          ? "rejected-cleaned" : result.promotion.status === "superseded" ? "superseded" : "promoted";
        return { jobId: job.jobId, track: job.boat?.track ?? "critical-line", status };
      }));
      const jobs = results.flatMap(result => result.status === "fulfilled" ? [result.value] : []);
      for (const result of results) {
        if (result.status === "rejected") console.error("Verifier sweep failed", result.reason);
      }
      if (jobs.length !== running.length) return noStore(503, { error: "sweep_failed", jobs });
      const finished = jobs.find(job => job.status !== "running");
      return noStore(200, finished ? { status: finished.status, jobs } : { error: "result_not_ready", jobs });
    }
    const job = await readQueuedE2BJobMetadata(activeQueueJob.sandboxId);
    assertQueueJobMatches(activeQueueJob, job);
    const runnerState = await ensureQueuedJobRunning(activeQueueJob);
    if (runnerState === "running") {
      const progress = await inspectE2BVerificationProgress(
        job.sandboxId,
        job.jobId,
      );
      console.info("E2B verification result not ready", {
        jobId: job.jobId,
        sandboxId: job.sandboxId,
        ...progress,
      });
      return noStore(503, {
        error: "result_not_ready",
        submissionId: job.submissionId,
        message:
          "The verifier is still running and remains available for a later retry.",
      });
    }
    const result = await readE2BVerification(job.sandboxId, job.jobId);
    if (!result) {
      const progress = await inspectE2BVerificationProgress(
        job.sandboxId,
        job.jobId,
      );
      console.info("E2B verification result not ready", {
        jobId: job.jobId,
        sandboxId: job.sandboxId,
        ...progress,
      });
      return noStore(503, {
        error: "result_not_ready",
        submissionId: job.submissionId,
        message: "The paused sandbox remains available for a later retry.",
      });
    }
    assertE2BResultMatchesJob(job, result);
    if (result.status === "rejected") {
      const feedback = describeVerifierRejection(result.log, result.message);
      await advanceVerificationQueue(job.jobId, {
        outcome: "rejected",
        promotionStatus: null,
        message: feedback.detail,
        feedback,
        evidenceUrl: null,
        completedAt: result.completedAt,
      }, result.log);
      await killE2BSandbox(job.sandboxId).catch(() => undefined);
      return noStore(200, {
        status: "rejected-cleaned",
        submissionId: job.submissionId,
        feedbackCode: feedback.code,
      });
    }
    try {
      const promotion = await promoteE2BResult(job, result);
      await advanceVerificationQueue(job.jobId, {
        outcome: "promoted",
        promotionStatus: promotion.status,
        message: null,
        evidenceUrl: promotion.evidenceUrl,
        completedAt: result.completedAt,
      }, result.log);
      await killE2BSandbox(job.sandboxId).catch(() => undefined);
      return noStore(200, { status: "promoted", promotion });
    } catch (error) {
      if (error instanceof UnpublishableResultError) {
        const message = describePromotionError(error);
        await advanceVerificationQueue(job.jobId, {
          outcome: "superseded",
          promotionStatus: null,
          message,
          evidenceUrl: null,
          completedAt: result.completedAt,
        }, result.log);
        await killE2BSandbox(job.sandboxId).catch(() => undefined);
        return noStore(200, {
          status: "superseded",
          message,
        });
      }
      throw error;
    }
  } catch (error) {
    const { SandboxNotFoundError } = await import("e2b");
    if (activeQueueJob && error instanceof SandboxNotFoundError) {
      const feedback = describeVerifierRejection(
        "",
        "The isolated verifier expired before producing a result.",
      );
      try {
        await advanceVerificationQueue(activeQueueJob.jobId, {
          outcome: "rejected",
          promotionStatus: null,
          message: feedback.detail,
          feedback,
          evidenceUrl: null,
        });
      } catch (queueError) {
        console.error("Unable to advance an expired queue job", queueError);
        return noStore(503, { error: "expired_queue_advance_failed" });
      }
      return noStore(200, { status: "expired-advanced" });
    }
    console.error("Unable to sweep a paused E2B verification", error);
    return noStore(503, {
      error: "sweep_failed",
      message: "The paused verification remains available for a later retry.",
    });
  }
}
