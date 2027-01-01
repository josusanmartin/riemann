import {
  cubicleSelected, cubicleConfigured, cubicleId, createCubicle, findCubicle,
  deleteCubicle, assertCubicle, stageCubicle, readCubicleFile, cubicleState, cubicleBusy,
  CubicleError,
} from "./cubicle-worker";
import limits from "../../boat/compact/time-limits.json";
import { readBoundedText } from "./request-json";
import { randomUUID } from "node:crypto";
import { z } from "zod";
import { e2bVerificationResultSchema } from "./e2b-verifier";
import type { PreparedDirectSubmission } from "./direct-submission";

// Keep the signed queue protocol stable. New allocations follow the selected
// provider. Reads, cleanup and callbacks always follow the durable worker ID.
export function boatSelected() {
  return cubicleSelected() || process.env.RIEMANN_VERIFIER_PROVIDER === "boat";
}
export function boatConfigured() {
  return cubicleSelected() ? cubicleConfigured() : !!process.env.RIEMANN_BOAT_API_KEY;
}
export const workerId = z
  .string()
  .regex(/^bx_[23456789abcdefghjkmnpqrstuvwxyz]{8}$/).or(cubicleId);
export const workerLifetime = limits.workerLifetimeSeconds * 1000;
const commit = z.string().regex(/^[0-9a-f]{40}$/);
const digest = z.string().regex(/^[0-9a-f]{64}$/);

export class BoatIdentityMismatchError extends Error {
  constructor() { super("Boat worker identity does not match the admitted job"); }
}
type WorkerPin = { jobId: string; kind: "flow" | "competitive"; sha: string };

export class BoatError extends Error {
  constructor(
    readonly status: number,
    readonly code: string,
    readonly operation?: string,
  ) {
    super(`Boat returned ${status} (${code})`);
  }
}

function safeBoatCode(value: unknown): string {
  return typeof value === "string" && /^[a-z][a-z0-9_]{0,47}$/i.test(value) ? value : "unknown";
}

async function api(
  path: string,
  method = "GET",
  body?: unknown,
  idempotencyKey?: string,
  timeoutMs = 75_000,
  operation?: string,
) {
  const key = process.env.RIEMANN_BOAT_API_KEY;
  if (!key) throw new Error("Boat verification is not configured");
  const response = await fetch(`https://boat.dev/api/v1${path}`, {
    method,
    cache: "no-store",
    redirect: "error",
    signal: AbortSignal.timeout(timeoutMs),
    headers: {
      Authorization: `Bearer ${key}`,
      "Content-Type": "application/json",
      ...(idempotencyKey ? { "Idempotency-Key": idempotencyKey } : {}),
    },
    body: body === undefined ? undefined : JSON.stringify(body),
  });
  // File reads can contain output from the submitted proof. Cap the transfer
  // before decoding JSON, including when the provider omits Content-Length.
  const data = await readBoundedText(response, 1_500_000)
    .then(text => JSON.parse(text))
    .catch(() => null);
  if (!response.ok || data?.ok !== true)
    throw new BoatError(
      response.status,
      safeBoatCode(data?.code ?? data?.error?.code),
      operation,
    );
  return data;
}

export async function createBoatWorker(
  jobId: string,
  sha: string,
  proofDigest: string,
  kind: "flow" | "competitive",
  highMemory = false,
) {
  z.string().uuid().parse(jobId);
  commit.parse(sha);
  digest.parse(proofDigest);
  if (cubicleSelected()) return createCubicle({jobId,kind,sha},proofDigest,highMemory);
  const setupScript = `set -euo pipefail
cd "$HOME"
git init -q riemann-site
git -C riemann-site fetch --quiet --depth=1 https://github.com/josusanmartin/riemann.git ${sha}
git -C riemann-site checkout --quiet --detach FETCH_HEAD
actual=$(git -C riemann-site rev-parse HEAD)
test "$actual" = ${sha}
mkdir -p "$HOME/riemann-incoming"
printf '%s\\n' "$actual" > "$HOME/riemann-source-revision.tmp"
mv "$HOME/riemann-source-revision.tmp" "$HOME/riemann-source-revision"
exec bash riemann-site/boat/verify-job.sh ${proofDigest} ${kind} ${highMemory ? "28G" : "12G"}`;
  const data = await api(
    "/sandboxes",
    "POST",
    {
      type: highMemory ? "xlarge" : "large",
      name: `Riemann ${kind} ${jobId}`,
      org: "personal",
      environment: "riemann-production",
      visibility: "private",
      noEnv: true,
      snapshots: false,
      monitoring: false,
      ttlSeconds: workerLifetime / 1000,
      labels: { service: "riemann", kind, job: jobId, revision: sha },
      setupScript,
    },
    jobId,
    20_000,
  );
  return workerId.parse(data.sandbox?.id);
}

/** Recover an allocation whose POST response or queue commit was lost. */
export async function findCompetitiveWorker(jobId: string) {
  z.string().uuid().parse(jobId);
  if (cubicleSelected()) return findCubicle(jobId);
  const label = encodeURIComponent(`job=${jobId}`);
  const data = await api(`/sandboxes?label=${label}`, "GET", undefined, undefined, 15_000);
  const matches = z.array(z.object({
    id: workerId, state: z.string(), labels: z.record(z.string(), z.string()),
  })).parse(data.sandboxes).filter(box => box.labels.job === jobId &&
    box.labels.service === "riemann" && box.labels.kind === "competitive" &&
    !["stopped", "archived", "deleted", "error"].includes(box.state));
  if (matches.length > 1) throw new Error("Ambiguous Boat allocation");
  return matches[0]?.id;
}

export async function stopBoatWorker(id: string) {
  if (cubicleId.safeParse(id).success) return deleteCubicle(id);
  try {
    await api(`/sandboxes/${workerId.parse(id)}/stop`, "POST", {});
  } catch (error) {
    if (error instanceof BoatError && error.status === 404) return;
    if (error instanceof BoatError && error.status === 409) {
      const info = (await api(`/sandboxes/${workerId.parse(id)}`)).sandbox;
      if (["stopped", "archived", "deleted"].includes(info?.state)) return;
    }
    throw error;
  }
}

export async function assertBoatWorkerIdentity(id: string, pin: WorkerPin) {
  if (cubicleId.safeParse(id).success) return assertCubicle(id,pin);
  commit.parse(pin.sha);
  z.string().uuid().parse(pin.jobId);
  const worker = `/sandboxes/${workerId.parse(id)}`;
  const info = (await api(worker, "GET", undefined, undefined, 15_000, "Inspect assigned worker")).sandbox;
  if (
    info.environment !== "riemann-production" ||
    info.holdsCreatorLogins !== false ||
    info.snapshots !== false ||
    info.labels?.service !== "riemann"
  ) {
    throw new Error("Boat worker isolation check failed");
  }
  if (info.labels.job !== pin.jobId || info.labels.kind !== pin.kind ||
      (info.labels.revision !== undefined && info.labels.revision !== pin.sha)) throw new BoatIdentityMismatchError();

  // Older in-flight workers predate the explicit marker. Their detached HEAD
  // proves the same commit. A matching provider label alone is insufficient.
  const legacy = info.labels.revision === undefined;
  const marker = legacy ? "riemann-site/.git/HEAD" : "riemann-source-revision";
  const deadline = Date.now() + (pin.kind === "flow" ? 90_000 : 0);
  for (;;) {
    let revision: string | undefined;
    try { revision = (await readBoatFile(id, marker, 5_000, "Read worker revision")).trim(); }
    catch (error) {
      const pending = error instanceof BoatError && (error.status === 404 ||
        ([400, 409].includes(error.status) && ["not_found", "file_not_found", "ENOENT"].includes(error.code)));
      if (!pending) throw error;
    }
    if (revision === pin.sha) break;
    if (revision !== undefined && !(legacy && /^ref: refs\/heads\//.test(revision))) throw new BoatIdentityMismatchError();
    if (Date.now() >= deadline) throw new Error("Boat verifier checkout is still preparing");
    await new Promise(resolve => setTimeout(resolve, 1000));
  }
}

export async function stageBoatFiles(
  id: string,
  manifest: string,
  solution: string,
  proofDigest: string,
  pin: WorkerPin,
  notification?: { jobId: string; token: string },
) {
  if (notification && notification.jobId !== pin.jobId) throw new BoatIdentityMismatchError();
  if (cubicleId.safeParse(id).success) return stageCubicle(id,manifest,solution,proofDigest,pin,notification);
  await assertBoatWorkerIdentity(id, pin);
  const worker = `/sandboxes/${workerId.parse(id)}`;
  const path = `${worker}/files`;
  for (const [file, content] of [
    ["manifest", manifest],
    ["solution", solution],
    ...(notification ? [["notification", JSON.stringify(notification)]] : []),
    ["ready", proofDigest],
  ]) {
    const destination = `riemann-incoming/${file}`;
    if (file !== "solution" || content.length <= 2_000_000) {
      try {
        await api(path, "PUT", { path: destination, content, encoding: "utf8" },
          undefined, 15_000, `Write ${file}`);
        continue;
      } catch (error) {
        if (file !== "solution" || !(error instanceof BoatError) || ![400, 413].includes(error.status)) throw error;
      }
    }
    {
      // Large projects and rejected inline writes use an atomic raw PUT.
      // Never copy the worker key to the signed endpoint or follow redirects.
      const ticket = await api(path + "/upload-url", "POST", { path: destination, ttlSeconds: 120 },
        undefined, 15_000, "Request source upload URL");
      const url = new URL(ticket.url);
      if (ticket.type !== "file.upload_url" || ticket.method !== "PUT" ||
          ![destination, "/home/user/" + destination].includes(ticket.path) || url.protocol !== "https:" || url.username || url.password ||
          (url.port && url.port !== "443") || !(url.hostname === "boat.dev" || url.hostname.endsWith(".boat.dev"))) {
        throw new Error("Unexpected Boat upload destination");
      }
      const response = await fetch(url, { method: "PUT", redirect: "error", body: Buffer.from(content, "utf8"),
        headers: { "Content-Type": "application/octet-stream" }, signal: AbortSignal.timeout(30_000) });
      await response.body?.cancel();
      if (!response.ok) throw new BoatError(response.status, "raw_upload_failed", "Upload source bytes");
    }
  }
}

export async function readBoatFile(id: string, file: string, timeoutMs = 75_000, operation?: string): Promise<string> {
  if (cubicleId.safeParse(id).success) return readCubicleFile(id,file,timeoutMs);
  const data = await api(
    `/sandboxes/${workerId.parse(id)}/files?path=${encodeURIComponent(file)}&encoding=utf8`,
    "GET", undefined, undefined, timeoutMs, operation,
  );
  return z.string().parse(data.content);
}

async function withWorkerTimeline(id: string, log: string) {
  const raw = await readBoatFile(id, "riemann-stages.tsv", 5000).catch(() => "");
  const phases = new Set(["workspace", "lean-toolchain", "foundation", "node-dependencies",
    "wait-verifier-tools", "wait-zeta-runtime", "prepare-worker", "check-upload", "isolate-proof", "check-proof", "seal-receipt"]);
  const entries = raw.slice(0, 4096).split("\n").flatMap(line => {
    const parts = line.split("\t");
    if (parts.length !== 3) return [];
    const [time, phase, event] = parts;
    if (!/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/.test(time) || !phases.has(phase) || !/^(start|exit=\d{1,3})$/.test(event)) return [];
    return [`${time}  ${phase}  ${event}`];
  });
  if (!entries.length) return log;
  const timeline = "\n\nWorker stages (UTC)\n" + entries.join("\n");
  const room = 100_000 - timeline.length;
  if (log.length <= room) return log + timeline;
  const marker = "\n[... verifier output omitted ...]\n";
  return log.slice(0, 20_000) + marker + log.slice(-(room - 20_000 - marker.length)) + timeline;
}

export async function boatResult(
  id: string,
  expires: number,
  submissionId: string | (() => Promise<string>),
  proofDigest: string,
  receiptReady = false,
) {
  const unavailable = async (message: string, log = "") => ({
    schemaVersion: 1 as const,
    status: "rejected" as const,
    submissionId:
      typeof submissionId === "string" ? submissionId : await submissionId(),
    proofDigest,
    completedAt: new Date().toISOString(),
    log,
    message,
  });
  const cubicle = cubicleId.safeParse(id).success;
  const provider = cubicle ? "Cubicle" : "Boat";
  let info;
  try {
    info = cubicle ? { setupStatus: await cubicleState(id,proofDigest), state: "running" } : (await api(`/sandboxes/${workerId.parse(id)}`)).sandbox;
  } catch (error) {
    if ((error instanceof BoatError || error instanceof CubicleError) && error.status === 404)
      return unavailable(`The ${provider} worker expired before returning a receipt.`);
    throw error;
  }
  if (info.setupStatus === "restoring" && Date.now() < expires + 180_000) return null;
  const stopped = info.setupStatus === "failed" || info.state === "error" || info.state === "archived";
  if (!stopped && (receiptReady || info.setupStatus === "done")) {
    const result = e2bVerificationResultSchema.parse(JSON.parse(await readBoatFile(id, "riemann-receipt.json")));
    if (result.status === "rejected") result.log = await withWorkerTimeline(id, result.log);
    return result;
  }
  if (stopped || Date.now() >= expires) {
    const message = stopped
      ? `The ${provider} worker stopped before sealing a verification result.`
      : `The ${provider} worker reached its operational time limit.`;
    // Only the isolated proof process output is suitable for submitters.
    const output = await readBoatFile(id, "riemann-proof.log").catch(() => "");
    return unavailable(message, await withWorkerTimeline(id, output ? output.slice(-100_000) : message));
  }
  return null;
}

// Include workers still shutting down: their VM can outlive its queue receipt.
// Account-wide non-verifier workloads are outside this scheduler.
export async function verifierCapacityBusy(eligibleIds: string[]) {
  if (cubicleSelected()) return cubicleBusy(eligibleIds);
  const query = new URLSearchParams({ label: "service=riemann",
    state: "init,provisioning,provisioned,cloning,ready,idle,running,archiving" });
  const box = z.object({ labels: z.record(z.string(), z.string()) });
  let cursor: string | undefined;
  do {
    if (cursor) query.set("cursor", cursor);
    const data = await api(`/sandboxes?${query}`, "GET", undefined, undefined, 15_000);
    if (z.array(box).parse(data.sandboxes).some(({ labels }) =>
      labels.service === "riemann" && (labels.kind === "flow" ||
        (labels.kind === "competitive" && !eligibleIds.includes(labels.job))))) return true;
    cursor = data.pageInfo?.nextCursor;
  } while (cursor);
  return false;
}

export async function activeBoatFlow() {
  if (cubicleSelected()) return cubicleBusy(null);
  const data = await api("/sandboxes?label=kind%3Dflow", "GET", undefined, undefined, 15_000);
  return z
    .array(
      z.object({
        state: z.string(),
        setupStatus: z.string().nullable().optional(),
        labels: z.record(z.string(), z.string()),
      }),
    )
    .parse(data.sandboxes)
    .some(
      (s) =>
        s.labels.service === "riemann" &&
        s.labels.kind === "flow" &&
        s.setupStatus !== "done" &&
        s.setupStatus !== "failed" &&
        !["archived", "error", "deleted"].includes(s.state),
    );
}

export async function startBoatFlow(
  input: PreparedDirectSubmission & { baseCommitSha: string },
) {
  const jobId = randomUUID();
  const id = await createBoatWorker(
    jobId,
    input.baseCommitSha,
    input.proofDigest,
    "flow",
    true,
  );
  try {
    await stageBoatFiles(id, input.manifest, input.solution, input.proofDigest, { jobId, kind: "flow", sha: input.baseCommitSha });
  } catch (error) {
    await stopBoatWorker(id).catch(() => undefined);
    throw error;
  }
  return { jobId, sandboxId: cubicleId.safeParse(id).success ? `boat-cb-${id.slice(3)}` : `boat-${id.slice(3)}` };
}
export function flowWorkerId(handle: string) {
  if (handle.startsWith("boat-cb-")) return cubicleId.parse(`cb_${handle.slice(8)}`);
  return workerId.parse(`bx_${handle.slice(5)}`);
}
