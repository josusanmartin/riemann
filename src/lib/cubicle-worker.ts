import { z } from "zod";
import { readBoundedText } from "./request-json";
import limits from "../../boat/compact/time-limits.json";

export const cubicleSelected = () => process.env.RIEMANN_VERIFIER_PROVIDER === "cubicle";
export const cubicleConfigured = () => Boolean(process.env.RIEMANN_CUBICLE_API_KEY &&
  /^[a-z0-9][a-z0-9-]{0,62}$/.test(process.env.RIEMANN_CUBICLE_ORG ?? ""));
export const cubicleId = z.string().regex(/^cb_[a-f0-9]{8}-(?:[a-f0-9]{4}-){3}[a-f0-9]{12}$/);
const uuid = z.string().uuid();
const sha = z.string().regex(/^[0-9a-f]{40}$/);
const digest = z.string().regex(/^[0-9a-f]{64}$/);
const service = "riemann-verifier-v1";
const prefix = "/home/cubicle/";
const ttl = limits.workerLifetimeSeconds;
const pinSchema = z.object({ jobId: uuid, kind: z.enum(["competitive", "flow", "qualification"]), sha });
type Pin = z.infer<typeof pinSchema>;
const labels = z.object({ service: z.literal(service), kind: pinSchema.shape.kind, job: uuid,
  revision: sha, digest, size: z.enum(["large","xlarge"]) });
const boxSchema = z.object({
  id: uuid, org: z.object({ name: z.string() }), name: z.string(), state: z.string(),
  baseImage: z.literal("ubuntu-ci"), environment: z.null(), sourceSnapshotId: z.null(), forkedFrom: z.null(),
  size: labels.shape.size, labels, createdAt: z.string().datetime(), pauseOnIdleSeconds: z.literal(600),
});
export class CubicleError extends Error {
  constructor(readonly status: number, readonly code: string) { super(`Cubicle request failed (${status}, ${code})`); }
}
export class CubicleIdentityError extends Error {
  constructor() { super("Cubicle worker identity mismatch"); }
}
function endpoint(id: string) { return "/boxes/" + uuid.parse(cubicleId.parse(id).slice(3)); }

async function request(path: string, method = "GET", data?: object | string, key?: string, timeoutMs = 15000) {
  if (!cubicleConfigured()) throw new Error("Missing Cubicle configuration");
  const raw = typeof data === "string";
  const res = await fetch("https://api.cubicle.sh/v1" + path, {
    method, cache: "no-store", redirect: "error", signal: AbortSignal.timeout(timeoutMs),
    headers: {
      Authorization: "Bearer " + process.env.RIEMANN_CUBICLE_API_KEY,
      ...(key ? { "Idempotency-Key": key } : {}),
      ...(data === undefined ? {} : { "Content-Type": raw ? "application/octet-stream" : "application/json" }),
    },
    body: raw ? Buffer.from(data,"utf8") : data === undefined ? undefined : JSON.stringify(data),
  });
  if (!res.ok) {
    const err = await readBoundedText(res, 8192).then(s=>JSON.parse(s)).catch(()=>null);
    const code = err?.error?.code ?? err?.code;
    throw new CubicleError(res.status, typeof code === "string" && /^[a-z0-9_]{1,48}$/.test(code) ? code : "unknown");
  }
  return res;
}
async function json(path: string, method = "GET", data?: object, key?: string) {
  return JSON.parse(await readBoundedText(await request(path,method,data,key), 1_500_000));
}
function inspect(input: unknown, id?: string, expected?: Pin) {
  const b = boxSchema.safeParse(input);
  if (!b.success) throw new CubicleIdentityError();
  const box = b.data;
  if (box.org.name !== process.env.RIEMANN_CUBICLE_ORG || box.name !== "rz-" + box.labels.job ||
      box.size !== box.labels.size || (id && "cb_" + box.id !== id) ||
      (expected && (expected.jobId !== box.labels.job || expected.sha !== box.labels.revision ||
       expected.kind !== box.labels.kind))) throw new CubicleIdentityError();
  return box;
}

export async function createCubicle(pin: Pin, proofDigest: string, large: boolean) {
  pinSchema.parse(pin);
  digest.parse(proofDigest);
  const size = large ? "xlarge" : "large";
  const raw = await json("/boxes","POST",{
    org: process.env.RIEMANN_CUBICLE_ORG, name:"rz-"+pin.jobId, size, baseImage:"ubuntu-ci",
    labels:{service,kind:pin.kind,job:pin.jobId,revision:pin.sha,digest:proofDigest,size},
    pauseOnIdleSeconds:600, wait:false,
  },"create-"+pin.jobId);
  const b=inspect(raw,undefined,pin);
  if (b.labels.digest!==proofDigest || b.size!==size) throw new CubicleIdentityError();
  return cubicleId.parse("cb_"+b.id);
}

async function list() {
  const boxes = [];
  const query = new URLSearchParams({org:process.env.RIEMANN_CUBICLE_ORG ?? "",label:"service:"+service});
  for (let i=0;i<20;i++) {
    const page = z.object({items:z.array(z.unknown()),next:z.string().nullable()}).parse(await json("/boxes?"+query));
    for (const raw of page.items) boxes.push(inspect(raw));
    if (!page.next) return boxes;
    query.set("cursor",page.next);
  }
  throw new Error("Cubicle worker listing incomplete");
}
export async function findCubicle(jobId: string) {
  uuid.parse(jobId);
  const found = (await list()).filter(b => b.labels.job === jobId && b.labels.kind==="competitive");
  if (found.length>1) throw new CubicleIdentityError();
  return found.length ? "cb_"+found[0].id : undefined;
}

export async function deleteCubicle(id: string) {
  const path = endpoint(id);
  try {
    const box=inspect(await json(path),id);
    if (box.state !== "deleting") {
      const result = await request(path, "DELETE");
      await result.body?.cancel();
    }
  } catch (e) {
    if (!(e instanceof CubicleError && e.status===404)) throw e;
  }
}
// The provider retains paused disks. Retry cleanup after an interrupted DELETE.
// Allow for a stale queue read and never remove a job that still owns a slot.
export async function reapCubicle(running: string[]) {
  if (!cubicleConfigured()) return;
  for (const box of await list()) {
    if (box.state === "deleting" || running.includes(box.labels.job)) continue;
    const age = Date.now() - Date.parse(box.createdAt);
    const expired = age > (ttl + 300) * 1000;
    const retired = box.labels.kind === "competitive" && age > 300000 &&
      ["paused", "failed"].includes(box.state);
    if (expired || retired) await deleteCubicle("cb_" + box.id);
  }
}

export async function cubicleBusy(eligible: string[] | null) {
  const all=await list();
  return all.some(b=> b.labels.kind==="flow" || (eligible && !eligible.includes(b.labels.job)));
}

function filePath(id: string, file: string) {
  if (!/^(?:riemann-(?:source-revision|stages\.tsv|receipt\.json|proof\.log)|riemann-incoming\/(?:notification|solution|ready|manifest))$/.test(file))
    throw new Error("Invalid verifier file");
  return endpoint(id)+"/files?path="+encodeURIComponent(prefix+file);
}
export async function readCubicleFile(id:string, file:string, timeout=15000) {
  return readBoundedText(await request(filePath(id,file),"GET",undefined,undefined,timeout), 1_500_000);
}

export async function assertCubicle(id: string, pin: Pin) {
  const b=inspect(await json(endpoint(id)),id,pinSchema.parse(pin));
  if (b.state!=="running") throw new Error("Waiting for Cubicle to start");
  const marker=await readCubicleFile(id,"riemann-source-revision",5000);
  if (marker.trim()!==pin.sha) throw new CubicleIdentityError();
}

// A lost response can be retried on the same VM. No source or credential is
// interpolated into argv. The supervisor receives the source after checkout.
export async function stageCubicle(id:string, manifest:string, solution:string, proofDigest:string,
  pin:Pin, notification?:{jobId:string;token:string}) {
  pinSchema.parse(pin);digest.parse(proofDigest);
  if (notification && notification.jobId!==pin.jobId) throw new CubicleIdentityError();
  const path=endpoint(id);
  const until=Date.now()+(pin.kind==="competitive"?45000:115000);
  let b=inspect(await json(path),id,pin);
  while (["creating","starting"].includes(b.state) && Date.now()<until) {
    await new Promise(resolve=>setTimeout(resolve,1500));
    b=inspect(await json(path),id,pin);
  }
  if (b.labels.digest!==proofDigest) throw new CubicleIdentityError();
  if (b.state!=="running") throw new Error("Waiting for Cubicle to start");
  const setup=`set -euo pipefail
cd "$HOME"
git init -q riemann-site
git -C riemann-site fetch --quiet --depth=1 https://github.com/josusanmartin/riemann.git ${pin.sha}
git -C riemann-site checkout --quiet --detach FETCH_HEAD
test "$(git -C riemann-site rev-parse HEAD)" = ${pin.sha}
mkdir -m 700 riemann-incoming
printf '%s\\n' ${pin.sha} > riemann-source-revision.tmp
mv riemann-source-revision.tmp riemann-source-revision
exec bash riemann-site/boat/verify-job.sh ${proofDigest} ${pin.kind} ${b.size==="xlarge"?"28G":"12G"}`;
  const cmd=await json(path+"/commands","POST",{argv:["/bin/bash","-c",setup],timeoutSeconds:ttl,wait:false},"check-"+pin.jobId);
  uuid.parse(cmd.id);
  while (true) {
    try { await assertCubicle(id,pin); break; }
    catch (e) {
      if (!(e instanceof CubicleError && e.status===404 && Date.now()<until)) throw e;
      await new Promise(resolve=>setTimeout(resolve,1300));
    }
  }
  const files=[["manifest",manifest],["solution",solution]];
  if (notification) files.push(["notification",JSON.stringify(notification)]);
  files.push(["ready",proofDigest]);
  for (const [file,body] of files) {
    const res=await request(filePath(id,"riemann-incoming/"+file),"PUT",body,undefined,30000);
    await res.body?.cancel();
  }
}

export async function cubicleState(id:string, proofDigest:string) {
  const path=endpoint(id);
  const b=inspect(await json(path),id);
  if(b.labels.digest!==proofDigest) throw new CubicleIdentityError();
  if (["failed", "deleting"].includes(b.state)) return "failed";
  const cmds=z.object({items:z.array(z.object({state:z.string(),exitCode:z.number().nullable()})),next:z.string().nullable()})
    .parse(await json(path+"/commands"));
  if(cmds.items.length!==1 || cmds.next) throw new CubicleIdentityError();
  const entry=cmds.items[0];
  if(entry.state==="pending"||entry.state==="running") return "running";
  if (entry.state!=="complete" || entry.exitCode!==0) return "failed";
  // A missed callback may leave the receipt on a paused disk before the next
  // scheduled sweep. Resume only the completed, identified box to read it.
  if (b.state==="paused") {
    const resumed=inspect(await json(path+"/start","POST",{wait:false}),id);
    if (resumed.labels.digest!==proofDigest) throw new CubicleIdentityError();
    return resumed.state==="running" ? "done":"restoring";
  }
  return b.state==="running" ? "done":"restoring";
}
