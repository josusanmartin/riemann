import { createCipheriv, createDecipheriv, createHash, randomBytes } from "node:crypto";
import { z } from "zod";
import type { RecordEntry } from "./challenge";
import { publicRecords } from "./records";
import { requireSubmissionArchiveKey } from "./submission-archive";

export const creditTag = "riemann-record-credits-v1";
const nameSchema = z.string().max(200).transform(value => value.normalize("NFC").trim())
  .pipe(z.string().min(1).max(100).regex(/^[^\p{Cc}\p{Cf}\p{Zl}\p{Zp}<>]+$/u));
const stored = z.record(z.string().regex(/^[a-z0-9][a-z0-9-]{0,79}$/), z.object({
  name: nameSchema, source: z.string().regex(/^[a-f0-9]{40}$/),
}).strict());
type Credits = z.infer<typeof stored>;
const endpoint = "https://api.github.com/repos/josusanmartin/riemann/contents/runtime/record-credits.json";
const branch = "automation-queue";
const prefix = "https://github.com/josusanmartin/riemann/";

export function parsePublicName(input: unknown) {
  const name = nameSchema.safeParse(input);
  return name.success ? name.data : null;
}

function sourceCommit(record: RecordEntry) {
  const sha = record.sourceUrl.slice((prefix + "blob/").length).split("/")[0];
  return record.status === "kernel-verified" && record.github && /^[0-9a-f]{40}$/.test(sha) &&
    record.sourceUrl === prefix + "blob/" + sha + "/submissions/" + record.id + "/submission.json" ? sha : null;
}

// A displayed handle or an old login-based receipt is not proof of ownership.
export function publishedRecordFor(receipt: { outcome: string; evidenceUrl: string | null } | undefined) {
  if (receipt?.outcome !== "promoted" || !receipt.evidenceUrl) return;
  return publicRecords.find(record => {
    const sha = sourceCommit(record);
    return sha && receipt.evidenceUrl === prefix + "tree/" + sha + "/submissions/" + record.id;
  });
}

export function applyCredits(credits: Credits) {
  return publicRecords.map(record => {
    const entry = Object.hasOwn(credits, record.id) ? credits[record.id] : undefined;
    return entry && entry.source === sourceCommit(record) ? { ...record, author: entry.name } : record;
  });
}

// Keep mutable display metadata separate from the signed evidence and ledger.
// Encrypt past versions too, since the archive branch has public Git history.
function key() {
  return createHash("sha256").update(creditTag).update(Buffer.from(requireSubmissionArchiveKey(), "base64")).digest();
}
function encode(credits: Credits) {
  const nonce = randomBytes(12);
  const cipher = createCipheriv("aes-256-gcm", key(), nonce);
  const data = Buffer.concat([cipher.update(JSON.stringify(credits), "utf8"), cipher.final()]);
  return Buffer.from(JSON.stringify({ version: 1, data: Buffer.concat([nonce, cipher.getAuthTag(), data]).toString("base64") })).toString("base64");
}
function decode(content: string) {
  const envelope = JSON.parse(Buffer.from(content, "base64").toString("utf8"));
  if (envelope.version !== 1) throw new Error("Unrecognized credit file");
  const data = Buffer.from(envelope.data, "base64");
  const cipher = createDecipheriv("aes-256-gcm", key(), data.subarray(0,12));
  cipher.setAuthTag(data.subarray(12,28));
  return stored.parse(JSON.parse(Buffer.concat([cipher.update(data.subarray(28)), cipher.final()]).toString("utf8")));
}
function request(method: "GET" | "PUT", body?: string) {
  const token = process.env.GITHUB_RECORDS_TOKEN;
  if (!token) throw new Error("Missing record store");
  return fetch(endpoint + (method === "GET" ? "?ref=" + branch : ""), {
    method, body, cache: "no-store", redirect: "error", signal: AbortSignal.timeout(8000),
    headers: { Authorization: "Bearer " + token, "Content-Type": "application/json",
      Accept: "application/vnd.github+json", "User-Agent": "riemann-record-credits" },
  });
}
export async function readCredits(): Promise<{ credits: Credits; sha?: string }> {
  const response = await request("GET");
  if (response.status === 404) return { credits: {} };
  if (!response.ok) throw new Error("Cannot read record credits");
  const file = z.object({ sha: z.string().regex(/^[a-f0-9]{40}$/), encoding: z.literal("base64"), content: z.string().min(1) })
    .parse(await response.json());
  return { credits: decode(file.content), sha: file.sha };
}

export async function writeCredit(record: RecordEntry, name: string, previous: string) {
  const source = sourceCommit(record);
  const normalized = nameSchema.parse(name);
  if (!source) throw new Error("Missing publication evidence");
  for (let attempt = 0; attempt < 3; attempt++) {
    const { credits, sha } = await readCredits();
    const current = applyCredits(credits).find(r => r.id === record.id)?.author;
    if (current === normalized) return "saved";
    if (current !== previous) return "changed";
    const content = encode({ ...credits, [record.id]: { name: normalized, source } });
    const result = await request("PUT", JSON.stringify({
      message: "credits: update public attribution", branch, sha, content,
    }));
    if (result.ok) return "saved";
    if (result.status !== 409 && !(result.status === 422 && !sha)) throw new Error("Cannot save record credit");
  }
  return "changed";
}
