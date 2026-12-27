import { createCipheriv, createDecipheriv, createHash, createHmac, randomBytes, timingSafeEqual } from "node:crypto";
import { z } from "zod";
import { maxZipBytes, ProjectError } from "./project-zip";
import { readBoundedText } from "./request-json";

// The temporary store holds only encrypted, unreferenced blobs. Each random
// part key travels back to the owner in a signed receipt. Never log receipts.
export const partBytes = 2_700_000;
const maxParts = Math.ceil(maxZipBytes / partBytes);
const shape = z.object({
  digest: z.string().regex(/^[0-9a-f]{64}$/),
  size: z.number().int().positive().max(maxZipBytes),
  index: z.number().int().min(0).max(maxParts - 1),
}).strict();
const partInput = shape.extend({ data: z.string().min(4).max(4 * partBytes / 3) });
const receipt = shape.extend({
  sha: z.string().regex(/^[0-9a-f]{40}$/), key: z.string().length(43),
  expires: z.number().int(), mac: z.string().length(43),
});
export const projectReceipts = z.array(receipt).min(1).max(maxParts);
const endpoint = "https://api.github.com/repos/josusanmartin/riemann/git/blobs";
function sign(owner: string, part: Omit<z.infer<typeof receipt>, "mac">) {
  if (!process.env.AUTH_SECRET) throw new Error("Missing upload signing configuration");
  const { digest, size, index, sha, key, expires } = part;
  return createHmac("sha256", process.env.AUTH_SECRET)
    .update(JSON.stringify(["project-part-v1", owner, digest, size, index, sha, key, expires])).digest("base64url");
}
function headers() {
  const token = process.env.GITHUB_RECORDS_TOKEN;
  if (!token) throw new Error("Missing upload storage configuration");
  return { Authorization: "Bearer " + token, "Content-Type": "application/json", "User-Agent": "riemann-projects" };
}
const lengthAt = (size: number, index: number) => Math.min(partBytes, size - index * partBytes);
export async function savePart(owner: string, input: unknown) {
  const parsed = partInput.safeParse(input);
  if (!parsed.success) throw new ProjectError("Invalid project part.");
  const { data, ...part } = parsed.data;
  const bytes = Buffer.from(data, "base64");
  if (bytes.length !== lengthAt(part.size, part.index) || bytes.toString("base64") !== data) {
    throw new ProjectError("Incorrect project part length or encoding.");
  }
  const key = randomBytes(32);
  const nonce = randomBytes(12);
  const cipher = createCipheriv("aes-256-gcm", key, nonce);
  const encrypted = Buffer.concat([nonce, cipher.update(bytes), cipher.final(), cipher.getAuthTag()]);
  const response = await fetch(endpoint, { method: "POST", cache: "no-store", redirect: "error", headers: headers(),
    signal: AbortSignal.timeout(30000), body: JSON.stringify({ content: encrypted.toString("base64"), encoding: "base64" }) });
  if (!response.ok) throw new Error("Could not stage project part");
  const { sha } = z.object({ sha: z.string().regex(/^[0-9a-f]{40}$/) }).parse(await response.json());
  const ticket = { ...part, sha, key: key.toString("base64url"), expires: Date.now() + 30 * 60_000 };
  return { ...ticket, mac: sign(owner, ticket) };
}

export async function loadProject(owner: string, raw: unknown) {
  const parsed = projectReceipts.safeParse(raw);
  if (!parsed.success) throw new ProjectError("Invalid upload receipts.");
  const parts = parsed.data;
  const { digest, size } = parts[0];
  if (parts.length !== Math.ceil(size / partBytes) ||
      parts.some((p, index) => p.digest !== digest || p.size !== size || p.index !== index ||
        p.expires <= Date.now() || !/^[\w-]{43}$/.test(p.mac) ||
        !timingSafeEqual(Buffer.from(p.mac), Buffer.from(sign(owner, p))))) {
    throw new ProjectError("Incomplete, expired or mismatched upload. Select the ZIP again.");
  }
  const hash = createHash("sha256");
  const chunks: Buffer[] = [];
  for (const p of parts) {
    const response = await fetch(endpoint + "/" + p.sha, { headers: headers(), cache: "no-store",
      redirect: "error", signal: AbortSignal.timeout(30000) });
    if (!response.ok) throw new ProjectError("Upload part unavailable. Please upload the project again.");
    const blob = JSON.parse(await readBoundedText(response, 4_000_000));
    const data = Buffer.from(blob.content, "base64");
    if (blob.encoding !== "base64" || data.length !== lengthAt(size, p.index) + 28) throw new ProjectError("Invalid upload part.");
    const decipher = createDecipheriv("aes-256-gcm", Buffer.from(p.key, "base64url"), data.subarray(0,12));
    decipher.setAuthTag(data.subarray(-16));
    try {
      const chunk = Buffer.concat([decipher.update(data.subarray(12,-16)), decipher.final()]);
      hash.update(chunk);
      chunks.push(chunk);
    } catch { throw new ProjectError("Project part validation failed."); }
  }
  if (hash.digest("hex") !== digest) throw new ProjectError("ZIP checksum mismatch. Please upload again.");
  return Buffer.concat(chunks);
}
