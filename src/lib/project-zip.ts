import { crc32 } from "node:zlib";
import { fromBufferPromise } from "yauzl";
import { zipSync } from "fflate";

export const maxZipBytes = 21_000_000;
export const maxSourceBytes = 20_000_000;
export const maxFiles = 1000;
export const maxFileBytes = 2_000_000;
export class ProjectError extends Error {}

// A ZIP is transport only. Rebuild it from validated UTF-8 bytes so the archive,
// public evidence and worker never inherit user-controlled ZIP metadata.
export async function normalizeProject(input: Buffer) {
  if (!input.length || input.length > maxZipBytes) throw new ProjectError("Choose a ZIP of at most 21 MB.");
  const zip = await fromBufferPromise(input, { lazyEntries: true, strictFileNames: true, validateEntrySizes: true })
    .catch(() => { throw new ProjectError("Cannot read the ZIP directory."); });
  const sources = new Map<string, Uint8Array>();
  const names = new Set<string>();
  let total = 0;
  let starterPlaceholder = false;
  try {
    if (zip.entryCount > 3000) throw new ProjectError("Too many ZIP entries.");
    for await (const entry of zip.eachEntry()) {
      const path = entry.fileName;
      const directory = path.endsWith("/");
      const mode = (entry.externalFileAttributes >>> 16) & 0xf000;
      if ((mode && mode !== (directory ? 0x4000 : 0x8000)) || entry.isEncrypted() ||
          ![0, 8].includes(entry.compressionMethod)) throw new ProjectError("Use regular files and folders without links or encryption.");
      if (path.length > 240 || !/^(?:[A-Za-z][A-Za-z0-9_']*\/)*(?:[A-Za-z][A-Za-z0-9_']*\.lean)?$/.test(path) ||
          !path || /(^|\/)lakefile\.lean$/i.test(path)) {
        throw new ProjectError("Include only Lean modules. Use ASCII module names, no build files, hidden files or parent paths.");
      }
      if (directory) {
        if (entry.uncompressedSize !== 0) throw new ProjectError("Invalid ZIP directory.");
        continue;
      }
      const root = path.split("/")[0].replace(/\.lean$/, "").toLowerCase();
      if (path !== "Solution.lean" && /^(solution|main|challenge|challengedeps|multiplicity|zeta23|mathlib|lean|lake|init|std|bundle|reference|legacyfinsetsyntax)$/.test(root)) {
        throw new ProjectError("Put helpers under your own namespace, for example MyProof/Bounds.lean.");
      }
      if (names.has(path.toLowerCase())) throw new ProjectError("Each Lean file needs a unique path, ignoring case.");
      names.add(path.toLowerCase());
      total += entry.uncompressedSize;
      if (sources.size >= maxFiles || entry.uncompressedSize > maxFileBytes || total > maxSourceBytes) {
        throw new ProjectError("Maximum 1,000 files, 2 MB per file and 20 MB of extracted Lean source.");
      }
      const stream = await zip.openReadStreamPromise(entry);
      const chunks: Buffer[] = [];
      let n = 0;
      for await (const chunk of stream) {
        n += chunk.length;
        if (n > entry.uncompressedSize) throw new ProjectError("Source exceeds its declared size.");
        chunks.push(chunk);
      }
      const bytes = Buffer.concat(chunks);
      if (n !== entry.uncompressedSize || crc32(bytes) !== entry.crc32) throw new ProjectError("Invalid ZIP checksum or length.");
      const text = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
      if (text.includes("\0") || (path === "Solution.lean" && !text.trim())) throw new ProjectError("Use UTF-8 Lean text and a nonempty Solution.lean.");
      if (path === "Solution.lean" && /^  sorry\s*$/m.test(text)) starterPlaceholder = true;
      sources.set(path, bytes);
    }
  } catch (error) {
    if (error instanceof ProjectError) throw error;
    throw new ProjectError("Invalid ZIP. Use a standard ZIP of UTF-8 Lean files.");
  } finally { zip.close(); }
  if (!sources.has("Solution.lean")) throw new ProjectError("Place Solution.lean at the ZIP root, alongside your helper modules.");
  const sorted = Object.fromEntries([...sources.entries()].sort(([a],[b]) => a < b ? -1 : 1));
  const canonical = Buffer.from(zipSync(sorted, { level: 0, mtime: new Date(2000, 0, 1) }));
  if (canonical.length > maxZipBytes) throw new ProjectError("The normalized ZIP exceeds 21 MB.");
  return { solution: canonical.toString("base64"), sourceBytes: total, fileCount: sources.size, starterPlaceholder };
}
