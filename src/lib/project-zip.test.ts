import { afterEach, expect, it, vi } from "vitest";
import { strToU8, zipSync, unzipSync } from "fflate";
import { createHash, randomBytes } from "node:crypto";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { GET } from "../app/templates/project/route";
import { boardIds, boardRules } from "./challenge";
import { prepareDirectSubmission } from "./direct-submission";
import { loadProject, partBytes, savePart } from "./project-parts";
import { normalizeProject } from "./project-zip";
import { sealSubmissionArchive, openSubmissionArchive } from "./submission-archive";

afterEach(() => { vi.unstubAllEnvs(); vi.unstubAllGlobals(); vi.useRealTimers(); });
const starter = { "Solution.lean": strToU8("import Sample.Lemma\n"), "Sample/Lemma.lean": strToU8("theorem ok : True := trivial\n") };
const pack = (files: Record<string, Uint8Array>) => Buffer.from(zipSync(files));
const hash = (bytes: Buffer) => createHash("sha256").update(bytes).digest("hex");

it.each(boardIds)("preserves the published %s starter and helper files", async track => {
  const response = GET(new Request("https://example.test/templates/project?track=" + track));
  const zipped = Buffer.from(await response.arrayBuffer());
  const project = await normalizeProject(zipped);
  expect(project.fileCount).toBe(3);
  expect(project.starterPlaceholder).toBe(true);
  const files = unzipSync(Buffer.from(project.solution, "base64"));
  const text = Buffer.from(files["Solution.lean"]).toString();
  expect(text.endsWith(readFileSync("challenge/templates/" + boardRules[track].template, "utf8"))).toBe(true);
});

it("checks actual UTF-8 bytes and normalizes ZIP ordering and metadata", async () => {
  const a = await normalizeProject(pack(starter));
  const b = await normalizeProject(pack(Object.fromEntries(Object.entries(starter).reverse())));
  expect(a).toEqual(b);
  await expect(normalizeProject(pack({ "Solution.lean": new Uint8Array([0xff]) }))).rejects.toThrow("UTF-8");
  await expect(normalizeProject(pack({ "Solution.lean": strToU8("∀".repeat(666667)) }))).rejects.toThrow("2 MB");
  await expect(normalizeProject(pack({ "Sample/Foo.lean": strToU8("import Init") }))).rejects.toThrow("root");
  await expect(normalizeProject(pack({ ...starter, "solution.lean": strToU8("import Init") }))).rejects.toThrow();
});

it.each(["../Test.lean", "/etc/Test.lean", "Main.lean", "lakefile.lean", "Mathlib/Test.lean",
  "Solution/Candidate.lean", ".env", "Test.olean", "Script.sh", "A\\B.lean"])("rejects %s", async path => {
  await expect(normalizeProject(pack({ ...starter, [path]: strToU8("import Init") }))).rejects.toThrow();
});

it("accepts exactly 1,000 sources totaling 20 MB and rejects either excess", async () => {
  const files: Record<string, Uint8Array> = { "Solution.lean": strToU8("--" + "x".repeat(19998)) };
  const helper = strToU8("--" + "y".repeat(19998));
  for (let i = 1; i < 1000; i++) files[`Proof/File${i}.lean`] = helper;
  const accepted = await normalizeProject(pack(files));
  expect(accepted.sourceBytes).toBe(20_000_000);
  expect(accepted.fileCount).toBe(1000);
  await expect(normalizeProject(pack({ ...files, "Other.lean": new Uint8Array() }))).rejects.toThrow("1,000");
  await expect(normalizeProject(pack({ ...files, "Solution.lean": strToU8("x".repeat(20001)) }))).rejects.toThrow("20 MB");
}, 30000);

it("binds parts to their owner, order, digest, encryption and expiry", async () => {
  vi.useFakeTimers();
  vi.stubEnv("AUTH_SECRET", "test-only"); vi.stubEnv("GITHUB_RECORDS_TOKEN", "test-only");
  const blobs = new Map<string, string>();
  const fetcher = vi.fn(async (url: string, init: RequestInit) => {
    if (init.method === "POST") {
      const sha = String(blobs.size).padStart(40, "a");
      blobs.set(sha, JSON.parse(String(init.body)).content);
      return Response.json({ sha });
    }
    return Response.json({ content: blobs.get(url.slice(-40)), encoding: "base64" });
  });
  vi.stubGlobal("fetch", fetcher);
  const bytes = randomBytes(partBytes + 1);
  const store = (i: number, digest = hash(bytes)) => savePart("123", { digest, size: bytes.length, index: i,
    data: bytes.subarray(i * partBytes, (i + 1) * partBytes).toString("base64") });
  const a = await store(0), b = await store(1);
  expect(blobs.get(b.sha)).not.toBe(bytes.subarray(partBytes).toString("base64"));
  await expect(loadProject("456", [a,b])).rejects.toThrow();
  await expect(loadProject("123", [b,a])).rejects.toThrow();
  await expect(loadProject("123", [a])).rejects.toThrow();
  await expect(loadProject("123", [{ ...a, sha: b.sha },b])).rejects.toThrow();
  expect(fetcher).toHaveBeenCalledTimes(2);
  expect(hash(await loadProject("123", [a,b]))).toEqual(hash(bytes));
  const bad = "a".repeat(64);
  await expect(loadProject("123", [await store(0,bad),await store(1,bad)])).rejects.toThrow("checksum");
  blobs.set(b.sha, Buffer.alloc(29).toString("base64"));
  await expect(loadProject("123", [a,b])).rejects.toThrow("validation");
  vi.advanceTimersByTime(1800001);
  await expect(loadProject("123", [a,b])).rejects.toThrow("expired");
});

it("round-trips an encrypted project and prepares the exact worker source", async () => {
  const project = await normalizeProject(pack(starter));
  const prepared = prepareDirectSubmission({ id: "sample", solution: "Project.zip", displayName: "Example", method: "test",
    summary: "Project round-trip test only.", score: { numerator: "1", denominator: "1" }, acceptLicense: true },
    "solver", { exactRational: null, exactExpression: "test" }, "critical-line", project);
  const expected = createHash("sha256").update("submission.json\0").update(prepared.manifest)
    .update("proof/Project.zip\0").update(Buffer.from(project.solution, "base64")).digest("hex");
  expect(prepared.proofDigest).toBe(expected);
  const key = randomBytes(32).toString("base64");
  const encrypted = sealSubmissionArchive({ schemaVersion: 1, jobId: "12345678-1234-4123-8123-123456789abc",
    submittedAt: new Date().toISOString(), proofDigest: expected, manifest: prepared.manifest, solution: project.solution }, key);
  const plain = openSubmissionArchive(encrypted, key);
  const base = mkdtempSync(join(tmpdir(), "project-archive-"));
  try {
    mkdirSync(join(base, "proof")); mkdirSync(join(base,"out/comparator"), {recursive: true});
    writeFileSync(join(base, "proof/Project.zip"), Buffer.from(plain.solution,"base64"));
    writeFileSync(join(base,"submission.json"), plain.manifest);
    execFileSync(resolve("node_modules/.bin/tsx"), ["scripts/prepare-candidate.ts", base, join(base,"out")]);
    for (const [file, bytes] of Object.entries(starter)) {
      expect(readFileSync(join(base, "out/comparator/Project", file)).equals(bytes)).toBe(true);
    }
    expect(readFileSync(join(base, "out/comparator/Solution/Candidate.lean")).equals(starter["Solution.lean"])).toBe(true);
  } finally { rmSync(base, {recursive:true,force:true}); }
}, 15000);
