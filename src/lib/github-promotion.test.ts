import { assertValidAttestation } from "./attestation";
import { improvingFixtureScore } from "../../scripts/fixture-score";
import nanodaRelease from "../../boat/compact/nanoda-release.json";
import { strToU8, zipSync } from "fflate";
import { createHash } from "node:crypto";
import { describe, expect, it } from "vitest";
import {
  contract,
  getCurrentRecord,
  records,
} from "@/lib/records";
import { prepareDirectSubmission } from "@/lib/direct-submission";
import { boardIds, boardRules, competitionIncumbent, rationalToDecimal, type CompetitionTrack, type VerificationAttestation } from "@/lib/challenge";
import type { E2BVerificationResult } from "@/lib/e2b-verifier";
import {
  promoteVerifiedSubmission,
  PromotionRaceError,
  UnpublishableResultError,
} from "@/lib/github-promotion";
import {
  computeTrustedMaterialDigest,
  computeVerifierTemplateDigest,
} from "../../scripts/trusted-material";

type RequestLog = { url: URL; method: string; body?: unknown };

function sha(value: string): string {
  return createHash("sha1").update(value).digest("hex");
}

const canonicalRecordsSnapshot = `${JSON.stringify(records, null, 2)}\n`;

type Comparison = {
  status: "ahead" | "behind" | "identical" | "diverged";
  files?: Array<{ filename: string; previous_filename?: string }>;
};

function fakeGitHub(
  initialHead: string,
  baseRecordsSnapshot = canonicalRecordsSnapshot,
  options: {
    comparison?: Comparison;
    headRecordsSnapshot?: string;
    // Simulate an unrelated push landing between our read and our ref update.
    concurrentPushTo?: string;
  } = {},
) {
  let head = initialHead;
  let concurrentPush = options.concurrentPushTo;
  const requests: RequestLog[] = [];
  const blobs = new Map<string, string>();
  let sequence = 0;

  const fetchImplementation: typeof fetch = async (input, init = {}) => {
    const url = new URL(typeof input === "string" ? input : input.toString());
    const method = init.method ?? "GET";
    const body = typeof init.body === "string" ? JSON.parse(init.body) : undefined;
    requests.push({ url, method, body });

    const response = (value: unknown, status = 200) =>
      new Response(typeof value === "string" ? value : JSON.stringify(value), {
        status,
        headers: { "Content-Type": "application/json" },
      });
    if (url.pathname.endsWith("/git/ref/heads/main") && method === "GET") {
      return response({ object: { sha: head } });
    }
    if (url.pathname.includes("/git/commits/") && method === "GET") {
      return response({
        sha: url.pathname.split("/").at(-1),
        tree: { sha: sha("base-tree") },
      });
    }
    if (url.pathname.includes("/compare/") && method === "GET") {
      return response(options.comparison ?? { status: "ahead", files: [{ filename: "README.md" }] });
    }
    if (url.pathname.endsWith("/contents/data/records.json")) {
      return response(url.searchParams.get("ref") === initialHead && options.headRecordsSnapshot ? options.headRecordsSnapshot : baseRecordsSnapshot);
    }
    if (url.pathname.endsWith("/git/blobs") && method === "POST") {
      const content = String((body as { content: string }).content);
      const blobSha = sha(`blob ${content.length}\0${content}`);
      blobs.set(blobSha, content);
      return response({ sha: blobSha }, 201);
    }
    if (url.pathname.endsWith("/git/trees") && method === "POST") {
      sequence += 1;
      return response({ sha: sha(`tree-${sequence}-${JSON.stringify(body)}`) }, 201);
    }
    if (url.pathname.endsWith("/git/commits") && method === "POST") {
      sequence += 1;
      return response({ sha: sha(`commit-${sequence}-${JSON.stringify(body)}`) }, 201);
    }
    if (url.pathname.endsWith("/git/refs/heads/main") && method === "PATCH") {
      if (concurrentPush) {
        head = concurrentPush;
        concurrentPush = undefined;
        return response({ message: "Update is not a fast forward" }, 422);
      }
      head = String((body as { sha: string }).sha);
      return response({ object: { sha: head } });
    }
    return response({ message: `Unhandled ${method} ${url.pathname}` }, 500);
  };
  return { fetchImplementation, requests, blobs, getHead: () => head };
}

async function fixture(recordsSnapshot = canonicalRecordsSnapshot, track: CompetitionTrack = "critical-line", project = false) {
  const current = competitionIncumbent(records, track);
  const candidateScore = improvingFixtureScore(current.exactRational);
  const prepared = prepareDirectSubmission(
    {
      id: "direct-record-test",
      displayName: "Direct Solver",
      score: candidateScore,
      summary: "A complete direct candidate used to test atomic publication.",
      method: "A formally checked refinement",
      model: "Test Model",
      harness: "Test Harness",
      solution: "import ChallengeDeps\n-- complete declarations\n",
      acceptLicense: true,
    },
    "direct-solver",
    current, track, project ? { solution: Buffer.from(zipSync({ "Solution.lean": strToU8("import Sample.A"), "Sample/A.lean": strToU8("import Init") })).toString("base64") } : undefined,
  );
  const verifiedAt = new Date().toISOString();
  const attestation: VerificationAttestation = {
    schemaVersion: 1,
    submissionId: prepared.submission.id,
    author: prepared.submission.author,
    model: prepared.submission.model,
    harness: prepared.submission.harness,
    score: prepared.submission.score,
    scoreDecimal: rationalToDecimal(candidateScore.numerator, candidateScore.denominator, 30),
    previousRecordId: current.id,
    track,
    upstreamCommit: contract.trustedUpstream.commit,
    theoremNames: [
      contract.theorems.strictImprovement,
      contract.theorems.dyadicBound,
      contract.theorems.cumulativeBound,
    ],
    result: "kernel-verified",
    verifiedAt,
    challengeDigest: await computeTrustedMaterialDigest(
      process.cwd(),
      contract.trustedPaths,
      { "data/records.json": recordsSnapshot },
    ),
    verifierTemplateDigest: await computeVerifierTemplateDigest(
      process.cwd(),
      contract.trustedPaths,
    ),
    kernels: ["lean", "nanoda"],
    permittedAxioms: contract.permittedAxioms,
    ...(boardRules[track].rh ? { rhFoundationCommit: contract.trustedUpstream.rh.commit } : {}),
        compactReplay: { policyVersion: 3, nanoda: {version: nanodaRelease.version, sha256: nanodaRelease.linuxX64Sha256}, referenceSha256: "b".repeat(64), solutionSha256: "c".repeat(64) },
  };
  const result: Extract<E2BVerificationResult, { status: "verified" }> = {
    schemaVersion: 1,
    status: "verified",
    submissionId: prepared.submission.id,
    proofDigest: prepared.proofDigest,
    completedAt: verifiedAt,
    log: "Comparator and both kernels accepted.\n",
    attestation,
  };
  return { prepared, result, verifiedAt };
}

describe("automatic GitHub record promotion", () => {
  it("rejects a receipt linked to RH on the independent board", async () => {
    const { prepared, result } = await fixture(canonicalRecordsSnapshot, "simple-on-line");
    const a = { ...result.attestation, rhFoundationCommit: contract.trustedUpstream.rh.commit };
    expect(() => assertValidAttestation(prepared.submission, a, contract, a.challengeDigest, a.verifierTemplateDigest))
      .toThrow("different RH foundation");
  });

  it.each(boardIds)("publishes %s evidence and its ledger through one non-forced ref update", async track => {
    const baseCommitSha = "a".repeat(40);
    const github = fakeGitHub(baseCommitSha);
    const { prepared, result } = await fixture(canonicalRecordsSnapshot, track);
    const promotion = await promoteVerifiedSubmission(
      {
        baseCommitSha,
        previousRecordId: competitionIncumbent(records, track).id,
        proofDigest: prepared.proofDigest,
        issuedAt: Date.now() - 1_000,
        manifest: prepared.manifest,
        solution: prepared.solution,
        result,
      },
      { token: "test-token", fetchImplementation: github.fetchImplementation },
    );

    expect(promotion.status).toBe("promoted");
    const commits = github.requests.filter(
      (request) => request.method === "POST" && request.url.pathname.endsWith("/git/commits"),
    );
    expect(commits).toHaveLength(2);
    expect((commits[0].body as { parents: string[] }).parents).toEqual([
      baseCommitSha,
    ]);
    expect((commits[1].body as { parents: string[] }).parents).toEqual([
      promotion.evidenceCommitSha,
    ]);
    const refUpdate = github.requests.find(
      (request) => request.method === "PATCH" && request.url.pathname.endsWith("/git/refs/heads/main"),
    );
    expect(refUpdate?.body).toMatchObject({
      sha: promotion.promotionCommitSha,
      force: false,
    });
    expect(github.getHead()).toBe(promotion.promotionCommitSha);

    const recordsBlob = [...github.blobs.values()].find((content) => {
      try {
        const parsed = JSON.parse(content) as unknown;
        return Array.isArray(parsed) && parsed.at(-1)?.id === prepared.submission.id;
      } catch {
        return false;
      }
    });
    const promoted = JSON.parse(recordsBlob ?? "[]").at(-1);
    expect(promoted.track).toBe(track);
    expect(promoted.rhFoundationCommit).toBe(boardRules[track].rh ? contract.trustedUpstream.rh.commit : undefined);
    expect(promoted.sourceUrl).toContain(promotion.evidenceCommitSha);
    expect(promoted.pullRequestUrl).toBeNull();
    expect(promoted.model).toBe("Test Model");
    expect(promoted.harness).toBe("Test Harness");
  });

  async function promoteAgainst(
    github: ReturnType<typeof fakeGitHub>,
    baseCommitSha = "a".repeat(40),
  ) {
    const { prepared, result } = await fixture();
    return promoteVerifiedSubmission(
      {
        baseCommitSha,
        previousRecordId: getCurrentRecord().id,
        proofDigest: prepared.proofDigest,
        issuedAt: Date.now() - 1_000,
        manifest: prepared.manifest,
        solution: prepared.solution,
        result,
      },
      { token: "test-token", fetchImplementation: github.fetchImplementation },
    );
  }

  it("publishes on top of an unrelated commit that landed during verification", async () => {
    const movedHead = "b".repeat(40);
    const github = fakeGitHub(movedHead);
    const promotion = await promoteAgainst(github);

    expect(promotion.status).toBe("promoted");
    const commits = github.requests.filter(
      (request) => request.method === "POST" && request.url.pathname.endsWith("/git/commits"),
    );
    expect((commits[0].body as { parents: string[] }).parents).toEqual([movedHead]);
    expect(github.getHead()).toBe(promotion.promotionCommitSha);
  });

  it("preserves an intervening record on the other board when publishing", async () => {
    const other = { ...getCurrentRecord(), id: "simple-other-board", track: "simple-zeros" };
    const github = fakeGitHub("b".repeat(40), canonicalRecordsSnapshot, {
      comparison: { status: "ahead", files: [{ filename: "data/records.json" }] },
      headRecordsSnapshot: JSON.stringify([...records, other]),
    });
    const promotion = await promoteAgainst(github);
    expect(promotion.status).toBe("promoted");
    const ledger = [...github.blobs.values()].find(content => content.startsWith("["));
    const published = JSON.parse(ledger!);
    expect(published.slice(-2).map((entry: {id: string}) => entry.id)).toEqual([other.id, "direct-record-test"]);
  });

  it("rebuilds on main when an unrelated push wins the ref update", async () => {
    const github = fakeGitHub("a".repeat(40), canonicalRecordsSnapshot, {
      concurrentPushTo: "f".repeat(40),
    });
    const promotion = await promoteAgainst(github);

    expect(promotion.status).toBe("promoted");
    const commits = github.requests.filter(
      (request) => request.method === "POST" && request.url.pathname.endsWith("/git/commits"),
    );
    expect(commits).toHaveLength(4);
    expect((commits[2].body as { parents: string[] }).parents).toEqual(["f".repeat(40)]);
    expect(github.getHead()).toBe(promotion.promotionCommitSha);
  });

  it.each([
    ["a new record", { status: "ahead", files: [{ filename: "data/records.json" }] }, "The public record changed"],
    ["a trusted verifier file", { status: "ahead", files: [{ filename: "src/lib/challenge.ts" }] }, "challenge files changed"],
    ["a file renamed out of a trusted directory", {
      status: "ahead",
      files: [{ filename: "notes/smoke.lean", previous_filename: "challenge/smoke/Smoke.lean" }],
    }, "challenge files changed"],
    ["this submission's evidence directory", {
      status: "ahead",
      files: [{ filename: "submissions/direct-record-test/notes.md" }],
    }, "challenge files changed"],
    ["a rewritten main", { status: "diverged", files: [] }, "no longer descends"],
    ["an unbounded diff", {
      status: "ahead",
      files: Array.from({ length: 300 }, (_, index) => ({ filename: `docs/${index}.md` })),
    }, "Too many files"],
  ] as const)("treats %s on main as a race and writes nothing", async (_label, comparison, message) => {
    const github = fakeGitHub("b".repeat(40), canonicalRecordsSnapshot, {
      comparison: comparison as Comparison,
    });
    const promotion = promoteAgainst(github);

    await expect(promotion).rejects.toBeInstanceOf(PromotionRaceError);
    await expect(promotion).rejects.toThrow(message);
    expect(github.requests.some((request) => request.method === "POST")).toBe(false);
  });

  it("checks the attestation against the exact ledger bytes at the base commit", async () => {
    const baseCommitSha = "c".repeat(40);
    const baseRecordsSnapshot = JSON.stringify(records);
    const github = fakeGitHub(baseCommitSha, baseRecordsSnapshot);
    const { prepared, result } = await fixture();

    await expect(
      promoteVerifiedSubmission(
        {
          baseCommitSha,
          previousRecordId: getCurrentRecord().id,
          proofDigest: prepared.proofDigest,
          issuedAt: Date.now() - 1_000,
          manifest: prepared.manifest,
          solution: prepared.solution,
          result,
        },
        { token: "test-token", fetchImplementation: github.fetchImplementation },
      ),
    ).resolves.toMatchObject({ status: "promoted" });
  });

  it("rejects an attestation produced by a stale verifier template", async () => {
    const baseCommitSha = "d".repeat(40);
    const github = fakeGitHub(baseCommitSha);
    const { prepared, result } = await fixture();
    const staleResult = {
      ...result,
      attestation: {
        ...result.attestation,
        verifierTemplateDigest: "0".repeat(64),
      },
    };

    await expect(
      promoteVerifiedSubmission(
        {
          baseCommitSha,
          previousRecordId: getCurrentRecord().id,
          proofDigest: prepared.proofDigest,
          issuedAt: Date.now() - 1_000,
          manifest: prepared.manifest,
          solution: prepared.solution,
          result: staleResult,
        },
        { token: "test-token", fetchImplementation: github.fetchImplementation },
      ),
    ).rejects.toSatisfy(
      (error) =>
        error instanceof UnpublishableResultError &&
        error.message.includes("verifier fingerprints differ"),
    );
    expect(github.requests.some((request) => request.method === "POST")).toBe(false);
  });

  it("archives an old worker as superseded if its own board advanced before the verifier upgrade", async () => {
    const { prepared, result, verifiedAt } = await fixture();
    const newer = { ...getCurrentRecord(), id: "advanced-incumbent" };
    const github = fakeGitHub("b".repeat(40), canonicalRecordsSnapshot, {
      headRecordsSnapshot: JSON.stringify([...records, newer]),
    });
    const stale = { ...result, attestation: { ...result.attestation, verifierTemplateDigest: "0".repeat(64) } };
    await expect(promoteVerifiedSubmission({
      baseCommitSha: "a".repeat(40), previousRecordId: getCurrentRecord().id,
      issuedAt: Date.parse(verifiedAt) - 1000, proofDigest: prepared.proofDigest,
      manifest: prepared.manifest, solution: prepared.solution, result: stale,
    }, {token: "test-token", fetchImplementation: github.fetchImplementation})).rejects.toBeInstanceOf(PromotionRaceError);
    expect(github.requests.some(request => request.method === "POST")).toBe(false);
  });
  it("rejects model or harness attribution changed after verification", async () => {
    const baseCommitSha = "e".repeat(40);
    const github = fakeGitHub(baseCommitSha);
    const { prepared, result } = await fixture();
    const changedResult = {
      ...result,
      attestation: { ...result.attestation, model: "Different Model" },
    };

    await expect(
      promoteVerifiedSubmission(
        {
          baseCommitSha,
          previousRecordId: getCurrentRecord().id,
          proofDigest: prepared.proofDigest,
          issuedAt: Date.now() - 1_000,
          manifest: prepared.manifest,
          solution: prepared.solution,
          result: changedResult,
        },
        { token: "test-token", fetchImplementation: github.fetchImplementation },
      ),
    ).rejects.toThrow("Attested model or harness differs");
    expect(github.requests.some((request) => request.method === "POST")).toBe(false);
  });
});

it("publishes the binary project ZIP under an immutable evidence path", async () => {
  const baseCommitSha = "a".repeat(40);
  const github = fakeGitHub(baseCommitSha);
  const { prepared, result } = await fixture(canonicalRecordsSnapshot, "simple-zeros", true);
  const promotion = await promoteVerifiedSubmission({
    baseCommitSha, previousRecordId: result.attestation.previousRecordId,
    proofDigest: prepared.proofDigest, issuedAt: Date.now() - 1000, result,
    manifest: prepared.manifest, solution: prepared.solution,
  }, { token: "test-token", fetchImplementation: github.fetchImplementation });
  expect(github.requests).toContainEqual(expect.objectContaining({
    body: { content: prepared.solution, encoding: "base64" },
  }));
  const proof = promotion.evidenceCommitSha + "/submissions/direct-record-test/proof/Project.zip";
  expect([...github.blobs.values()].some(value => value.includes(proof))).toBe(true);
});
