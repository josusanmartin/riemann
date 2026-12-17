import { lstat, readFile } from "node:fs/promises";
import { resolve } from "node:path";
import {
  compareDecimalStrings,
  compareRationals,
  contractSchema,
  decimalToPercent,
  rationalToDecimal,
  recordsSchema,
} from "../src/lib/challenge";

async function readJson(path: string): Promise<unknown> {
  return JSON.parse(await readFile(resolve(path), "utf8"));
}

const contract = contractSchema.parse(await readJson("challenge/contract.json"));
const records = recordsSchema.parse(await readJson("data/records.json"));
const recordsSource = await readFile(resolve("data/records.json"), "utf8");
if (recordsSource !== `${JSON.stringify(records, null, 2)}\n`) {
  throw new Error("data/records.json must use the canonical two-space JSON encoding");
}
const ids = new Set<string>();

for (const record of records) {
  if (ids.has(record.id)) {
    throw new Error(`Duplicate record id: ${record.id}`);
  }
  ids.add(record.id);
}

const baseline = records.find((record) => record.id === contract.baseline.recordId);
if (!baseline) {
  throw new Error(`Missing baseline record: ${contract.baseline.recordId}`);
}
if (baseline.scoreDecimal !== contract.baseline.decimal) {
  throw new Error("Baseline decimal differs between contract and record data");
}
if (baseline.scorePercent !== contract.baseline.percent) {
  throw new Error("Baseline percentage differs between contract and record data");
}
if (baseline.exactExpression !== contract.baseline.leanExpression) {
  throw new Error("Baseline Lean expression differs between contract and record data");
}
if (!baseline.formalVerification || baseline.status !== "kernel-verified") {
  throw new Error("Baseline must remain kernel verified");
}

const installer = await readFile(resolve("boat/compact/install-toolchain.sh"), "utf8");
for (const pin of Object.values(contract.verifier)) {
  if (!installer.includes(pin)) throw new Error("The compact installer differs from the release pins");
}
const boatScript = await readFile(resolve("boat/verify-job.sh"), "utf8");
if (!boatScript.includes("cp e2b/runtime/package.json e2b/runtime/package-lock.json .") ||
    !contract.trustedPaths.includes("e2b/runtime") || !contract.trustedPaths.includes("tsconfig.json")) {
  throw new Error("Boat must use the pinned standalone verifier dependencies and compiler configuration");
}

const judge = await readFile(resolve("boat/compact/run-job.sh"), "utf8");
for (const boundary of ["ProtectSystem=strict", "PrivateNetwork=yes", "SystemCallArchitectures=native",
  "SystemCallFilter=~@network-io", "NoNewPrivileges=yes", "MemorySwapMax=0", "isolated referee"]) {
  if (!judge.includes(boundary)) throw new Error(`Missing compact worker boundary ${boundary}`);
}

for (const [sandboxEntrypoint, addressFamilyAllowList] of [
  [
    "scripts/verify-submission.ts",
    '"--property=RestrictAddressFamilies=AF_UNIX",',
  ],
  [
    "scripts/smoke-verifier.sh",
    "--property=RestrictAddressFamilies=AF_UNIX \\",
  ],
] as const) {
  const source = await readFile(resolve(sandboxEntrypoint), "utf8");
  if (!source.includes(addressFamilyAllowList)) {
    throw new Error(`${sandboxEntrypoint} must restrict sockets to the AF_UNIX allow-list`);
  }
  if (!source.includes("SystemCallArchitectures=native")) {
    throw new Error(`${sandboxEntrypoint} must prevent alternate-ABI syscall bypasses`);
  }
  if (!source.includes("SystemCallFilter=~@network-io")) {
    throw new Error(`${sandboxEntrypoint} must deny the network-I/O syscall group`);
  }
}

const e2bOrchestrator = await readFile(
  resolve("src/lib/e2b-verifier.ts"),
  "utf8",
);
for (const requiredBoundary of [
  "allowInternetAccess: false",
  "allowPublicTraffic: false",
  'action: "pause"',
  "keepMemory: false",
  "e2bJobMetadataSchema.parse",
]) {
  if (!e2bOrchestrator.includes(requiredBoundary)) {
    throw new Error(`The E2B orchestrator is missing: ${requiredBoundary}`);
  }
}

const e2bQueueOrchestrator = await readFile(
  resolve("src/lib/e2b-queue.ts"),
  "utf8",
);
for (const requiredBoundary of [
  "allowInternetAccess: false",
  "allowPublicTraffic: false",
  'denyOut: ["0.0.0.0/0"]',
  'info.network?.denyOut?.includes("0.0.0.0/0")',
]) {
  if (!e2bQueueOrchestrator.includes(requiredBoundary)) {
    throw new Error(`The queued E2B orchestrator is missing: ${requiredBoundary}`);
  }
}

const e2bComparator = await readFile(
  resolve("scripts/run-comparator-e2b.sh"),
  "utf8",
);
for (const requiredBoundary of [
  "E2B_API_KEY",
  "GITHUB_RECORDS_TOKEN",
  "SUBMISSION_ARCHIVE_KEY",
  "socket.create_connection",
  "tls_data_reachable",
  "http_data_reachable",
  "/opt/riemann/tools/bin/lake",
  "Landlock filesystem restrictions are unavailable",
]) {
  if (!e2bComparator.includes(requiredBoundary)) {
    throw new Error(`The E2B comparator boundary is missing: ${requiredBoundary}`);
  }
}

const e2bWrapper = await readFile(
  resolve("e2b/run-verification-job.sh"),
  "utf8",
);
for (const requiredBoundary of [
  "runuser -u riemann",
  "env -i",
  "RIEMANN_PRECOMPILED_RUNTIME=1",
  ".runtime/verify-submission.mjs",
  ".runtime/finalize-e2b-job.mjs",
]) {
  if (!e2bWrapper.includes(requiredBoundary)) {
    throw new Error(`The E2B root wrapper is missing: ${requiredBoundary}`);
  }
}
if (!contract.trustedPaths.includes("e2b/runtime")) {
  throw new Error("The minimal E2B runtime lockfile must be trusted material");
}

const githubPromotion = await readFile(
  resolve("src/lib/github-promotion.ts"),
  "utf8",
);
for (const requiredBoundary of [
  "computeDirectProofDigest",
  "assertValidAttestation",
  "baseCommitSha",
  "force: false",
]) {
  if (!githubPromotion.includes(requiredBoundary)) {
    throw new Error(`The GitHub promoter is missing: ${requiredBoundary}`);
  }
}

const nextConfig = await readFile(resolve("next.config.ts"), "utf8");
for (const tracedPath of [
  ".github/workflows/build-e2b-template.yml",
  ".github/workflows/verifier-smoke.yml",
  "challenge/**/*",
  "data/**/*",
  "e2b/**/*",
  "package.json",
  "package-lock.json",
  "scripts/**/*",
  "src/lib/**/*",
]) {
  if (!nextConfig.includes(`"${tracedPath}"`)) {
    throw new Error(`next.config.ts must trace trusted runtime material: ${tracedPath}`);
  }
}
for (const templateBuildPath of [
  ".github/**/*",
  "node_modules/glob/**/*",
  "node_modules/tar/**/*",
  "node_modules/undici/**/*",
  "tsconfig.json",
]) {
  if (!nextConfig.includes(`"${templateBuildPath}"`)) {
    throw new Error(
      `next.config.ts must trace E2B template build context: ${templateBuildPath}`,
    );
  }
}

for (const trustedPath of contract.trustedPaths) {
  const path = resolve(trustedPath);
  const info = await lstat(path);
  if (info.isSymbolicLink()) {
    throw new Error(`Trusted path must not be a symbolic link: ${trustedPath}`);
  }
}

for (const record of records) {
  if (decimalToPercent(record.scoreDecimal) !== record.scorePercent) {
    throw new Error(`Score percentage is inconsistent for ${record.id}`);
  }
  if (record.formalVerification !== (record.status === "kernel-verified")) {
    throw new Error(`Formal-verification status is inconsistent for ${record.id}`);
  }
  if (record.formalVerification && !record.proofUrl) {
    throw new Error(`Kernel-verified record is missing a proof URL: ${record.id}`);
  }
  if (record.exactRational) {
    const exactDecimal = rationalToDecimal(
      record.exactRational.numerator,
      record.exactRational.denominator,
      30,
    );
    if (exactDecimal !== record.scoreDecimal) {
      throw new Error(`Displayed decimal is not derived from the exact rational for ${record.id}`);
    }
  }
}

const previousByTrack = new Map<string, (typeof records)[number]>();
for (const current of records) {
  const previous = previousByTrack.get(current.track);
  previousByTrack.set(current.track, current);
  if (!previous) continue;
  const displayedComparison = compareDecimalStrings(
    current.scoreDecimal,
    previous.scoreDecimal,
  );
  if (
    displayedComparison < 0 ||
    (displayedComparison === 0 && !current.exactRational)
  ) {
    throw new Error(`Displayed record history decreases at ${current.id}`);
  }
  if (current.date < previous.date) {
    throw new Error(`Record dates move backwards at ${current.id}`);
  }
  if (
    previous.exactRational &&
    current.exactRational &&
    compareRationals(current.exactRational, previous.exactRational) <= 0
  ) {
    throw new Error(`Exact rational record history does not increase at ${current.id}`);
  }
}

console.log(`Validated ${records.length} records and challenge contract v${contract.schemaVersion}.`);
