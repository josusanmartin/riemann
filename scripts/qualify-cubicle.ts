// Operator-only replay of one pinned public proof, with no ranking or callback.
import { createHash, randomUUID } from "node:crypto";
import { readFile, writeFile } from "node:fs/promises";
import { setTimeout as delay } from "node:timers/promises";
import { execFileSync } from "node:child_process";
import { createCubicle, stageCubicle, deleteCubicle, readCubicleFile, cubicleSelected } from "../src/lib/cubicle-worker";
import { boatResult, workerLifetime } from "../src/lib/boat-worker";
import { computeDirectProofDigest } from "../src/lib/direct-submission";
import { assertValidAttestation } from "../src/lib/attestation";
import { publicationDigests } from "../src/lib/publication-material";
import { contract } from "../src/lib/records";
import { submissionSchema } from "../src/lib/challenge";

if (!cubicleSelected()) throw new Error("Select the Cubicle verifier first");
const record = "knausgard-rh-reflected-kernel-8542";
const sha = execFileSync("git", ["rev-parse","HEAD"], {encoding:"utf8"}).trim();
const pin = { jobId:randomUUID(), kind:"qualification" as const, sha };
const manifest = await readFile(`submissions/${record}/submission.json`,"utf8");
const source = await readFile(`submissions/${record}/proof/Solution.lean`,"utf8");
if (createHash("sha256").update(source).digest("hex")!=="57ee6e4def6c05145ce8196f49ce6302b211a24fa4feb091afbd732db93a12f3")
  throw new Error("Unexpected canary source");
const submission = submissionSchema.parse(JSON.parse(manifest));
if(submission.id!==record) throw new Error("Unexpected canary manifest");
const digest = computeDirectProofDigest(manifest,source);
execFileSync("python3",["boat/compact/records-at-admission.py",record,"canary-records.json"]);
const expected = await publicationDigests(await readFile("canary-records.json","utf8"));
const expires = Date.now()+workerLifetime;
const id = await createCubicle(pin,digest,true);
try {
  await stageCubicle(id,manifest,source,digest,pin);
  for (;;) {
    const result = await boatResult(id,expires,record,digest);
    if (!result) {await delay(30000);continue;}
    if(result.status!=="verified" || result.proofDigest!==digest || result.submissionId!==record)
      throw new Error("Qualification did not pass");
    assertValidAttestation(submission,result.attestation,contract,expected.challenge,expected.template);
    await writeFile("canary-attestation.json",JSON.stringify(result.attestation,null,2)+"\n");
    await writeFile("canary-stages.tsv",await readCubicleFile(id,"riemann-stages.tsv"));
    console.log("Matched both kernels and publication fingerprints");
    break;
  }
} finally {
  await deleteCubicle(id);
}
