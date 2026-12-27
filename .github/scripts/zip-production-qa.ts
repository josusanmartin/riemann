/** One isolated production project flow. No queue writes or publication credentials. */
import assert from "node:assert/strict";
import { createHash, randomBytes, randomUUID } from "node:crypto";
import { readFileSync, writeFileSync, existsSync } from "node:fs";
import { setTimeout as sleep } from "node:timers/promises";
import { zipSync, strToU8 } from "fflate";
import { flowTestSolutionSource, flowTestRecord, FLOW_TEST_SCORE } from "../../src/lib/flow-test";
import { prepareDirectSubmission } from "../../src/lib/direct-submission";
import { normalizeProject } from "../../src/lib/project-zip";
import { sealSubmissionArchive, openSubmissionArchive } from "../../src/lib/submission-archive";
import { validateFlowTestAttestation } from "../../src/lib/flow-test-attestation";
import { publicationDigests } from "../../src/lib/publication-material";
import { createBoatWorker, stopBoatWorker, workerId, stageBoatFiles, activeBoatFlow, boatResult, readBoatFile, workerLifetime } from "../../src/lib/boat-worker";

const revision = "699f141de1c27e483573eed3658d567b8bdbc9b8";
const file = "qa-worker.json";
const site = "https://www.riemannzeta.fun";
const info = (message: string) => console.log(new Date().toISOString(), message);
function save(name: string, value: unknown) {
  writeFileSync(name, JSON.stringify(value, null, 2)+"\n");
}
async function live(url: string) {
  const r = await fetch(url, { signal: AbortSignal.timeout(20000), redirect: "error" });
  if (!r.ok) throw new Error("Cannot verify production state " + r.status);
  return r.json();
}
async function fixture() {
  const files: Record<string, Uint8Array> = {};
  const imports = [];
  for (let i=0; i<784; ++i) {
    imports.push("import FlowQA.P"+i);
    files["FlowQA/P"+i+".lean"]=strToU8("import Init\nnamespace FlowQA\ndef part"+i+" : Nat := "+i+"\nend FlowQA\n--"+"x".repeat(25250)+"\n");
  }
  files["FlowQA/Bounds.lean"] = strToU8(imports.join("\n")+"\nimport ChallengeDeps.CandidateSpec\nimport Zeta23.Unconditional\n"+
    "theorem flowProjectImproves : currentRecordKappa < candidateKappa := by\n  norm_num [currentRecordKappa, candidateKappa]\n");
  const solution = flowTestSolutionSource.replace("import Zeta23.Unconditional","import FlowQA.Bounds")
    .replace("norm_num [currentRecordKappa, candidateKappa]", "exact flowProjectImproves");
  files["Solution.lean"] = strToU8(solution);
  const zipped=Buffer.from(zipSync(files,{level:0}));
  const project=await normalizeProject(zipped);
  assert.equal(project.fileCount,786);
  assert(project.sourceBytes > 19_000_000 && project.sourceBytes <= 20_000_000 && !project.starterPlaceholder);
  const prepared=prepareDirectSubmission({
    id:"flow-test-zip-699f141", displayName:"Riemann QA", solution:"Project.zip",
    score:FLOW_TEST_SCORE, method:"Noncompetitive multi-module Zeta23 replay",
    summary:"Operator-only project validation of the two-thirds theorem for both windows.",
    acceptLicense:true,
  },"josusanmartin",flowTestRecord,"critical-line",project);
  const jobId=randomUUID();
  const key=randomBytes(32).toString("base64");
  const archived=openSubmissionArchive(sealSubmissionArchive({
    schemaVersion:1,jobId,submittedAt:new Date().toISOString(),manifest:prepared.manifest,solution:prepared.solution,proofDigest:prepared.proofDigest
  },key),key);
  assert(archived.solution===prepared.solution && archived.manifest===prepared.manifest);
  const zip=Buffer.from(archived.solution,"base64");
  const details={revision,jobId,proofDigest:prepared.proofDigest,files:project.fileCount,sourceBytes:project.sourceBytes,
    zipBytes:zip.length,zipSha256:createHash("sha256").update(zip).digest("hex"),score:FLOW_TEST_SCORE};
  save("qa-fixture.json",details);
  writeFileSync("qa-source.zip",zip);
  writeFileSync("qa-manifest.json",prepared.manifest);
  info(JSON.stringify(details));
  return {jobId,prepared};
}
async function idle() {
  const state=await live("https://raw.githubusercontent.com/josusanmartin/riemann/automation-queue/runtime/submission-queue.json?qa="+Date.now());
  assert(state.active===null && state.pending.length===0,"Competitive queue busy");
}
async function api(path:string) {
  const response=await fetch("https://boat.dev/api/v1/sandboxes"+path,{redirect:"error",signal:AbortSignal.timeout(12000),
    headers:{Authorization:"Bearer "+process.env.RIEMANN_BOAT_API_KEY}});
  if(response.status===404)return null;
  if(!response.ok)throw new Error("Worker status "+response.status);
  return response.json();
}
async function begin() {
  const {jobId,prepared}=await fixture();
  const health=await live(site+"/api/health?qa="+Date.now());
  const material=await publicationDigests();
  assert(health.acceptingSubmissions && health.verifierIdentity.expectedCommit===revision && health.verifierProvider==="boat");
  assert(health.expectedVerifierTemplateDigest===material.template && health.expectedChallengeDigest===material.challenge);
  assert(workerLifetime===12000000 && health.verificationSeconds===10800);
  assert.equal(readFileSync("challenge/flow-test-records.json","utf8"),JSON.stringify([flowTestRecord],null,2)+"\n");
  await idle();
  if (process.argv[2]==="prepare")return;
  assert(process.env.RIEMANN_BOAT_API_KEY && process.env.GITHUB_RUN_ATTEMPT==="1");
  assert(!existsSync(file) && !await activeBoatFlow());
  const start=Date.now();
  const id=await createBoatWorker(jobId,revision,prepared.proofDigest,"flow",false);
  save(file,{id,jobId,start});
  info("Standard 16 GB worker allocated: "+id);
  await idle();
  for(let tries=1;;tries++){
    try {
      await stageBoatFiles(id,prepared.manifest,prepared.solution,prepared.proofDigest,{jobId,kind:"flow",sha:revision});
      break;
    } catch (e) {
      if(tries>=4 || Date.now()-start>148000)throw e;
      info("Retrying cold upload on same VM: "+(e as Error).message.slice(0,120));
      await sleep(9000);
    }
  }
  assert.equal((await readBoatFile(id,"riemann-incoming/ready")).trim(),prepared.proofDigest);
  info("Production upload committed, digest matched.");
}
function coordinates() {
  const c=JSON.parse(readFileSync(file,"utf8"));
  return {...c,id:workerId.parse(c.id)};
}
async function waitForReceipt(){
  const {id,start}=coordinates();
  const manifest=readFileSync("qa-manifest.json","utf8");
  const solution=readFileSync("qa-source.zip","base64");
  const meta=JSON.parse(readFileSync("qa-fixture.json","utf8"));
  const submission=JSON.parse(manifest);
  let prev="", failures=0;
  while(Date.now()<start+workerLifetime) {
    const journal=await readBoatFile(id,"riemann-stages.tsv",8000).catch(()=>"");
    if(journal && journal!==prev) {
      writeFileSync("qa-stages.tsv",journal.slice(0,5000));
      info(journal.trim().split("\n").slice(-1)[0].slice(0,130));prev=journal;
    }
    let result;
    try{ result=await boatResult(id,start+workerLifetime,submission.id,meta.proofDigest);failures=0; }
    catch(e){if(++failures>6)throw e;}
    if(result){
      save("qa-receipt.json",result);
      if(result.status!=="verified"){
        info(result.message);
        console.log(result.log.slice(-1700)); throw new Error("No verified receipt");
      }
      assert.equal(result.submissionId,submission.id);
      assert.equal(result.proofDigest,meta.proofDigest);
      assert.equal(result.attestation.previousRecordId,flowTestRecord.id);
      assert.deepEqual(result.attestation.kernels,["lean","nanoda"]);
      await validateFlowTestAttestation(result,{manifest,solution});
      const health=await live(site+"/api/health?qa="+Date.now());
      assert.equal(health.expectedVerifierTemplateDigest,result.attestation.verifierTemplateDigest);
      info("PASS: verified, test-only. Both kernels and publication fingerprints matched.");
      info(JSON.stringify(result.attestation.compactReplay));
      return;
    }
    await sleep(20000);
  }
  throw new Error("VM lifetime reached");
}
async function cleanup(){
  if(!existsSync(file))return;
  const {id,jobId,start}=coordinates();
  const usage=await api("/"+id+"/usage").catch(()=>null);
  const stats=usage?.usage??usage??{};
  const selected=Object.fromEntries(["sandboxType","seconds","dollars","running","billingMultiplier"].filter(k=>k in stats).map(k=>[k,stats[k]]));
  save("qa-usage.json",selected);info("VM usage "+JSON.stringify(selected));
  for(let n=0;n<12;n++){
    if(n%3===0)await stopBoatWorker(id).catch(()=>info("Checking shutdown state"));
    await sleep(4000);
    try {
      const current=await api("/"+id);
      let stopped=current&&["archived","deleted","stopped"].includes(current.sandbox?.state);
      if(!current){
        const boxes=await api("?label="+encodeURIComponent("job="+jobId));
        stopped=Array.isArray(boxes?.sandboxes)&&!boxes.sandboxes.some((box:{id:string,state:string})=>box.id===id&&!["archived","deleted","stopped"].includes(box.state));
      }
      if(stopped){
        const seconds=Math.ceil((Date.now()-start)/1000);
        save("qa-stop.json",{id,confirmed:true,secondsIncludingSetupAndStop:seconds});
        info("Boat shutdown confirmed. Elapsed "+seconds+" seconds.");return;
      }
    } catch { info("Waiting for worker to stop"); }
  }
  throw new Error("Check worker shutdown manually");
}
const action=process.argv[2];
if(action==="prepare"||action==="launch") await begin();
else if(action==="wait") await waitForReceipt();
else if(action==="stop") await cleanup();
else throw new Error("Unknown operation");
