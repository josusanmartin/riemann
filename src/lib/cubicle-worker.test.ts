import { afterEach, beforeEach, expect, it, vi } from "vitest";
import { assertBoatWorkerIdentity, boatResult, createBoatWorker, findCompetitiveWorker,
  flowWorkerId, stageBoatFiles, stopBoatWorker, verifierCapacityBusy } from "./boat-worker";
import { CubicleIdentityError, reapCubicle } from "./cubicle-worker";

const jobId = "16d0ceae-25b5-48a5-b0dc-ae0c58cf5026";
const vm = "ce0b14b7-60d4-44bd-aa47-b513511a66f1";
const id = "cb_"+vm;
const pin = { jobId, kind:"competitive" as const, sha:"a".repeat(40) };
const digest="b".repeat(64);
const box = {id:vm, name:"rz-"+jobId, org:{name:"test-org"}, state:"running",
  labels:{job:jobId,revision:pin.sha,kind:pin.kind,service:"riemann-verifier-v1",size:"xlarge",digest},
  size:"xlarge",baseImage:"ubuntu-ci",createdAt:new Date().toISOString(),pauseOnIdleSeconds:600,
  environment:null,sourceSnapshotId:null,forkedFrom:null};
const fetcher=vi.fn();

beforeEach(()=>{
  vi.stubGlobal("fetch",fetcher);
  vi.stubEnv("RIEMANN_CUBICLE_API_KEY","test-provider-key");
  vi.stubEnv("RIEMANN_VERIFIER_PROVIDER","cubicle");
  vi.stubEnv("RIEMANN_CUBICLE_ORG","test-org");
});
afterEach(()=>{vi.resetAllMocks();vi.unstubAllEnvs();vi.unstubAllGlobals();});

it("reserves a fresh 32 GB box and validates the checkout before transferring bytes",async()=>{
  fetcher.mockImplementation(async (url:string,options:RequestInit)=>{
    expect(url.startsWith("https://api.cubicle.sh/v1/boxes")).toBe(true);
    expect(options.redirect).toBe("error");
    if (url.endsWith("/commands")) return Response.json({id:vm});
    if (options.method==="PUT") return Response.json({});
    if (url.includes("/files?")) return new Response(pin.sha+"\n");
    return Response.json(box);
  });
  expect(await createBoatWorker(jobId,pin.sha,digest,pin.kind,true)).toBe(id);
  const init=fetcher.mock.calls[0][1];
  expect(init.headers["Idempotency-Key"]).toBe("create-"+jobId);
  expect(JSON.parse(init.body)).toEqual({name:box.name,org:"test-org",labels:box.labels,
    size:"xlarge",baseImage:"ubuntu-ci",pauseOnIdleSeconds:600,wait:false});
  const proof="é".repeat(1_600_000);
  await stageBoatFiles(id,"manifest",proof,digest,pin,{jobId,token:"notification-value"});
  const calls=fetcher.mock.calls;
  const launch=calls.find(([url])=>url.endsWith("/commands"))![1];
  expect(launch.headers["Idempotency-Key"]).toBe("check-"+jobId);
  expect(JSON.parse(launch.body).timeoutSeconds).toBe(22800);
  expect(launch.body).not.toContain("test-provider-key");
  expect(launch.body).not.toContain("notification-value");
  expect(launch.body).toContain("28G");
  const writes=calls.filter(([,init])=>init.method==="PUT");
  expect(writes.map(([url])=>new URL(url).searchParams.get("path")?.split("/").at(-1)))
    .toEqual(["manifest","solution","notification","ready"]);
  expect(writes[1][1].body.equals(Buffer.from(proof))).toBe(true);
  expect(flowWorkerId("boat-cb-"+vm)).toBe(id);
});

it.each([{org:{name:"different"}},{baseImage:"debian-cloud"},{environment:"private"},
  {sourceSnapshotId:jobId},{forkedFrom:{}},{size:"large"},{labels:{...box.labels,revision:"c".repeat(40)}}])
("blocks mismatched workers before upload",async patch=>{
  fetcher.mockResolvedValueOnce(Response.json({...box,...patch}));
  await expect(stageBoatFiles(id,"manifest","source",digest,pin)).rejects.toThrow(CubicleIdentityError);
  expect(fetcher).toHaveBeenCalledTimes(1);
});

it("rejects a matching label with a different git checkout",async()=>{
  fetcher.mockResolvedValueOnce(Response.json(box)).mockResolvedValueOnce(new Response("d".repeat(40)));
  await expect(assertBoatWorkerIdentity(id,pin)).rejects.toThrow(CubicleIdentityError);
});

it("recovers allocations without creating duplicate workers or deleting other resources",async()=>{
  fetcher.mockImplementation(async ()=>Response.json({items:[box],next:null}));
  expect(await findCompetitiveWorker(jobId)).toBe(id);
  expect(new URL(fetcher.mock.calls[0][0]).searchParams.get("label")).toBe("service:riemann-verifier-v1");
  expect(await verifierCapacityBusy([jobId])).toBe(false);
  expect(await verifierCapacityBusy([])).toBe(true);
  fetcher.mockResolvedValueOnce(Response.json({...box,name:"other-job"}));
  await expect(stopBoatWorker(id)).rejects.toThrow(CubicleIdentityError);
  expect(fetcher.mock.calls.every(([,init])=>init.method==="GET")).toBe(true);
});

it("separates active, failed and complete commands and releases their VM",async()=>{
  const cmd=(state:string,exitCode:number|null)=>Response.json({items:[{state,exitCode}],next:null});
  const expires=Date.now()+10000;
  fetcher.mockResolvedValueOnce(Response.json(box)).mockResolvedValueOnce(cmd("running",null));
  expect(await boatResult(id,expires,"demo",digest)).toBeNull();
  fetcher.mockResolvedValueOnce(Response.json(box)).mockResolvedValueOnce(cmd("failed",1))
    .mockResolvedValueOnce(new Response("no proof")).mockResolvedValueOnce(new Response(""));
  expect(await boatResult(id,expires,"demo",digest)).toMatchObject({status:"rejected"});
  const receipt={schemaVersion:1,status:"rejected",submissionId:"demo",proofDigest:digest,
    completedAt:new Date().toISOString(),log:"output",message:"rejected"};
  fetcher.mockResolvedValueOnce(Response.json(box)).mockResolvedValueOnce(cmd("complete",0))
    .mockResolvedValueOnce(Response.json(receipt)).mockResolvedValueOnce(new Response(""));
  expect(await boatResult(id,expires,"demo",digest)).toMatchObject(receipt);
  fetcher.mockResolvedValueOnce(Response.json(box)).mockResolvedValueOnce(new Response(null,{status:204}));
  await stopBoatWorker(id);
  expect(fetcher.mock.calls.at(-1)?.[1].method).toBe("DELETE");
});

it("reaps only retired verifier boxes and preserves a live queue slot",async()=>{
  const retired={...box,state:"paused",createdAt:new Date(Date.now()-600000).toISOString()};
  fetcher.mockResolvedValueOnce(Response.json({items:[retired],next:null}));
  await reapCubicle([jobId]);
  expect(fetcher).toHaveBeenCalledTimes(1);
  fetcher.mockResolvedValueOnce(Response.json({items:[retired],next:null}))
    .mockResolvedValueOnce(Response.json(retired)).mockResolvedValueOnce(new Response(null,{status:204}));
  await reapCubicle([]);
  expect(fetcher.mock.calls.at(-1)?.[1].method).toBe("DELETE");
});

it("resumes a paused completed box to collect the receipt without rerunning the proof",async()=>{
  fetcher.mockResolvedValueOnce(Response.json({...box,state:"paused"}))
    .mockResolvedValueOnce(Response.json({items:[{state:"complete",exitCode:0}],next:null}))
    .mockResolvedValueOnce(Response.json({...box,state:"starting"}));
  expect(await boatResult(id,Date.now()+10000,"demo",digest)).toBeNull();
  expect(fetcher.mock.calls.at(-1)?.[0]).toContain("/start");
  expect(fetcher.mock.calls.filter(([,init])=>init.method==="POST")).toHaveLength(1);
});

it("refuses a result box with a different source digest",async()=>{
  fetcher.mockResolvedValueOnce(Response.json({...box,labels:{...box.labels,digest:"c".repeat(64)}}));
  await expect(boatResult(id,Date.now()+10000,"demo",digest)).rejects.toThrow(CubicleIdentityError);
  expect(fetcher).toHaveBeenCalledTimes(1);
});
