import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import { applyCredits, parsePublicName, publishedRecordFor, readCredits, writeCredit } from "./record-credits";
import { records, publicRecords } from "./records";
import { historyOwnerKeys } from "./submission-queue";
import { readOwnedPublication } from "./submission-archive-store";
import { savePublicName } from "../app/(private)/dashboard/credit-action";

const mocks = vi.hoisted(() => ({ session: vi.fn(), tag: vi.fn() }));
vi.mock("@/auth", () => ({ getSession: mocks.session }));
vi.mock("next/cache", () => ({ updateTag: mocks.tag }));

const id = "batchelor-ig-227-simple-v1";
const other = "batchelor-ig-227-second-moment-v1";
const record = publicRecords.find(r => r.id === id)!;
const github = "MurrayBatchelor";
const account = "12345";
const jobId = "4938dcc3-6868-40db-a331-0583d9b55ca6";
const promoted = { jobId, proofDigest: "a".repeat(64), outcome: "promoted", promotionStatus: "promoted",
  completedAt: "2026-12-29T11:00:00.000Z", message: null,
  evidenceUrl: record.sourceUrl.replace("/blob/", "/tree/").replace("/submission.json","") };
const form = (value: string) => {
  const data = new FormData();
  data.set("name", value);
  return data;
};

let blob: string | null;
let files: {path:string;type:string;sha:string}[];
let writes: number;
function makeHistory(owner: string) {
  return [{ path: `runtime/history/${owner}/${promoted.completedAt}_promoted_${promoted.proofDigest}_${jobId}.json`, type: "blob", sha: "1".repeat(40) }];
}
beforeEach(() => {
  vi.clearAllMocks();
  vi.stubEnv("AUTH_SECRET","fixture-secret");
  vi.stubEnv("GITHUB_RECORDS_TOKEN","test-only");
  vi.stubEnv("SUBMISSION_ARCHIVE_KEY", Buffer.alloc(32,6).toString("base64"));
  mocks.session.mockResolvedValue({ user: { githubLogin:github, githubId:account } });
  files = makeHistory(historyOwnerKeys(github, account)[1]);
  blob = null;
  writes = 0;
  vi.stubGlobal("fetch", vi.fn(async (input: string, init: RequestInit) => {
    const url = new URL(input);
    if (url.pathname.includes("/git/ref/")) return Response.json({ object:{sha:"a".repeat(40)} });
    if (url.pathname.includes("/git/commits/")) return Response.json({ tree:{sha:"b".repeat(40)} });
    if (url.pathname.includes("/git/trees/")) return Response.json({tree:files});
    if (url.pathname.includes("/git/blobs/")) return Response.json({ encoding:"base64",content:Buffer.from(JSON.stringify(promoted)).toString("base64") });
    expect(url.pathname).toBe("/repos/josusanmartin/riemann/contents/runtime/record-credits.json");
    if (init.method === "GET") {
      expect(url.searchParams.get("ref")).toBe("automation-queue");
      if (!blob) return new Response(null,{status:404});
      return Response.json({ content:blob, encoding:"base64", sha:"c".repeat(40) });
    }
    const body = JSON.parse(String(init.body));
    expect(init.method).toBe("PUT");
    expect(body.branch).toBe("automation-queue");
    expect(body.sha).toBe(blob ? "c".repeat(40) : undefined);
    blob = body.content; writes++;
    return Response.json({}, {status:201});
  }));
});
afterEach(() => {vi.unstubAllEnvs();vi.unstubAllGlobals()});

describe("per-record public attribution", () => {
  it("preserves the original verified credit and corrects the simple board only", () => {
    expect(records.find(r => r.id===id)?.author).toBe(github);
    expect(record.author).toBe("Murray T Batchelor");
    expect(records.find(r => r.id===other)).toEqual(publicRecords.find(r => r.id===other));
    expect(publishedRecordFor(promoted)).toEqual(record);
    expect(publishedRecordFor({...promoted,outcome:"rejected"})).toBeUndefined();
    expect(publishedRecordFor({...promoted,evidenceUrl:promoted.evidenceUrl.replace(id,other)})).toBeUndefined();
    expect(publishedRecordFor({...promoted,evidenceUrl:promoted.evidenceUrl.replace("github.com","example.org")})).toBeUndefined();
  });

  it("edits one credited name after account verification and supports switching to the handle", async () => {
    const result = await savePublicName(jobId,record.author,form("  María 李  "));
    expect(result).toEqual({name:"María 李"});
    expect(mocks.tag).toHaveBeenCalledOnce();
    expect(writes).toBe(1);
    expect(Buffer.from(blob!,"base64").toString()).not.toContain("María");
    const updated=applyCredits((await readCredits()).credits);
    expect(updated).toEqual(publicRecords.map(r=>r.id===id?{...r,author:"María 李"}:r));
    expect(await savePublicName(jobId,"María 李",form(github))).toEqual({name:github});
    expect(applyCredits((await readCredits()).credits).find(r=>r.id===id)?.author).toBe(github);
    expect(writes).toBe(2);
  });

  it("checks a stable account ID, including after a login change, and refuses login-only receipts", async () => {
    expect(await readOwnedPublication("renamed",account,jobId)).toEqual(promoted);
    expect(await readOwnedPublication(github,"777",jobId)).toBeNull();
    files = makeHistory(historyOwnerKeys(github,account)[0]);
    expect(await readOwnedPublication(github,account,jobId)).toBeNull();
    expect(await savePublicName(jobId,record.author,form("Edited"))).toHaveProperty("error");
    expect(writes).toBe(0);
  });

  it("rejects signed-out requests, other accounts and attempts with no proof", async () => {
    mocks.session.mockResolvedValueOnce(null).mockResolvedValueOnce({user:{githubLogin:github,githubId:"42"}});
    for (const key of [jobId,jobId,"00bfc277-a632-4dae-a0dd-fb7dd6342ec1"]) {
      expect(await savePublicName(key,record.author,form("Edited"))).toHaveProperty("error");
    }
    expect(writes).toBe(0);
  });

  it("handles competing changes without losing other credits", async () => {
    vi.mocked(fetch).mockResolvedValueOnce(new Response(null,{status:404})).mockResolvedValueOnce(new Response(null,{status:409}));
    expect(await writeCredit(record,"First name",record.author)).toBe("saved");
    expect(await writeCredit(record,"Other name",record.author)).toBe("changed");
    expect(await writeCredit(record,"First name","First name")).toBe("saved");
    const second=publicRecords.find(r=>r.id===other)!;
    expect(await writeCredit(second,"Second name",second.author)).toBe("saved");
    expect(writes).toBe(2);
    const updated=applyCredits((await readCredits()).credits);
    expect(updated.find(r=>r.id===id)?.author).toBe("First name");
    expect(updated.find(r=>r.id===other)?.author).toBe("Second name");
  });

  it("does not overwrite unreadable metadata",async()=>{
    blob=Buffer.from("invalid").toString("base64");
    expect(await savePublicName(jobId,record.author,form("New"))).toHaveProperty("error");
    expect(writes).toBe(0);
  });

  it("normalizes names and rejects blank, oversized and control text",()=>{
    expect(parsePublicName("  Jose\u0301  ")).toBe("José");
    for(const input of [" ", "A".repeat(101), "Name\nName", "Name\u202e", "<Name>", null]) expect(parsePublicName(input)).toBeNull();
  });
});
