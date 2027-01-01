import { afterEach, expect, it, vi } from "vitest";
import { GET } from "./route";

const { session } = vi.hoisted(() => ({session:vi.fn()}));
vi.mock("@/auth",()=>({getSession:session}));
vi.mock("@/lib/submission-archive-store",()=>({
  isSubmissionArchiveMaintainer: (login:string, id:string)=>login==="maintainer" && id==="123"
}));
afterEach(()=>session.mockReset());

it("keeps personalized navigation out of shared caches and returns only the display fields",async()=>{
  for (const [login,githubId,admin] of [["maintainer","123",true],["maintainer","4",false],["solver","5",false]] as const) {
    session.mockResolvedValueOnce({user:{githubLogin:login,githubId,email:"private@example.test"}});
    const response=await GET();
    expect(response.headers.get("cache-control")).toBe("private, no-store");
    expect(response.headers.get("vary")).toContain("Cookie");
    expect(await response.json()).toEqual({login,admin});
  }
  session.mockResolvedValueOnce(null);
  expect(await (await GET()).json()).toBeNull();
});
