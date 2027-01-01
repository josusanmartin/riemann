import {expect, it} from "vitest";
import { publicSection,sourceGroup } from "./public-reads";
import {generateStaticParams,GET} from "../app/reads/[section]/[source]/route";

it("drops account, submission, API, unknown and login URLs",()=>{
  for (const path of ["/admin","/admin/secret","/api/submissions","/dashboard","/signin","/submit",
    "/submit/history","/cli/login","/things","/submissions/id/extra","/privacy","/submissions?query=value"]) {
    expect(publicSection(path)).toBeNull();
  }
  expect(publicSection("/submissions/record-42")).toBe("proof");
  expect(publicSection("/challenges/simple-on-line")).toBe("simple-on-line");
});

it("retains a fixed category only and never personalizes a counter",()=>{
  const base="https://www.riemannzeta.fun";
  for (const [url,group] of [["","direct"],["invalid","direct"],[base+"/admin","internal"],
    ["https://www.google.es/?q=private","search"],["https://t.co/secret","social"],
    ["https://example.org/private","referral"]]) expect(sourceGroup(url,base)).toBe(group);
  const paths=generateStaticParams();
  expect(paths).toContainEqual({section:"proof",source:"social"});
  expect(new Set(paths.map(p=>JSON.stringify(p))).size).toBe(paths.length);
  expect(GET().headers.get("set-cookie")).toBeNull();
});
