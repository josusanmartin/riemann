import { describe, expect, it } from "vitest";
import { GET } from "../app/api/proof-library/route";
import { boardIds, boardRules } from "./challenge";
import { proofLibrary } from "./proof-library";

describe("public proof library", () => {
  it("serves the ranked catalog by default and keeps pilot imports opt-in", async () => {
    const query = (suffix: string) => GET(new Request("https://example.test/api/proof-library" + suffix));
    const ranked = await query("").json();
    expect(ranked).toEqual(proofLibrary("ranked"));
    expect(ranked.entries.every((entry: {availability: string}) => entry.availability === "ranked")).toBe(true);
    expect(ranked.entries.map((entry: {module: string}) => entry.module)).not.toContain("RecordLib.Prior");
    expect((await query("?status=pilot").json()).entries).toContainEqual(expect.objectContaining({ module: "RecordLib.Prior", availability: "pilot" }));
    expect(query("?status=typo").status).toBe(400);
  });
});

it("limits imports and examples to the selected worker", async () => {
  for (const track of boardIds) {
    const catalog = proofLibrary("ranked", track);
    expect(catalog.entries.some(entry => entry.module === "Multiplicity")).toBe(["simple-or-double", "second-moment"].includes(track));
    expect(catalog.entries.some(entry => entry.module === "Main")).toBe(boardRules[track].rh);
    expect(JSON.stringify(catalog)).toContain("DyadicToCumulative.lean");
    expect(JSON.stringify(catalog).includes("DistinctOnLine.lean")).toBe(boardRules[track].rh);
  }
  expect(GET(new Request("https://example.test/api/proof-library?track=invalid")).status).toBe(400);
});
