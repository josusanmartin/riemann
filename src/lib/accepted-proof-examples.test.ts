import { describe, expect, it } from "vitest";
import { acceptedProofExamples } from "./accepted-proof-examples";
import { publicRecords, records } from "./records";
import { GET } from "../app/api/proof-library/accepted/route";

describe("accepted source examples", () => {
  const original = records.find(record => record.id === "knausgard-rh-localised-85669")!;
  const id = "next-accepted-proof";
  const next = { ...original, id, sourceUrl: original.sourceUrl.replace(original.id, id),
    proofUrl: original.proofUrl!.replace(original.id, id) };

  it("picks up a newly published record ahead of older examples", () => {
    const examples = acceptedProofExamples([original, next]);
    expect(examples.map(example => example.id)).toEqual([next.id, original.id]);
    expect(examples[0].receiptUrl).toBe(next.sourceUrl.replace("submission.json", "verification/attestation.json"));
  });

  it("requires verified status and matching, immutable source and manifest links", () => {
    expect(acceptedProofExamples([
      { ...next, status: "ci-passed" }, { ...next, formalVerification: false },
      { ...next, proofUrl: null }, { ...next, proofUrl: original.proofUrl },
      { ...next, proofUrl: next.proofUrl.replace(/\/blob\/[a-f0-9]{40}/, "/blob/main") },
    ])).toEqual([]);
  });

  it("publishes the same examples in the source feed", async () => {
    const feed = await (await GET()).json();
    expect(feed.kind).toBe("accepted-source");
    expect(feed.examples).toEqual(acceptedProofExamples(publicRecords));
  });
});
