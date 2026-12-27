import type { RecordEntry } from "./challenge";
import { repositoryUrl } from "./site";

// Use the public ledger, where the publisher binds the manifest and source to
// one evidence commit. Historical literature entries can link to external projects.
export function acceptedProofExamples(records: readonly RecordEntry[]) {
  return records.flatMap(record => {
    if (record.status !== "kernel-verified" || !record.formalVerification || !record.proofUrl) return [];
    const prefix = repositoryUrl + "/blob/";
    const revision = record.sourceUrl.slice(prefix.length).split("/")[0];
    if (!/^[0-9a-f]{40}$/.test(revision)) return [];
    const directory = `${prefix}${revision}/submissions/${record.id}/`;
    if (record.sourceUrl !== directory + "submission.json" || ![directory + "proof/Solution.lean", directory + "proof/Project.zip"].includes(record.proofUrl)) return [];
    return [{
      id: record.id,
      track: record.track,
      author: record.author,
      date: record.date,
      method: record.method,
      scorePercent: record.scorePercent,
      exactRational: record.exactRational,
      proofUrl: record.proofUrl,
      receiptUrl: directory + "verification/attestation.json",
    }];
  }).reverse();
}
