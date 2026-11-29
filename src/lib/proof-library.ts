import entries from "../../data/proof-library.json";
import contract from "../../challenge/contract.json";
import runtime from "../../challenge/compact-runtime.json";

export function proofLibrary(availability: "ranked" | "pilot" = "ranked") {
  return {
    schemaVersion: 1,
    availability,
    acceptedExamplesUrl: "https://www.riemannzeta.fun/api/proof-library/accepted",
    leanToolchain: contract.trustedUpstream.leanToolchain,
    mathlibCommit: contract.trustedUpstream.mathlibCommit,
    runtimeRelease: runtime.release,
    runtimePartsSha256: runtime.parts,
    zetaRelease: runtime.zeta.release,
    zetaSha256: runtime.zeta.sha256,
    entries: entries.filter(entry => entry.availability === availability),
  };
}
