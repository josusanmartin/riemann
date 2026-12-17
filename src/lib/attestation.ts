import nanodaRelease from "../../boat/compact/nanoda-release.json";
import { publicationMismatchMessage, nanodaMismatchMessage } from "./publication-feedback";
import {
  boardRules,
  compareRationals,
  rationalToDecimal,
  type ChallengeContract,
  type Submission,
  type VerificationAttestation,
} from "@/lib/challenge";

export function assertValidAttestation(
  submission: Submission,
  attestation: VerificationAttestation,
  contract: ChallengeContract,
  challengeDigest: string,
  verifierTemplateDigest: string,
): void {
  if ((attestation.track ?? "critical-line") !== submission.track) {
    throw new Error("Attestation belongs to a different challenge");
  }
  if (attestation.submissionId !== submission.id) {
    throw new Error("Attestation belongs to a different submission");
  }
  if (
    attestation.author.github.toLowerCase() !==
      submission.author.github.toLowerCase() ||
    attestation.author.displayName !== submission.author.displayName
  ) {
    throw new Error("Attested author differs from the authenticated submission");
  }
  if (
    attestation.model !== submission.model ||
    attestation.harness !== submission.harness
  ) {
    throw new Error("Attested model or harness differs from the submission");
  }
  if (contract.schemaVersion === 3 && !attestation.compactReplay) {
    throw new Error("The verifier requires a sealed dual-kernel replay");
  }
  if (contract.schemaVersion === 3 && (
    attestation.compactReplay?.nanoda?.version !== nanodaRelease.version ||
    attestation.compactReplay?.nanoda?.sha256 !== nanodaRelease.linuxX64Sha256
  )) throw new Error(nanodaMismatchMessage);
  const expectedRH = boardRules[submission.track].rh ? contract.trustedUpstream.rh.commit : undefined;
  if (attestation.rhFoundationCommit !== expectedRH) {
    throw new Error("Attestation used a different RH foundation");
  }
  if (attestation.upstreamCommit !== contract.trustedUpstream.commit) {
    throw new Error("Attestation used a different trusted upstream commit");
  }
  if (
    JSON.stringify(attestation.theoremNames) !==
    JSON.stringify([
      contract.theorems.strictImprovement,
      contract.theorems.dyadicBound,
      contract.theorems.cumulativeBound,
    ])
  ) {
    throw new Error("Attestation theorem set differs from the current contract");
  }
  if (
    JSON.stringify(attestation.permittedAxioms) !==
    JSON.stringify(contract.permittedAxioms)
  ) {
    throw new Error("Attestation axiom policy differs from the current contract");
  }
  if (compareRationals(attestation.score, submission.score) !== 0) {
    throw new Error("Attested score differs from submission score");
  }
  if (
    attestation.scoreDecimal !==
    rationalToDecimal(
      submission.score.numerator,
      submission.score.denominator,
      30,
    )
  ) {
    throw new Error("Attested decimal differs from the exact submission score");
  }
  if (attestation.verifierTemplateDigest !== verifierTemplateDigest) {
    throw new Error(publicationMismatchMessage);
  }
  if (attestation.challengeDigest !== challengeDigest) {
    throw new Error("Trusted challenge material changed after verification");
  }
}
