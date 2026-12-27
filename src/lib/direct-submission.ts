import { createHash } from "node:crypto";
import {
  compareRationals,
  directSubmissionInputSchema,
  githubLoginSchema,
  submissionSchema,
  type DirectSubmissionInput,
  type CompetitionTrack,
  type RecordEntry,
  type Submission,
} from "@/lib/challenge";

export const MAX_DIRECT_SOLUTION_BYTES = 2_000_000;

// A project travels as base64 through the existing string-only archive and
// queue. The digest covers the normalized ZIP bytes, including every module.
export const PROJECT_PATH = "proof/Project.zip";
export const MAX_PROJECT_ENCODED = 28_000_000;
export function isProjectManifest(manifest: string): boolean {
  return manifest.includes(PROJECT_PATH) && JSON.parse(manifest).proof?.solution === PROJECT_PATH;
}

export type PreparedDirectSubmission = {
  submission: Submission;
  manifest: string;
  solution: string;
  proofDigest: string;
};

export function computeDirectProofDigest(
  manifest: string,
  solution: string,
): string {
  const project = isProjectManifest(manifest);
  return createHash("sha256")
    .update("submission.json\0")
    .update(manifest)
    .update(project ? PROJECT_PATH + "\0" : "proof/Solution.lean\0")
    .update(project ? Buffer.from(solution, "base64") : solution)
    .digest("hex");
}

export function prepareDirectSubmission(
  rawInput: unknown,
  authenticatedGithub: string,
  currentRecord: Pick<RecordEntry, "exactRational" | "exactExpression">,
  track: CompetitionTrack = "critical-line",
  project?: { solution: string },
): PreparedDirectSubmission {
  const input: DirectSubmissionInput = directSubmissionInputSchema.parse(rawInput);
  const github = githubLoginSchema.parse(authenticatedGithub);
  const solutionBytes = Buffer.byteLength(input.solution, "utf8");
  if (solutionBytes > MAX_DIRECT_SOLUTION_BYTES) {
    throw new Error("Solution.lean exceeds the 2 MB source limit");
  }
  if (compareRationals(input.score, { numerator: "1", denominator: "1" }) > 0) {
    throw new Error("A critical-line proportion cannot exceed one");
  }
  // The immutable Zeta23 baseline is an exact Lean expression involving cMT,
  // not a rational. Lean's candidate_strict_improvement theorem is therefore
  // the authority for the first direct submission. Once a rational candidate
  // has been promoted, this inexpensive exact precheck rejects stale scores
  // before spending an E2B verification slot.
  if (
    currentRecord.exactRational &&
    compareRationals(input.score, currentRecord.exactRational) <= 0
  ) {
    throw new Error("The submitted rational must strictly exceed the current record");
  }

  const submission = submissionSchema.parse({
    schemaVersion: 1,
    id: input.id,
    track,
    author: { github, displayName: input.displayName },
    score: input.score,
    proof: {
      solution: project ? PROJECT_PATH : "proof/Solution.lean",
      theorem: "candidate_critical_line_bound",
      cumulativeTheorem: "candidate_critical_line_bound_cumulative",
      improvementTheorem: "candidate_strict_improvement",
    },
    summary: input.summary,
    method: input.method,
    model: input.model,
    harness: input.harness,
    license: "Apache-2.0",
  });
  const manifest = `${JSON.stringify(submission, null, 2)}\n`;
  const solution = project?.solution ?? input.solution;
  const proofDigest = computeDirectProofDigest(manifest, solution);

  return { submission, manifest, solution, proofDigest };
}
