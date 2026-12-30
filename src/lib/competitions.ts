import type { CompetitionTrack } from "./challenge";

// Public navigation and presentation. The verifier owns the trusted Lean targets.
export const competitions = {
  "critical-line": {
    title: "Distinct zeros on the critical line", shortTitle: "Distinct zeros",
    description: "Count each location on the line once, including locations where several zeros coincide.",
    board: "/#leaderboard", rules: "/challenge", starter: "/templates/Solution.lean",
  },
  "simple-zeros": {
    title: "Simple zeros", shortTitle: "Simple zeros",
    description: "Count only zeros of multiplicity one. A double zero contributes zero to this count.",
    board: "/challenges/simple-zeros", rules: "/challenges/simple-zeros", starter: "/templates/Simple.lean",
  },
  "simple-or-double": {
    title: "Zeros of multiplicity at most two", shortTitle: "Simple or double",
    description: "Count simple zeros once and double zeros twice. Higher multiplicities contribute only to the denominator.",
    board: "/challenges/simple-or-double", rules: "/challenges/simple-or-double", starter: "/templates/Low.lean",
  },
  "second-moment": {
    title: "Multiplicity second moment", shortTitle: "Second moment",
    description: "Tighten the upper bound on the sum of squared multiplicities per zero. The ranked score is its reciprocal.",
    board: "/challenges/second-moment", rules: "/challenges/second-moment", starter: "/templates/Second.lean",
  },
  "simple-on-line": {
    title: "Simple zeros on the critical line", shortTitle: "Simple on line · no RH",
    description: "Prove how many zeros are both simple and on the critical line without using the supplied RH proof.",
    board: "/challenges/simple-on-line", rules: "/challenges/simple-on-line", starter: "/templates/SimpleOnLine.lean",
  },
} satisfies Record<CompetitionTrack, {
  title: string; shortTitle: string; description: string; board: string; rules: string; starter: string;
}>;
