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
  "unconditional": {
    title: "Critical line without the RH library", shortTitle: "Without RH",
    description: "Improve the distinct critical-line bound using the original Zeta23 foundation, with no supplied proof of RH.",
    board: "/challenges/unconditional", rules: "/challenges/unconditional", starter: "/templates/Unconditional.lean",
  },
  "second-moment": {
    title: "Multiplicity second moment", shortTitle: "Second moment",
    description: "Tighten the upper bound on the sum of squared multiplicities per zero. The ranked score is its reciprocal.",
    board: "/challenges/second-moment", rules: "/challenges/second-moment", starter: "/templates/Second.lean",
  },
} satisfies Record<CompetitionTrack, {
  title: string; shortTitle: string; description: string; board: string; rules: string; starter: string;
}>;
