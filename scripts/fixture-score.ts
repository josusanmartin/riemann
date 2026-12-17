import type { RecordEntry } from "../src/lib/challenge";

// For p/q < 1, p + 1 is at most q, so both fields fit even at 200 digits.
export function improvingFixtureScore(current: RecordEntry["exactRational"]) {
  if (!current) return { numerator: "1", denominator: "1" };
  return {
    numerator: (BigInt(current.numerator) + 1n).toString(),
    denominator: current.denominator,
  };
}
