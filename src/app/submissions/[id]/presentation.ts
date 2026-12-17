import { competitions } from "@/lib/competitions";
import { competitionTrackSchema } from "@/lib/challenge";
import type { RecordEntry } from "@/lib/challenge";
import { truncateDecimalString } from "@/components/format";

export function recordPresentation(record: RecordEntry) {
  const score = truncateDecimalString(record.scorePercent, 6) + "%";
  const board = competitionTrackSchema.safeParse(record.track);
  const heading = record.formalVerification && board.success
    ? competitions[board.data].title
    : record.title;
  const status = record.formalVerification
    ? "Kernel-verified lower bound"
    : "Published lower bound";
  return { score, heading, status };
}
