import { boardIds, boardRules, competitionIncumbent } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { publicRecords } from "@/lib/records";

export function GET() {
  return Response.json({
    schemaVersion: 1,
    challenges: boardIds.map(track => {
      const incumbent = competitionIncumbent(publicRecords, track);
      return {
        track, ...competitions[track], direction: "higher",
        includesRH: boardRules[track].rh,
        opening: boardRules[track].opening,
        currentRecordId: "scorePercent" in incumbent ? incumbent.id : null,
        entryThreshold: incumbent.exactRational,
        leaderboard: `/api/leaderboard?track=${track}`,
        submit: `/submit?track=${track}`,
        guide: `/agent-guide.md?track=${track}`,
      };
    }),
  }, { headers: { "Cache-Control": "public, max-age=0, must-revalidate", "Vercel-CDN-Cache-Control": "public, s-maxage=60" } });
}
