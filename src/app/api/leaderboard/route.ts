import { NextResponse } from "next/server";
import { boardRules, competitionIncumbent, competitionTrackSchema } from "@/lib/challenge";
import { displayRecords } from "@/lib/display-records";

export async function GET(request: Request): Promise<NextResponse> {
  const track = competitionTrackSchema.safeParse(new URL(request.url).searchParams.get("track") ?? "critical-line");
  if (!track.success) return NextResponse.json({ error: "invalid_track" }, { status: 400 });
  const records = (await displayRecords()).filter(record => record.track === track.data);
  const incumbent = competitionIncumbent(records, track.data);
  return NextResponse.json(
    {
      schemaVersion: 1,
      track: track.data,
      direction: "higher",
      metric: track.data === "second-moment" ? "N / sum(m²)" : "proportion",
      includesRH: boardRules[track.data].rh,
      current: records.find(record => record.id === incumbent.id) ?? null,
      entryThreshold: incumbent.exactRational,
      records,
    },
    {
      headers: {
        "Cache-Control": "public, max-age=0, must-revalidate", "Vercel-CDN-Cache-Control": "public, s-maxage=60",
      },
    },
  );
}
