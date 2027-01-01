import { competitionTrackSchema } from "@/lib/challenge";
import { proofLibrary } from "@/lib/proof-library";

export function GET(request: Request) {
  const status = new URL(request.url).searchParams.get("status") ?? "ranked";
  if (status !== "ranked" && status !== "pilot") {
    return Response.json({ error: "Choose status=ranked or status=pilot." }, { status: 400 });
  }
  const track = competitionTrackSchema.optional().safeParse(new URL(request.url).searchParams.get("track") ?? undefined);
  if (!track.success) return Response.json({ error: "invalid_track" }, { status: 400 });
  return Response.json(proofLibrary(status, track.data), { headers: { "Cache-Control": "public, max-age=0, must-revalidate", "Vercel-CDN-Cache-Control": "public, s-maxage=60" } });
}
