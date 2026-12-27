import { readFileSync } from "node:fs";
import { strToU8, zipSync } from "fflate";
import { boardRules, competitionTrackSchema } from "@/lib/challenge";

export function GET(request: Request) {
  const track = competitionTrackSchema.safeParse(new URL(request.url).searchParams.get("track") ?? "critical-line");
  if (!track.success) return Response.json({ error: "invalid_track" }, { status: 400 });
  const template = readFileSync(`challenge/templates/${boardRules[track.data].template}`, "utf8");
  const files = {
    "Solution.lean": strToU8("import MyProof.Bounds\n" + template),
    "MyProof/Bounds.lean": strToU8("import MyProof.Estimates\n\n-- Prove your bounds here. Import additional project modules as needed.\n"),
    "MyProof/Estimates.lean": strToU8("import ChallengeDeps.CandidateSpec\n\n-- Add the lemmas shared by your proofs here.\n"),
  };
  return new Response(new Uint8Array(zipSync(files, { mtime: new Date(2000, 0, 1) })), {
    headers: { "Content-Type": "application/zip", "Content-Disposition": 'attachment; filename="Project.zip"' },
  });
}
