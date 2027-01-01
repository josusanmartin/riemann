import { displayRecords } from "@/lib/display-records";
import { acceptedProofExamples } from "@/lib/accepted-proof-examples";

export async function GET() {
  return Response.json({
    schemaVersion: 1,
    kind: "accepted-source",
    examples: acceptedProofExamples(await displayRecords()),
  }, { headers: { "Cache-Control": "public, max-age=0, must-revalidate", "Vercel-CDN-Cache-Control": "public, s-maxage=60" } });
}
