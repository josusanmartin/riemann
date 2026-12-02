import { publicRecords } from "@/lib/records";
import { acceptedProofExamples } from "@/lib/accepted-proof-examples";

export function GET() {
  return Response.json({
    schemaVersion: 1,
    kind: "accepted-source",
    examples: acceptedProofExamples(publicRecords),
  }, { headers: { "Cache-Control": "public, max-age=0, must-revalidate" } });
}
