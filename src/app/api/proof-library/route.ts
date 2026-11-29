import { proofLibrary } from "@/lib/proof-library";

export function GET(request: Request) {
  const status = new URL(request.url).searchParams.get("status") ?? "ranked";
  if (status !== "ranked" && status !== "pilot") {
    return Response.json({ error: "Choose status=ranked or status=pilot." }, { status: 400 });
  }
  return Response.json(proofLibrary(status), { headers: { "Cache-Control": "public, max-age=0, must-revalidate" } });
}
