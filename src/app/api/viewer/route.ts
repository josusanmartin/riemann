import { getSession } from "@/auth";
import { isSubmissionArchiveMaintainer } from "@/lib/submission-archive-store";

// Only navigation uses this projection. Every private page and action still
// verifies its own session. This response must never enter a shared cache.
export const dynamic = "force-dynamic";
export async function GET() {
  const user = (await getSession())?.user;
  return Response.json(user ? {
    login: user.githubLogin ?? user.name ?? "github",
    admin: isSubmissionArchiveMaintainer(user.githubLogin, user.githubId),
  } : null, { headers: { "Cache-Control": "private, no-store", Vary: "Cookie" } });
}
