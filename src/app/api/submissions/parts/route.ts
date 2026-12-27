import { guardUserApi } from "@/lib/api-guard";
import { getSubmissionSession } from "@/lib/submission-session";
import { getDailySubmissionUsage } from "@/lib/submission-queue";
import { savePart } from "@/lib/project-parts";
import { ProjectError } from "@/lib/project-zip";
import { readBoundedJson, RequestBodyTooLargeError } from "@/lib/request-json";

export const runtime = "nodejs";
export const maxDuration = 60;
const reply = (status: number, data: object) => Response.json(data, { status, headers: { "Cache-Control": "private, no-store" } });

export async function POST(request: Request) {
  const denied = guardUserApi(request, "upload");
  if (denied) return denied;
  if (process.env.SUBMISSIONS_PAUSED === "1" || process.env.PROJECT_UPLOADS_PAUSED === "1") {
    return reply(503, { message: "Project uploads are paused. No slot used." });
  }
  const session = await getSubmissionSession(request);
  const { githubLogin, githubId } = session?.user ?? {};
  if (!githubLogin || !githubId) return reply(401, { message: "Sign in before uploading a project." });
  try {
    const usage = await getDailySubmissionUsage(githubLogin, { githubId });
    if (usage.used >= usage.limit) return reply(429, { message: "Daily submission limit reached.", retryAt: usage.retryAt });
    const part = await savePart(githubId, await readBoundedJson(request, 3_610_000));
    return reply(201, { part });
  } catch (error) {
    if (error instanceof RequestBodyTooLargeError) return reply(413, { message: "Project part exceeds 2.7 MB." });
    if (error instanceof SyntaxError || error instanceof ProjectError) return reply(400, { message: "Invalid project part. No slot used." });
    return reply(502, { message: "Cannot stage this part. No slot used. Please try again." });
  }
}
