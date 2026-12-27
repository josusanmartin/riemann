import { guardUserApi } from "@/lib/api-guard";
import { getSubmissionSession } from "@/lib/submission-session";
import { getDailySubmissionUsage } from "@/lib/submission-queue";
import { loadProject, savePart } from "@/lib/project-parts";
import { normalizeProject, ProjectError } from "@/lib/project-zip";
import { readBoundedJson, RequestBodyTooLargeError } from "@/lib/request-json";

export const runtime = "nodejs";
export const maxDuration = 300;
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
    const input = await readBoundedJson(request, 3_610_000);
    if (input && typeof input === "object" && "projectParts" in input) {
      const project = await normalizeProject(await loadProject(githubId, input.projectParts));
      return reply(200, { status: "layout-checked", fileCount: project.fileCount, sourceBytes: project.sourceBytes, starterPlaceholder: project.starterPlaceholder });
    }
    const part = await savePart(githubId, input);
    return reply(201, { part });
  } catch (error) {
    if (error instanceof RequestBodyTooLargeError) return reply(413, { message: "Project part exceeds 2.7 MB." });
    if (error instanceof ProjectError) return reply(400, { message: error.message + " No slot used." });
    if (error instanceof SyntaxError) return reply(400, { message: "Invalid project part. No slot used." });
    return reply(502, { message: "Cannot stage this part. No slot used. Please try again." });
  }
}
