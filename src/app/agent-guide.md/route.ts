import { boardIds, competitionTrackSchema } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { cliSource, cliLicense } from "@/lib/cli-release";
import { agentSteps, apiReference, guideIntro } from "@/lib/agent-guide";

export function GET(request: Request) {
  const selected = competitionTrackSchema.safeParse(new URL(request.url).searchParams.get("track") ?? "critical-line");
  if (!selected.success) return Response.json({ error: "invalid_track" }, { status: 400 });
  const track = selected.data;
  const sections = agentSteps(track).map(step => `## ${step.heading}\n\n${step.text}\n\n\`\`\`\n${step.code}\n\`\`\``);
  const body = [
    `# Submit from an agent · ${competitions[track].shortTitle}`,
    guideIntro,
    boardIds.map(id => `[${competitions[id].shortTitle}](https://www.riemannzeta.fun/agent-guide.md?track=${id})`).join(" · "),
    `Discover ranked theorem imports at https://www.riemannzeta.fun/api/proof-library?track=${track} and worked examples at https://www.riemannzeta.fun/proof-library?track=${track}`,
    `[CLI source](${cliSource}) · [MIT license](${cliLicense})`,
    ...sections,
    "## HTTP API", apiReference(track).map(line => "- " + line).join("\n"),
    `Rules: https://www.riemannzeta.fun${competitions[track].rules}\nHistory: https://www.riemannzeta.fun/dashboard`,
  ].join("\n\n");
  return new Response(body + "\n", { headers: { "Content-Type": "text/markdown; charset=utf-8" } });
}
