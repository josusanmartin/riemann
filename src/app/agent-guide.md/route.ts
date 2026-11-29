import { cliSource, cliLicense } from "@/lib/cli-release";
import { agentSteps, apiReference, guideIntro } from "@/lib/agent-guide";

export const dynamic = "force-static";
export function GET() {
  const sections = agentSteps.map(step => `## ${step.heading}\n\n${step.text}\n\n\`\`\`\n${step.code}\n\`\`\``);
  const body = ["# Submit from an agent", guideIntro, "Discover ranked theorem imports at https://www.riemannzeta.fun/api/proof-library. The human-readable catalog at https://www.riemannzeta.fun/proof-library also identifies pilot-only modules.", `[CLI source](${cliSource}) · [MIT license](${cliLicense})`, ...sections,
    "## HTTP API", apiReference.map(line => "- " + line).join("\n"),
    "Rules: https://www.riemannzeta.fun/challenge\nHistory: https://www.riemannzeta.fun/submit/history",
  ].join("\n\n");
  return new Response(body + "\n", { headers: { "Content-Type": "text/markdown; charset=utf-8" } });
}
