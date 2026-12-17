import { readFileSync } from "node:fs";
import { boardIds, boardRules } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";

export async function GET(_request: Request, context: { params: Promise<{ file: string }> }) {
  const { file } = await context.params;
  const id = boardIds.find(key => competitions[key].starter === `/templates/${file}`);
  if (!id && file !== "Multiplicity.lean") return new Response("Unknown template", { status: 404 });
  const name = id ? boardRules[id].template : "Multiplicity.lean";
  return new Response(readFileSync(`challenge/templates/${name}`, "utf8"), {
    headers: {
      "Content-Type": "text/plain; charset=utf-8",
      "Content-Disposition": `attachment; filename="${id ? "Solution.lean" : name}"`,
    },
  });
}
