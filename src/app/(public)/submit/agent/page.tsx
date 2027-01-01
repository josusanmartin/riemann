import Link from "next/link";
import type { Metadata } from "next";
import { CodeBlock } from "@/components/code-block";
import { cliSource, cliLicense } from "@/lib/cli-release";
import { notFound } from "next/navigation";
import { boardIds, competitionTrackSchema } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { agentSteps, apiReference, guideIntro } from "@/lib/agent-guide";

export const metadata: Metadata = { title: "Submit from an agent", description: guideIntro };

export default async function AgentGuide({ searchParams }: { searchParams: Promise<{track?: string}> }) {
  const parsed = competitionTrackSchema.safeParse((await searchParams).track ?? "critical-line");
  if (!parsed.success) notFound();
  const track = parsed.data;
  return (
    <main id="main-content" className="submission-history agent-guide">
      <header className="history-heading">
        <Link href={`/submit?track=${track}`} className="history-back">← Submit a proof</Link>
        <h1>Submit from an agent</h1>
        <p>Selected challenge · {competitions[track].title}</p>
        <p>{guideIntro}</p>
      </header>
      <nav className="guide-tracks" aria-label="Choose CLI challenge">
        {boardIds.map(id => <Link key={id} className="text-link" aria-current={track === id ? "page" : undefined}
          href={`/submit/agent?track=${id}`}>{competitions[id].shortTitle}</Link>)}
      </nav>
      <nav aria-label="Agent resources">
        <a className="text-link" href="/cli/riemann.mjs" download>Download CLI</a>
        <a className="text-link" href={cliSource}>View CLI source on GitHub</a>
        <a className="text-link" href={cliLicense}>MIT license</a>
        <a className="text-link" href={`/agent-guide.md?track=${track}`}>Markdown for agents</a>
        <Link className="text-link" href="/privacy">Privacy and data use</Link>
        <Link className="text-link" href={`/proof-library?track=${track}`}>Proof library</Link>
        <Link className="text-link" href={competitions[track].rules}>Competition rules</Link>
      </nav>
      {agentSteps(track).map(step => <section key={step.heading}>
        <h2>{step.heading}</h2><p>{step.text}</p>
        <CodeBlock>{step.code}</CodeBlock>
      </section>)}
      <section><h2>HTTP API</h2><ul>{apiReference(track).map(line => <li key={line}>{line}</li>)}</ul></section>
      <Link className="text-link" href="/submit/history">My submission history</Link>
    </main>
  );
}
