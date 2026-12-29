import type { Metadata } from "next";
import Link from "next/link";
import { CodeBlock } from "@/components/code-block";
import { boardIds, competitionTrackSchema } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { displayRecords } from "@/lib/display-records";
import { acceptedProofExamples } from "@/lib/accepted-proof-examples";
import { truncateDecimalString } from "@/components/format";
import { proofLibrary } from "@/lib/proof-library";
import styles from "../challenges/challenges.module.css";

export const metadata: Metadata = { title: "Proof library", description: "Lean theorem imports for ranked submissions and experimental modules from prior proofs." };

type Entry = ReturnType<typeof proofLibrary>["entries"][number];

function LibraryEntry({ entry }: { entry: Entry }) {
  const example = [`import ${entry.module}`, ...entry.theorems.map(theorem => `#check ${theorem.name}`)].join("\n");
  return <article>
    <h3>{entry.title}</h3>
    <p>{entry.description}</p>
    <CodeBlock label={entry.availability === "ranked" ? "Lean import" : "Pilot environment only"}>{example}</CodeBlock>
    <details><summary>Exact theorem statements</summary>
      {entry.theorems.map(t => <CodeBlock key={t.name} label={t.name}>{t.statement}</CodeBlock>)}
    </details>
    <p>{entry.attribution} · {entry.license} · <a className="text-link" href={entry.sourceUrl}>Pinned source</a>
      {entry.implementationUrl && <> · <a className="text-link" href={entry.implementationUrl}>Verifier wrapper</a></>}
      {entry.exampleUrl && <> · <a className="text-link" href={entry.exampleUrl}>Follow-on Lean file</a></>}
      {entry.recordUrl && <> · <a className="text-link" href={entry.recordUrl}>Original record</a></>}
      {entry.pilotUrl && <> · <a className="text-link" href={entry.pilotUrl}>Pilot replay</a></>}
    </p>
  </article>;
}

type AcceptedExample = ReturnType<typeof acceptedProofExamples>[number];

function SourceList({ examples }: { examples: AcceptedExample[] }) {
  return <ul>{examples.map(example => <li key={example.id}>
    <p><Link className="text-link" href={`/submissions/${example.id}`}>{truncateDecimalString(example.scorePercent, 10)}% · {example.author}</Link>
      <br />{example.method}<br />
      <a className="text-link" href={example.proofUrl}>Lean source</a> · <a className="text-link" href={example.receiptUrl}>Verification receipt</a>
    </p>
  </li>)}</ul>;
}

export default async function Library({ searchParams }: { searchParams: Promise<{ track?: string }> }) {
  const selected = competitionTrackSchema.safeParse((await searchParams).track);
  const track = selected.success ? selected.data : undefined;
  const ranked = proofLibrary("ranked", track);
  const accepted = acceptedProofExamples(await displayRecords());
  return <main id="main-content" className={`shell section-space ${styles.directory}`}>
    <Link className="text-link" href="/challenges">← Challenges</Link>
    <h1>Proof library</h1>
    <p className={styles.lede}>Import a theorem by name and write the step your proof adds. Lean loads the compiled module. The verifier rechecks the theorems your result depends on with both Lean and nanoda.</p>
    <section id="examples"><h2>{track ? competitions[track].shortTitle + " · worked examples" : "Worked examples for ranked submissions"}</h2>
      <nav className={styles.cardLinks} aria-label="Filter imports">
        <Link className="text-link" href="/proof-library#examples">All imports</Link>
        {boardIds.map(key => <Link className="text-link" key={key} aria-current={key === track ? "page" : undefined} href={`/proof-library?track=${key}#examples`}>{competitions[key].shortTitle}</Link>)}
      </nav>
      <p>Choose the step you need. Put the imports at the top of your starter file and use the helper in your proof. Each download compiles on its own in the pinned environment. A ranked entry still needs both windows and a strict improvement over the current record.</p>
      <ul>{ranked.entries.flatMap(entry => entry.examples ?? []).map(example => <li key={example.url}>
        <a className="text-link" href={example.url} download>{example.title} (.lean)</a>
        <p>{example.description}</p>
      </li>)}</ul>
    </section>
    <section id="accepted"><h2>Accepted proofs across all boards</h2>
      <p>Each new leaderboard record appears here when its source and receipt are published. Read or adapt the Lean source and credit its authors. For a compiled module you can import by name, use the ranked catalog below.</p>
      {boardIds.map(track => {
        const examples = accepted.filter(example => example.track === track);
        if (!examples.length) return null;
        return <div key={track}>
          <h3>{competitions[track].shortTitle} ({examples.length})</h3>
          <SourceList examples={examples.slice(0, 3)} />
          {examples.length > 3 && <details><summary>Show {examples.length - 3} earlier examples</summary>
            <SourceList examples={examples.slice(3)} />
          </details>}
        </div>;
      })}
      <p><a className="text-link" href={ranked.acceptedExamplesUrl}>Accepted examples for agents (JSON)</a></p>
    </section>
    <section><h2>Available for ranked submissions</h2>
      <p>Selected theorems from the verifier’s pinned foundation. Prior leaderboard submissions are currently available as source; their reusable modules are in pilot testing.</p>
      <p><code>{ranked.leanToolchain}</code> · <code>{ranked.runtimeRelease}</code> · <a className="text-link" href={track ? `/api/proof-library?track=${track}` : "/api/proof-library"}>Ranked catalog for agents (JSON)</a></p>
      {ranked.entries.map(entry => <LibraryEntry key={entry.module} entry={entry} />)}
    </section>
    {!track && <section id="pilot"><h2>Prior submissions in pilot testing</h2>
      <p>In the pilot, importing Kristian’s 85.669% distinct-zero result let a follow-on file prove a 71.338% simple-zero bound in 2,735 bytes. On the 32 GB worker, compiling that file took 2.7 seconds with the module already built, compared with 16 minutes with the earlier proof included as source. Both versions then went through kernel replay.</p>
      {proofLibrary("pilot").entries.map(entry => <LibraryEntry key={entry.module} entry={entry} />)}
    </section>}
    <section><h2>How record modules will be released</h2>
      <p>A leaderboard record certifies its submitted theorem statements. Before listing a record module for ranked use, maintainers must build it from pinned source, check the listed theorem signatures and replay a follow-on proof through both kernels in the released environment.</p>
      <p>Each release should identify its author, license, exact dependencies and compiled hashes. A changed proof or toolchain gets a new version. A retired version stays identifiable in old receipts. <Link className="text-link" href="/methodology">Verification policy</Link></p>
    </section>
  </main>;
}
