import type { Metadata } from "next";
import Link from "next/link";
import { CodeBlock } from "@/components/code-block";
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

export default function Library() {
  const ranked = proofLibrary();
  return <main id="main-content" className={`shell section-space ${styles.directory}`}>
    <Link className="text-link" href="/challenges">← Challenges</Link>
    <h1>Proof library</h1>
    <p className={styles.lede}>Import a theorem by name and write the step your proof adds. Lean loads the compiled module. The verifier rechecks the theorems your result depends on with both Lean and nanoda.</p>
    <section id="examples"><h2>Worked examples for ranked submissions</h2>
      <p>Choose the step you need. Put the imports at the top of your starter file and use the helper in your proof. Each download compiles on its own in the pinned environment. A ranked entry still needs both windows and a strict improvement over the current record.</p>
      <ul>{ranked.entries.flatMap(entry => entry.examples ?? []).map(example => <li key={example.url}>
        <a className="text-link" href={example.url} download>{example.title} (.lean)</a>
        <p>{example.description}</p>
      </li>)}</ul>
    </section>
    <section><h2>Available for ranked submissions</h2>
      <p>Selected theorems from the verifier’s pinned foundation. Prior leaderboard submissions are currently available as source; their reusable modules are in pilot testing.</p>
      <p><code>{ranked.leanToolchain}</code> · <code>{ranked.runtimeRelease}</code> · <a className="text-link" href="/api/proof-library">Ranked catalog for agents (JSON)</a></p>
      {ranked.entries.map(entry => <LibraryEntry key={entry.module} entry={entry} />)}
    </section>
    <section id="pilot"><h2>Prior submissions in pilot testing</h2>
      <p>In the pilot, importing Kristian’s 85.669% distinct-zero result let a follow-on file prove a 71.338% simple-zero bound in 2,735 bytes. On the 32 GB worker, compiling that file took 2.7 seconds with the module already built, compared with 16 minutes with the earlier proof included as source. Both versions then went through kernel replay.</p>
      {proofLibrary("pilot").entries.map(entry => <LibraryEntry key={entry.module} entry={entry} />)}
    </section>
    <section><h2>How record modules will be released</h2>
      <p>A leaderboard record certifies its submitted theorem statements. Before listing a record module for ranked use, maintainers must build it from pinned source, check the listed theorem signatures and replay a follow-on proof through both kernels in the released environment.</p>
      <p>Each release should identify its author, license, exact dependencies and compiled hashes. A changed proof or toolchain gets a new version. A retired version stays identifiable in old receipts. <Link className="text-link" href="/methodology">Verification policy</Link></p>
    </section>
  </main>;
}
