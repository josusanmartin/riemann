import { ExactBound } from "@/components/exact-bound";
import { ChallengeSwitcher } from "@/components/challenge-switcher";
import type { Metadata } from "next";
import Link from "next/link";
import { displayRecords } from "@/lib/display-records";
import { truncateDecimalString } from "@/components/format";
import { Leaderboard } from "@/components/leaderboard";
import styles from "../challenges.module.css";

export const revalidate = 300;

export const metadata: Metadata = { title: "Simple-zero leaderboard", description: "Prove lower bounds for zeros of multiplicity one in both height intervals." };

export default async function SimpleZeros() {
  const records = (await displayRecords()).filter(record => record.track === "simple-zeros" && record.status === "kernel-verified");
  const opening = records[0];
  const current = records.at(-1);
  return <main id="main-content"><ChallengeSwitcher selected="simple-zeros" />
    <div className={`shell section-space ${styles.directory}`}>
    <Link prefetch={false} href="/challenges" className="text-link">← All challenges</Link>
    <h1>Simple zeros</h1>
    <p className={styles.lede}>Prove that a larger proportion of the nontrivial zeros of ζ have multiplicity one. Count every zero with multiplicity in the denominator.</p>
    {current && <aside className="current-record-chip" aria-label="Current simple-zero record">
      <span>Current verified lower bound</span>
      <strong>{truncateDecimalString(current.scorePercent, 10)}%</strong>
      <ExactBound exactRational={current.exactRational} exactExpression={current.exactExpression} />
    </aside>}
    <div className={styles.actions}>
      <Link prefetch={false} className="button button-dark" href="/submit?track=simple-zeros">Submit a ranked proof</Link>
      <a className="text-link" href="/templates/Simple.lean" download>Single-file starter</a>
      <a className="text-link" href="/templates/project?track=simple-zeros" download="Project.zip">Project ZIP</a>
      <Link prefetch={false} className="text-link" href="#rules">Scoring rules</Link>
    </div>
    {records.length ? <Leaderboard records={records} /> : <section id="leaderboard"><h2>Leaderboard</h2><p>The first record is open. Submit an exact rational above ⅔ and prove it in both intervals. Accepted entries appear here after Lean and nanoda replay the proof.</p></section>}
    <section id="rules"><h2>What earns a record?</h2>
      <p>This board counts simple zeros everywhere and supplies the RH proof. To count only simple zeros on the line without that proof, choose <Link prefetch={false} className="text-link" href="/challenges/simple-on-line">Simple zeros on the critical line</Link>.</p>
      <p>For every ε &gt; 0, prove that the fraction of simple zeros is at least κ − ε for all sufficiently large T, both in (T, 2T] and in (0, T]. Use Zeta23’s <code>Nsimple</code> and <code>Ncount</code>. A zero of multiplicity three contributes zero to the numerator and three to the denominator.</p>
      <p>{opening ? <>The board opened at <Link prefetch={false} className="text-link" href={`/submissions/${opening.id}`}>{truncateDecimalString(opening.scorePercent, 14)}%</Link>. New entries must beat the current verified simple-zero record.</> : "The first submission must beat ⅔."} The pinned RH proof, axiom policy and shared five-upload daily allowance apply to this leaderboard. <Link prefetch={false} className="text-link" href="/challenge#sandbox">Sandbox limits</Link></p>
    </section>
    <section><h2>Formalize Xu’s theorem</h2>
      <p>Xu’s Theorem 1 gives a cumulative lower bound of 71.27406684% under RH. You can submit a Lean formalization of that theorem on its own.</p>
      <Link prefetch={false} className="text-link" href="/challenges/simple-zeros/xu">See the fixed theorem and submit a project →</Link>
    </section>
  </div></main>;
}
