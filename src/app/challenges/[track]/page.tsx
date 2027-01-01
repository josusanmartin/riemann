import Link from "next/link";
import { notFound } from "next/navigation";
import { ChallengeSwitcher } from "@/components/challenge-switcher";
import { Leaderboard } from "@/components/leaderboard";
import { ExactBound } from "@/components/exact-bound";
import { truncateDecimalString } from "@/components/format";
import { boardRules, competitionIncumbent, competitionTrackSchema, rationalToDecimal } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { displayRecords } from "@/lib/display-records";
import { SimpleOnLineNotes } from "../simple-on-line-notes";
import styles from "../challenges.module.css";

type Props = { params: Promise<{ track: string }> };

async function selectBoard({ params }: Props) {
  const parsed = competitionTrackSchema.safeParse((await params).track);
  if (!parsed.success || parsed.data === "critical-line") notFound();
  return parsed.data;
}

export const revalidate = 300;

export function generateStaticParams() {
  return competitionTrackSchema.options
    .filter(track => track !== "critical-line" && track !== "simple-zeros")
    .map(track => ({ track }));
}

export async function generateMetadata(props: Props) {
  const board = competitions[await selectBoard(props)];
  return { title: board.title, description: board.description };
}

function Benchmark({ track }: { track: string }) {
  if (track === "simple-on-line") return <SimpleOnLineNotes />;
  return <>
    {track === "simple-or-double" ? <p>Write L for the number of occurrences at simple and double locations. A triple zero adds zero to L and three to N. The opening benchmark was 83.96%. The inequality 2L ≥ 3N − ∑m² turns a second-moment upper bound of 1.3208 into this target.</p> :
      <p>Sum m² once per distinct zero location, where m is its multiplicity. A double zero adds four to this sum and two to N. For an upper bound C on ∑m²/N, submit its reciprocal κ = 1/C. The opening benchmark C = 1.3208 corresponds to a score of 1250/1651. A higher score means a smaller second moment.</p>}
    <p>Chirre, Gonçalves and de Laat give the cumulative estimate under RH in Theorem 1. We use it as a benchmark. A ranked proof must beat the exact score shown above in both intervals. <a className="text-link" href="https://arxiv.org/pdf/1810.08843#page=3">Read Theorem 1</a></p>
    <p>The starter imports the counting definitions and transfer lemmas through <code>ChallengeDeps.CandidateSpec</code>. <a className="text-link" href="/templates/Multiplicity.lean" download>Download Multiplicity.lean</a></p>
  </>;
}

export default async function Board(props: Props) {
  const track = await selectBoard(props);
  const item = competitions[track];
  const entries = (await displayRecords()).filter(record => record.track === track && record.status === "kernel-verified");
  const target = competitionIncumbent(entries, track);
  const current = "scorePercent" in target;
  const percent = current ? target.scorePercent :
    rationalToDecimal((BigInt(target.exactRational.numerator) * 100n).toString(), target.exactRational.denominator, 12);

  return <main id="main-content">
    <ChallengeSwitcher selected={track} />
    <div className={`shell section-space ${styles.directory}`}>
      <Link prefetch={false} href="/challenges" className="text-link">← All challenges</Link>
      <h1>{item.title}</h1>
      <p className={styles.lede}>{item.description}</p>
      <aside className="current-record-chip" aria-label="Score to beat">
        <span>{current ? "Current verified score" : "Opening target"}</span>
        <strong>{truncateDecimalString(percent, 10)}%</strong>
        <ExactBound exactRational={target.exactRational} exactExpression={target.exactExpression} />
      </aside>
      <div className={styles.actions}>
        <Link prefetch={false} className="button button-dark" href={`/submit?track=${track}`}>Submit a proof</Link>
        <a className="text-link" href={item.starter} download>Single-file starter</a>
        <a className="text-link" href={`/templates/project?track=${track}`} download="Project.zip">Project ZIP</a>
        <Link prefetch={false} className="text-link" href={`/submit/agent?track=${track}`}>CLI instructions</Link>
      </div>
      {current ? <Leaderboard records={entries} /> : <section id="leaderboard">
        <h2>First record open</h2><p>Prove a score strictly above the exact opening target. Accepted proofs appear here after both kernels verify them.</p>
      </section>}
      <section id="rules">
        <h2>What to prove</h2>
        <p>Use N for all nontrivial zeros counted with multiplicity. Prove the claimed lower bound with an arbitrary positive error for every sufficiently large T in (T, 2T] and (0, T]. {boardRules[track].rh && "The verifier links the compact RH proof."} <Link prefetch={false} className="text-link" href="/challenge#sandbox">Sandbox and upload limits</Link></p>
        <Benchmark track={track} />
        <Link prefetch={false} className="text-link" href={`/proof-library?track=${track}`}>Reuse checked lemmas and examples →</Link>
      </section>
    </div>
  </main>;
}
