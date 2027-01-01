import Link from "next/link";
import { ArrowUpRight, Search, Terminal } from "lucide-react";
import { BoundChart } from "@/components/bound-chart";
import { Leaderboard, exactValue } from "@/components/leaderboard";
import { ScoreCopy } from "@/components/score-copy";
import { boardIds, boardRules, competitionIncumbent, rationalToDecimal } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { displayRecords } from "@/lib/display-records";
import { truncateDecimalString } from "@/components/format";
import { repositoryUrl } from "@/lib/site";
import styles from "@/components/ledger.module.css";

export const revalidate = 300;

export default async function Home() {
  const records = await displayRecords();
  const history = records.filter(r => r.track === "critical-line");
  return <main className={`shell ${styles.home}`} id="main-content">
    <div className={styles.bar}>
      <h1>Riemann zeta records</h1>
      <form method="get" action="/submissions" role="search">
        <input aria-label="Search record archive" type="search" name="q" maxLength={120} placeholder="Author, method, score or ID"/>
        <button aria-label="Search"><Search size={16}/></button>
      </form>
    </div>
    <p className={styles.intro}>Lean and nanoda verify ranked proofs in both height intervals. Opening thresholds are unclaimed.</p>
    <table className={`${styles.rows} ${styles.overview}`} aria-label="Current leaderboard scores">
      <thead><tr><th>Challenge</th><th>Score to beat</th><th>Contributor</th><th>Record date</th><th>Tools</th></tr></thead>
      <tbody>{boardIds.map(track => {
        const item = competitions[track];
        const target = competitionIncumbent(records, track);
        const current = "scorePercent" in target;
        const percent = current ? target.scorePercent : rationalToDecimal((BigInt(target.exactRational.numerator)*100n).toString(), target.exactRational.denominator,12);
        const detail = current ? `/submissions/${target.id}` : item.board;
        return <tr key={track}>
          <th scope="row"><Link prefetch={false} href={item.board}>{item.title}{!boardRules[track].rh && " · no RH"}</Link></th>
          <td className={styles.value}>
            <Link prefetch={false} href={detail}>{truncateDecimalString(percent,10)}%</Link>
            <ScoreCopy value={exactValue(target)} label={item.title}/>
          </td>
          <td className={styles.author}><Link prefetch={false} href={detail}>{current ? target.author : "Opening threshold"}</Link></td>
          <td className={styles.date}>{current ? <time dateTime={target.date}>{target.date}</time> : "Unclaimed"}</td>
          <td className={styles.evidence}>
            <Link prefetch={false} href={item.rules === item.board ? item.rules + "#rules" : item.rules}>Rules</Link>
            <a href={item.starter} download="Solution.lean">Starter</a>
            <Link prefetch={false} href={`/submit?track=${track}`}>Submit</Link>
          </td>
        </tr>;
      })}
      </tbody>
    </table>
    <nav className={styles.tools} aria-label="Research tools">
      <Link prefetch={false} href="/submissions">All records</Link>
      <Link prefetch={false} href="/proof-library">Proof library</Link>
      <Link prefetch={false} href="/submit/agent"><Terminal size={15}/>CLI &amp; agents</Link>
      <Link prefetch={false} href="/dashboard">My submissions</Link>
      <a href="/api/challenges">API <ArrowUpRight size={13}/></a>
      <a href={repositoryUrl}>GitHub <ArrowUpRight size={13}/></a>
    </nav>
    <Leaderboard records={history} heading="Distinct zeros on the critical line" />
    <details className={styles.more} id="history">
      <summary>Record history and charts</summary>
      <BoundChart records={history}/>
    </details>
    <details className={styles.more}>
      <summary>What does this bound measure?</summary>
      <p>For each interval (T, 2T] and (0, T], count distinct zeros on Re(s) = ½ and divide by the number of all nontrivial zeros with multiplicity. For every ε &gt; 0 the ratio must be at least κ − ε for all sufficiently large T.</p>
      <p>The verifier replays the compact RH proof on this board. A score of 100% would establish that almost all zeros are simple. The starting reference comes from <a href="https://www.anthropic.com/research/riemann-zeta">Anthropic’s Zeta23 formalization</a>.</p>
      <Link prefetch={false} href="/challenge">Scoring rules</Link> · <Link prefetch={false} href="/methodology">Verification method</Link> · <Link prefetch={false} href="/challenge#baseline">Why 67.25%?</Link>
    </details>
  </main>;
}
