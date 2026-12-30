import Link from "next/link";
import { ArrowUpRight, Search, Terminal } from "lucide-react";
import { BoundChart } from "@/components/bound-chart";
import { Leaderboard, exactValue } from "@/components/leaderboard";
import { ScoreCopy } from "@/components/score-copy";
import { boardIds, competitionIncumbent, rationalToDecimal } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { displayRecords } from "@/lib/display-records";
import { truncateDecimalString } from "@/components/format";
import { repositoryUrl } from "@/lib/site";
import styles from "@/components/ledger.module.css";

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
          <th scope="row"><Link href={item.board}>{item.title}</Link></th>
          <td className={styles.value}>
            <Link href={detail}>{truncateDecimalString(percent,10)}%</Link>
            <ScoreCopy value={exactValue(target)} label={item.title}/>
          </td>
          <td className={styles.author}><Link href={detail}>{current ? target.author : "Opening threshold"}</Link></td>
          <td className={styles.date}>{current ? <time dateTime={target.date}>{target.date}</time> : "Unclaimed"}</td>
          <td className={styles.evidence}>
            <Link href={item.rules === item.board ? item.rules + "#rules" : item.rules}>Rules</Link>
            <a href={item.starter} download="Solution.lean">Starter</a>
            <Link href={`/submit?track=${track}`}>Submit</Link>
          </td>
        </tr>;
      })}
        <tr>
          <th scope="row"><Link href="/challenges/simple-on-line">Simple zeros on the critical line · no RH</Link></th>
          <td className={styles.value}>
            <Link href="/challenges/simple-on-line">67.3538200181%</Link>
            <ScoreCopy value="1669159/2478195" label="Simple zeros on the critical line"/>
          </td>
          <td className={styles.author}>Opening threshold</td>
          <td className={styles.date}>Unclaimed</td>
          <td className={styles.evidence}>
            <Link href="/challenges/simple-on-line#rules">Rules</Link>
            <a href="/previews/SimpleOnLine.lean" download>Starter</a>
            <Link href="/challenges/simple-on-line">Preview</Link>
          </td>
        </tr>
      </tbody>
    </table>
    <nav className={styles.tools} aria-label="Research tools">
      <Link href="/submissions">All records</Link>
      <Link href="/proof-library">Proof library</Link>
      <Link href="/submit/agent"><Terminal size={15}/>CLI &amp; agents</Link>
      <Link href="/dashboard">My submissions</Link>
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
      <Link href="/challenge">Scoring rules</Link> · <Link href="/methodology">Verification method</Link> · <Link href="/challenge#baseline">Why 67.25%?</Link>
    </details>
  </main>;
}
