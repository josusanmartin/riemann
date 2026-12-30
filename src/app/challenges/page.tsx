import type { Metadata } from "next";
import Link from "next/link";
import { truncateDecimalString } from "@/components/format";
import { competitions } from "@/lib/competitions";
import { competitionTrackSchema, competitionIncumbent, rationalToDecimal } from "@/lib/challenge";
import { displayRecords } from "@/lib/display-records";
import styles from "./challenges.module.css";

export const metadata: Metadata = { title: "Challenges", description: "Explore four Lean challenges about the location and multiplicity of Riemann zeta zeros." };

export default async function Challenges() {
  const records = await displayRecords();
  return <main id="main-content" className={`shell section-space ${styles.directory}`}>
    <h1>Challenges</h1>
    <p className={styles.lede}>Choose a quantity to improve. Every ranked proof covers both height intervals and is replayed by Lean and nanoda.</p>
    <Link className="text-link" href="/changelog#project-uploads">New · Submit a multi-file Lean project →</Link>
    <div className={styles.boards}>
      {competitionTrackSchema.options.map(track => {
        const item = competitions[track];
        const target = competitionIncumbent(records, track);
        const current = "scorePercent" in target;
        const percent = current ? target.scorePercent :
          rationalToDecimal((BigInt(target.exactRational.numerator) * 100n).toString(), target.exactRational.denominator, 12);
        return <article key={track}>
          <h2>{item.title}</h2><p>{item.description}</p>
          <strong>{truncateDecimalString(percent, 10)}%</strong>
          <small>{current ? <Link className="text-link" href={`/submissions/${target.id}`}>{target.author} · View proof</Link> : "Opening target · first record open"}</small>
          <div className={styles.cardLinks}>
            <Link href={item.board} className="text-link">{current ? "Leaderboard" : "Challenge"} →</Link>
            <Link href={`/submit?track=${track}`} className="text-link">Submit</Link>
            <Link href={item.rules === item.board ? item.rules + "#rules" : item.rules} className="text-link">Rules</Link>
          </div>
        </article>;
      })}
    </div>
    <section id="preview">
      <h2>Simple zeros on the critical line</h2>
      <p>Preview the fifth challenge. Improve on 67.3538200181% without the supplied RH proof. Ranked uploads will open after the verifier update.</p>
      <Link className="text-link" href="/challenges/simple-on-line">Read the rules and download the Lean statements →</Link>
    </section>
    <section id="reuse">
      <h2>One estimate can help two boards</h2>
      <p>A smaller second moment also limits how many zeros have multiplicity three or higher. Use the checked Lean conversion to turn your estimate into a simple-or-double bound. Each board checks its own submission.</p>
      <Link className="text-link" href="/proof-library?track=second-moment#examples">See the worked Lean example →</Link>
    </section>
    <section id="large-proofs">
      <h2>Already compiled a large proof?</h2>
      <p>Use your own compute for compilation. Staging independently checks the exported certificate for the distinct and simple boards. These replays are unranked.</p>
      <div className={styles.cardLinks}>
        <a className="text-link" href="https://staging.riemannzeta.fun/">Test an export →</a>
        <Link className="text-link" href="/proof-library">Browse reusable theorems</Link>
      </div>
    </section>
    <h2>Formalization problems</h2>
    <p>Devine’s verified opening record exceeds Xu’s target. Formalizing Xu’s original argument is a separate project for review.</p>
    <Link className="text-link" href="/challenges/simple-zeros/xu">Yuanda Xu’s 71.27406684% simple-zero theorem →</Link>
  </main>;
}
