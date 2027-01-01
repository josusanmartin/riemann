import Link from "next/link";
import { ArrowUpRight, ChevronRight } from "lucide-react";
import { compactCertificateUrl } from "@/lib/compact-replay";
import type { RecordEntry } from "@/lib/challenge";
import { formatRecordTime, recordVerifiedAt } from "@/lib/record-times";
import { truncateDecimalString } from "./format";
import { ScoreCopy } from "./score-copy";
import styles from "./ledger.module.css";

export function exactValue(record: Pick<RecordEntry,"exactRational" | "exactExpression">) {
  const q = record.exactRational;
  return q ? `${q.numerator}/${q.denominator}` : record.exactExpression;
}

export function Leaderboard({ records, heading = "Latest records" }: { records: RecordEntry[]; heading?: string }) {
  const verified = records.filter(record => record.status === "kernel-verified");
  const ranked = verified.slice(-10).reverse();
  const archiveUrl = `/submissions?track=${ranked[0]?.track ?? "critical-line"}`;
  return <section className={styles.history} id="leaderboard" aria-labelledby="leaderboard-title">
    <div className={styles.bar}>
      <h2 id="leaderboard-title">{heading}</h2>
      <Link prefetch={false} href={archiveUrl}>Search archive <ArrowUpRight size={14}/></Link>
    </div>
    <table className={styles.rows} aria-label="Recent verified records">
      <thead><tr><th>Rank</th><th>Bound</th><th>Contributor</th><th>Method</th><th>Verified (UTC)</th><th>Evidence</th></tr></thead>
      <tbody>{ranked.map((r,i) => {
        const at = recordVerifiedAt(r);
        const cert = compactCertificateUrl(r);
        const detail = `/submissions/${r.id}`;
        return <tr key={r.id}>
          <td className={styles.rank}>{i+1}</td>
          <td className={styles.value}>
            <Link prefetch={false} href={detail}>{truncateDecimalString(r.scorePercent,10)}%</Link>
            <ScoreCopy value={exactValue(r)} label={r.id}/>
          </td>
          <td className={styles.author}><Link prefetch={false} href={detail}>{r.author}</Link></td>
          <td className={styles.method}>
            <details>
              <summary><ChevronRight size={14}/><span>{r.method}</span></summary>
              <div>{[r.model,r.harness].filter(Boolean).join(" · ")}</div>
              <code>{exactValue(r)}</code>
              <Link prefetch={false} href={detail}>Record details</Link>
              {r.independentReview && <> · <a href={r.independentReview.url}>Expert review</a></>}
            </details>
          </td>
          <td className={styles.date}><time dateTime={at ?? r.date} title={formatRecordTime(r,at)}>{at ? at.slice(0,16).replace("T"," ") : r.date}</time></td>
          <td className={styles.evidence}>
            <a href={r.proofUrl ?? r.sourceUrl}>Source</a>
            <a href={cert ?? detail} title={cert ? "Lean and nanoda with compact RH replay" : "Verification details"}>{cert ? "Receipt" : "Details"}</a>
          </td>
        </tr>;
      })}</tbody>
    </table>
    <div className={styles.meta}>Latest {ranked.length} of {verified.length} verified records. Percentages are truncated. Select a bound for its exact value.</div>
  </section>;
}
