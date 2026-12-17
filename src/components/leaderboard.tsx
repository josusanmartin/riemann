import { compactCertificateUrl } from "@/lib/compact-replay";
import Link from "next/link";
import { ArrowUpRight, BadgeCheck, BookOpen, UserCheck } from "lucide-react";
import type { RecordEntry } from "@/lib/challenge";
import { truncateDecimalString } from "@/components/format";
import { formatRecordTime, recordVerifiedAt } from "@/lib/record-times";

export function Leaderboard({ records }: { records: RecordEntry[] }) {
  const ranked = records.slice(-10).reverse();
  const archiveUrl = `/submissions?track=${ranked[0]?.track ?? "critical-line"}`;
  return (
    <section className="leaderboard-card" id="leaderboard" aria-labelledby="leaderboard-title">
      <div className="section-heading leaderboard-heading">
        <div>
          <span className="eyebrow">Verified lower bounds</span>
          <h2 id="leaderboard-title">Latest records</h2>
        </div>
        <Link className="text-link" href={archiveUrl}>Search all {records.length} records →</Link>
      </div>
      <p className="table-scroll-hint" aria-hidden="true">Swipe sideways for method and evidence →</p>
      <div className="table-scroll" role="region" aria-label="Recent records and evidence" tabIndex={0}>
        <table>
          <thead>
            <tr><th>Rank</th><th>Bound</th><th>Result</th><th>Method</th><th>Evidence</th></tr>
          </thead>
          <tbody>
            {ranked.map((record, index) => {
              const verifiedAt = recordVerifiedAt(record);
              return (
                <tr key={record.id} className={index === 0 ? "current-row" : undefined}>
                  <td><span className="rank">{String(index + 1).padStart(2, "0")}</span></td>
                  <td>
                    <Link href={`/submissions/${record.id}`} className="score-cell">
                      <strong>{truncateDecimalString(record.scorePercent, 10)}%</strong>
                      {index === 0 && <span className="record-chip">Current</span>}
                    </Link>
                  </td>
                  <td>
                    <strong>{record.author}</strong>
                    <small>
                      <time dateTime={verifiedAt ?? record.date}>
                        {formatRecordTime(record, verifiedAt)}
                      </time>
                    </small>
                  </td>
                  <td>
                    <span className="method-cell">
                      {record.method}
                      {(record.model || record.harness) && (
                        <small className="method-attribution">
                          {[record.model, record.harness].filter(Boolean).join(" · ")}
                        </small>
                      )}
                    </span>
                  </td>
                  <td>
                    <div className="evidence-links">
                      <a className="evidence-link" href={compactCertificateUrl(record) ?? record.proofUrl ?? record.sourceUrl} target="_blank" rel="noreferrer">
                        {record.formalVerification ? <BadgeCheck size={17} /> : <BookOpen size={17} />}
                        {compactCertificateUrl(record) ? "Kernel · RH replayed" : record.rhFoundationCommit ? "Kernel · RH foundation" : record.formalVerification ? "Kernel" : "Paper"}
                        <ArrowUpRight size={13} />
                      </a>
                      {record.independentReview && (
                        <a className="evidence-link expert" href={record.independentReview.url} target="_blank" rel="noreferrer">
                          <UserCheck size={17} /> Expert <ArrowUpRight size={13} />
                        </a>
                      )}
                    </div>
                  </td>
                </tr>
              );
            })}
          </tbody>
        </table>
      </div>
      {records.length > ranked.length && (
        <div className="ledger-more"><Link className="text-link" href={archiveUrl}>View earlier records →</Link></div>
      )}
    </section>
  );
}
