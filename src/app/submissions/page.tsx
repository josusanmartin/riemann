import { compactCertificateUrl } from "@/lib/compact-replay";
import type { Metadata } from "next";
import Link from "next/link";
import { ArrowRight, BadgeCheck, BookOpen, UploadCloud, UserCheck } from "lucide-react";
import { competitionTrackSchema } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { displayRecords } from "@/lib/display-records";
import { truncateDecimalString } from "@/components/format";

export const metadata: Metadata = {
  title: "Submissions",
  description:
    "Every accepted challenge record, newest first, with immutable proof evidence.",
};

type Filters = { q?: string; track?: string; page?: string };
const pageSize = 20;

function normalizeSearch(text: string) {
  return text.normalize("NFD").replace(/\p{M}/gu, "").toLowerCase();
}

export default async function SubmissionsIndexPage({ searchParams }: { searchParams: Promise<Filters> }) {
  const params = await searchParams;
  const query = typeof params.q === "string" ? params.q.trim().slice(0, 120) : "";
  const track = competitionTrackSchema.safeParse(params.track).data;
  const terms = normalizeSearch(query).split(/\s+/).map(term => term.replace(/^@|%$/g, ""));
  const matches = (await displayRecords()).filter(record => {
    if (track && track !== record.track) return false;
    const searchable = normalizeSearch([
      record.author, record.github, record.id, record.title, record.method,
      record.scorePercent, record.model, record.harness,
    ].join(" "));
    return terms.every(term => searchable.includes(term));
  }).reverse();
  const pages = Math.max(1, Math.ceil(matches.length / pageSize));
  const page = Math.min(pages, Math.max(1, Number.parseInt(params.page ?? "", 10) || 1));
  const offset = (page - 1) * pageSize;
  const records = matches.slice(offset, offset + pageSize);
  function pageLink(number: number) {
    const search = new URLSearchParams({ page: String(number) });
    if (query) search.set("q", query);
    if (track) search.set("track", track);
    return `/submissions?${search}#results`;
  }

  return (
    <main id="main-content">
      <section className="shell section-space submissions-index">
        <span className="eyebrow">Record ledger</span>
        <h1>Record archive</h1>
        <p className="submissions-lede">Browse all leaderboards, newest first. Open a record for its exact bound and evidence.</p>
        <form className="archive-search" method="get" action="/submissions#results" role="search">
          <label>Search records
            <input key={query} type="search" name="q" placeholder="Author, method, score or ID" defaultValue={query} maxLength={120} />
          </label>
          <label>Challenge
            <select key={track ?? "all"} name="track" defaultValue={track ?? ""}>
              <option value="">All challenges</option>
              {competitionTrackSchema.options.map(key => <option value={key} key={key}>{competitions[key].shortTitle}</option>)}
            </select>
          </label>
          <button className="button button-dark" type="submit">Search</button>
          {(query || track) && <Link prefetch={false} className="text-link" href="/submissions">Clear filters</Link>}
        </form>
        <p id="results">{matches.length
          ? `Showing ${offset + 1}–${offset + records.length} of ${matches.length}`
          : "No matching records. Try a shorter search or clear the filters."}</p>
        <ol className="submissions-list" start={offset + 1}>
          {records.map((record) => (
            <li key={record.id}>
              <Link prefetch={false} href={`/submissions/${record.id}`} className="submissions-item">
                <span className="submissions-year">{record.date.slice(0, 4)}</span>
                <span className="submissions-main">
                  <strong>{record.formalVerification ? record.author : record.title}</strong>
                  <small>{competitions[competitionTrackSchema.parse(record.track)].shortTitle} · {record.formalVerification ? "" : record.author + " · "}{record.method}</small>
                </span>
                <span className="submissions-score">
                  {truncateDecimalString(record.scorePercent, record.formalVerification ? 10 : 4)}%
                </span>
                <span className="submissions-badges">
                  <span className={record.formalVerification ? "submissions-badge verified" : "submissions-badge"}>
                    {record.formalVerification ? <BadgeCheck size={15} /> : <BookOpen size={15} />}
                    {compactCertificateUrl(record) ? "Kernel · RH replayed" : record.rhFoundationCommit ? "Kernel · RH foundation" : record.formalVerification ? "Kernel" : "Paper"}
                  </span>
                  {record.independentReview && (
                    <span className="submissions-badge expert"><UserCheck size={15} /> Expert</span>
                  )}
                </span>
              </Link>
            </li>
          ))}
        </ol>
        {pages > 1 && <nav aria-label="Record pages" className="archive-pages">
          {page > 1 && <Link prefetch={false} href={pageLink(page - 1)} className="text-link">← Newer</Link>}
          <span>Page {page} of {pages}</span>
          {page < pages && <Link prefetch={false} href={pageLink(page + 1)} className="text-link">Older →</Link>}
        </nav>}
        <div className="submissions-open">
          <UploadCloud size={20} />
          <p>
            <strong>Working on a candidate?</strong> Upload a Lean file or project ZIP directly from the submission form.
          </p>
          <Link prefetch={false} className="button button-dark" href={track ? `/submit?track=${track}` : "/challenges"}>
            {track ? "Submit a proof" : "Choose a challenge"} <ArrowRight size={15} />
          </Link>
        </div>
      </section>
    </main>
  );
}
