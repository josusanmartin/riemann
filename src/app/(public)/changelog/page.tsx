import type { Metadata } from "next";
import Link from "next/link";
import { ArrowUpRight, Link2, ChevronRight } from "lucide-react";
import { repositoryUrl } from "@/lib/site";
import styles from "./changelog.module.css";

const description = "Updates to Lean submissions, verification and the Riemann zeta leaderboards.";
export const metadata: Metadata = {
  title: "Changelog", description,
  alternates: { canonical: "/changelog" },
  openGraph: { title: "Riemann zeta changelog", description, url: "/changelog" },
  twitter: { title: "Riemann zeta changelog", description },
};

// Add new releases first. Keep each fragment stable so old announcements still work.
const releases = [
  {
    id: "cloudflare-analytics", date: "2027-01-01", category: "Privacy",
    title: "Cloudflare Web Analytics on public pages",
    body: <p>Cloudflare replaces the two-second read counter. It measures visits, page views, referring sites and performance without analytics cookies. Account pages and proof uploads stay excluded.</p>,
    links: [["Data handling", "/privacy"]],
  },
  {
    id: "public-reads", date: "2027-01-01", category: "Privacy",
    title: "Count public page reads without tracking individuals",
    body: <p>We count visible public pages by section and broad traffic source. The counter skips private pages and uses no cookies or visitor IDs.</p>,
    links: [["How it works", "/privacy"]],
  },
  {
    id: "direct-xl", date: "2027-01-01", category: "Verification",
    title: "Proofs start on 32 GB workers",
    body: <p>All five boards start with a 28 GiB verifier cap on a 32 GB worker. Up to three boards can run at once. A job that reaches the cap ends without a second run. Earlier 16 GB reservations keep their original retry.</p>,
    links: [["Sandbox limits", "/challenge#sandbox"]],
  },
  {
    id: "quieter-status", date: "2027-01-01", category: "Website",
    title: "Fewer status requests and faster public pages",
    body: <p>Public leaderboards and proof pages are cached. After setup the site and updated CLI check progress once a minute. Hidden tabs pause requests and resume when visible. Verification continues on the server.</p>,
    links: [["Update the CLI", "/submit/agent"], ["My submissions", "/dashboard"]],
  },
  {
    id: "cubicle", date: "2026-12-30", category: "Verification",
    title: "Cubicle workers for all five boards",
    body: <p>Each submission runs on a fresh Cubicle VM. The six-hour limit, one larger memory retry, ranking rules and Lean and nanoda checks are unchanged.</p>,
    links: [["Sandbox limits", "/challenge#sandbox"], ["Data handling", "/privacy"]],
  },
  {
    id: "six-hour-limit", date: "2026-12-30", category: "Verification",
    title: "Six hours per verification attempt",
    body: <p>Source compilation, export and both kernel checks share six hours. Queue time is separate. This applies to newly admitted jobs on every board.</p>,
    links: [["Sandbox limits", "/challenge#sandbox"]],
  },
  {
    id: "library-search", date: "2026-12-30", category: "Proof library",
    title: "Search theorems and copy Lean imports",
    body: <p>Filter by board, expand a signature or search by module, author or score. Published source and pilot imports have separate sections.</p>,
    links: [["Open proof library", "/proof-library"]],
  },
  {
    id: "compact-records", date: "2026-12-30", category: "Website",
    title: "Compare current bounds on one page",
    body: <p>The homepage now lists every active board with its exact score to copy, contributor, rules and starter. Expand a method for details or open the record history for charts. The upload form now comes before the longer instructions.</p>,
    links: [["Current bounds", "/"], ["Record archive", "/submissions"]],
  },
  {
    id: "parallel-retries", date: "2026-12-30", category: "Verification",
    title: "Verify proofs on three boards at once",
    body: <p>A 32 GB memory retry can now run alongside two standard workers on other leaderboards. Each board still processes its proofs in order. If two proofs need more memory, the second keeps its place while it waits for the larger worker.</p>,
    links: [["Worker and queue limits", "/challenge#sandbox"]],
  },
  {
    id: "simple-on-line", date: "2026-12-30", category: "Challenges",
    title: "Compete on simple zeros on the line without RH",
    body: <p>The fifth challenge counts only simple zeros on the critical line. Explore the opening threshold, Yi Liu’s research target and a Lean example that turns a dyadic proof into a cumulative bound. Submit a file or ZIP, or use <code>--track simple-on-line</code> with the latest CLI.</p>,
    links: [["Read the challenge", "/challenges/simple-on-line"]],
  },
  {
    id: "public-names", date: "2026-12-29", category: "Attribution",
    title: "Edit your name on a published proof",
    body: <p>In My submissions, choose Edit name &amp; details. Save a name or pseudonym, or restore your GitHub handle. This leaves the original proof and score intact.</p>,
    links: [["My submissions", "/dashboard"], ["Privacy and attribution", "/privacy"]],
  },
  {
    id: "project-uploads", date: "2026-12-27", category: "Submissions",
    title: "Submit a multi-file Lean project",
    body: <p>Upload a ZIP with <code>Solution.lean</code> at the root. The limits are 1,000 files, 2 MB per file and 20 MB extracted. Check it with <code>riemann check-project Project.zip</code> before submitting. <a href={`${repositoryUrl}/actions/runs/52155951707`}>786-file test</a></p>,
    links: [["Get a starter ZIP", "/submit#projects"], ["CLI guide", "/submit/agent"], ["Upload limits", "/challenge#sandbox"]],
  },
  {
    id: "multiplicity", date: "2026-12-17", category: "Challenges",
    title: "Added simple-or-double and second-moment boards",
    body: <p>The simple-or-double board counts occurrences at zeros of multiplicity one or two. The second-moment board rewards smaller upper bounds on squared multiplicities. Its score is the reciprocal, so higher scores win on every board. A shared Lean example shows how one estimate can support both proofs.</p>,
    links: [["Simple or double", "/challenges/simple-or-double"], ["Second moment", "/challenges/second-moment"], ["Worked example", "/proof-library?track=second-moment#examples"]],
  },
  {
    id: "records", date: "2026-12-17", category: "Records",
    title: "Find a proof and copy its exact bound",
    body: <p>Search the archive by contributor, method, score or record ID. Copy the full fraction from a record or submission page, even when the displayed percentage is truncated. The CLI guide and recovery tools now follow your selected challenge.</p>,
    links: [["Search records", "/submissions"], ["My submissions", "/dashboard"]],
  },
  {
    id: "proof-exports", date: "2026-12-02", category: "Verification",
    title: "Check an exported proof in staging",
    body: <p>For distinct or simple zeros, you can build on your own machine and submit an exported certificate for independent replay. Staging is public and unranked. A passing export check verifies the certificate against a fixed benchmark.</p>,
    links: [["Proof export staging", "https://staging.riemannzeta.fun/"]],
  },
  {
    id: "proof-library", date: "2026-11-29", category: "Proof library",
    title: "Reuse lemmas and study accepted proofs",
    body: <p>The library lists the imports available to ranked submissions, with exact theorem statements and Lean examples. Published records appear automatically as source examples with their verification receipts.</p>,
    links: [["Browse the library", "/proof-library"], ["Catalog for agents", "/api/proof-library"]],
  },
  {
    id: "queue", date: "2026-11-28", category: "Queue",
    title: "Verify proofs on two boards in parallel",
    body: <p>Initially, two standard workers could run together and a 32 GB retry ran alone. See the <a href="#direct-xl">current limits</a>. If a record changes while you wait, your proof keeps its place if it still beats the new exact score.</p>,
    links: [["Queue rules", "/challenge#sandbox"]],
  },
  {
    id: "compact-replay", date: "2026-11-26", category: "Verification",
    title: "Replay the compact RH proof with new records",
    body: <p>The verifier links the compact proof of the Riemann hypothesis before checking the submitted theorem in Lean and nanoda. Earlier records keep the evidence and assumptions used when they were accepted.</p>,
    links: [["Verification method", "/methodology"]],
  },
  {
    id: "cli", date: "2026-11-25", category: "Tools",
    title: "Submit from a terminal or an agent",
    body: <p>The open-source CLI supports browser-approved login, local checks and private verification logs. Your submission history lets you check an interrupted run before uploading again.</p>,
    links: [["Set up the CLI", "/submit/agent"], ["Submission history", "/dashboard"]],
  },
] as const;

export default function Changelog() {
  return <main className={`shell ${styles.page}`} id="main-content">
    <header className={styles.intro}>
      <h1>Changelog</h1>
      <Link href="/submissions">Record archive <ArrowUpRight size={14}/></Link>
    </header>
    {releases.map(({ id, date, title, category, body, links }) => (
      <details key={id} className={styles.release}>
        <summary><time dateTime={date}>{date}</time><span>{category}</span><strong>{title}</strong><ChevronRight size={16}/></summary>
        <div className={styles.entry} id={id}>
          {body}
          <div className={styles.links}>
            {links.map(([label, url]) => url.startsWith("/") ?
              <Link key={url} href={url}>{label}</Link> :
              <a key={url} href={url}>{label} <ArrowUpRight aria-hidden="true" size={14} /></a>)}
            <a href={`#${id}`} aria-label={`Permalink to ${title}`}><Link2 size={15}/> Permalink</a>
          </div>
        </div>
      </details>
    ))}
  </main>;
}
