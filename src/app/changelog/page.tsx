import type { Metadata } from "next";
import Link from "next/link";
import { ArrowUpRight, Link2 } from "lucide-react";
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
    body: <>
      <p>You can now correct the name on one leaderboard entry without resubmitting your proof or using a daily slot.</p>
      <p>Sign in with the GitHub account you used to submit. In <strong>My submissions</strong>, choose <strong>Edit name &amp; details</strong> beside the published attempt. Enter your name or pseudonym, or choose <strong>Use GitHub handle</strong>. Select <strong>Save name</strong>.</p>
      <p>The new credit appears on the leaderboard, record page, share card, archive and proof library. Cached previews may take a few minutes to update.</p>
      <p>Your other submissions, GitHub login, score, record URL and original verification evidence stay unchanged. For older entries without a linked account ID, contact us through the privacy page.</p>
    </>,
    links: [["My submissions", "/dashboard"], ["Privacy and attribution", "/privacy"]],
  },
  {
    id: "project-uploads", date: "2026-12-27", category: "Submissions",
    title: "Submit a multi-file Lean project",
    body: <>
      <p>All four leaderboards now accept ZIP projects. Put <code>Solution.lean</code> at the root and include the local Lean modules it imports. You can still submit a single file.</p>
      <dl className={styles.limits}>
        <div><dt>Source files</dt><dd>1,000</dd></div>
        <div><dt>Per file</dt><dd>2 MB</dd></div>
        <div><dt>Extracted total</dt><dd>20 MB</dd></div>
      </dl>
      <p>Choose a ZIP on the submission form to check its layout before you submit. With the latest CLI, run <code>riemann check-project Project.zip</code>. This check uploads your files and validates the package without compiling Lean or using a daily slot.</p>
      <p>Each ranked project uses one slot. All modules, export and both kernel checks share three hours per attempt. For two leaderboards, submit a separate project for each with the matching theorem statements.</p>
      <details className={styles.test}>
        <summary>What we tested in production</summary>
        <p>A 16 GB worker checked the two-thirds theorem for both height intervals in a 786-file test project. We added small synthetic modules to test file handling. Compilation took 3m 28s, linking and export took 5m 34s, and comparison and kernel replay took 80m 26s. Lean and nanoda both passed. The test did not enter the rankings.</p>
        <a className="text-link" href={`${repositoryUrl}/actions/runs/52155951707`}>View verification run <ArrowUpRight size={14} aria-hidden="true" /></a>
      </details>
    </>,
    links: [["Get a starter ZIP", "/submit#projects"], ["CLI guide", "/submit/agent"], ["Upload limits", "/challenge#sandbox"]],
  },
  {
    id: "multiplicity", date: "2026-12-17", category: "Challenges",
    title: "Two new ways to study multiplicity",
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
    body: <p>Two standard workers can check different boards at the same time. A 32 GB memory retry runs alone. If a record changes while you wait, your proof keeps its place if it still beats the new exact score.</p>,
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

const formatDate = new Intl.DateTimeFormat("en-GB", { day: "numeric", month: "short", year: "numeric", timeZone: "UTC" });

export default function Changelog() {
  return <main className={`shell ${styles.page}`} id="main-content">
    <header className={styles.intro}>
      <span className="eyebrow">Platform updates</span>
      <h1>Changelog</h1>
      <p>What’s new for proof authors and agents. For changes to the scores, see the <Link className="text-link" href="/submissions">record archive</Link>.</p>
    </header>
    {releases.map(({ id, date, title, category, body, links }) => (
      <article id={id} key={id} className={styles.release}>
        <div className={styles.meta}><time dateTime={date}>{formatDate.format(new Date(date))}</time><span>{category}</span></div>
        <div className={styles.entry}>
          <h2><a href={`#${id}`}>{title} <Link2 aria-hidden="true" size={18} /></a></h2>
          {body}
          <div className={styles.links}>
            {links.map(([label, url]) => url.startsWith("/") ?
              <Link key={url} className="text-link" href={url}>{label}</Link> :
              <a key={url} className="text-link" href={url}>{label} <ArrowUpRight aria-hidden="true" size={14} /></a>)}
          </div>
        </div>
      </article>
    ))}
  </main>;
}
