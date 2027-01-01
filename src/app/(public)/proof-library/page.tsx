import type { Metadata } from "next";
import Link from "next/link";
import { ChevronRight, Download, Search } from "lucide-react";
import { boardIds, competitionTrackSchema } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { displayRecords } from "@/lib/display-records";
import { acceptedProofExamples } from "@/lib/accepted-proof-examples";
import { truncateDecimalString } from "@/components/format";
import { proofLibrary } from "@/lib/proof-library";
import { CopySnippet } from "./copy-snippet";
import styles from "./library.module.css";

export const metadata: Metadata = { title: "Proof library", description: "Search Lean imports, theorem signatures, worked examples and published proof sources." };

type Entry = ReturnType<typeof proofLibrary>["entries"][number];
function Module({ entry, expanded }: { entry: Entry; expanded?: boolean }) {
  const line = `import ${entry.module}`;
  return <article className={styles.module}>
    <details open={expanded}>
      <summary>
        <ChevronRight size={15}/><code>{line}</code>
        <span>{entry.title}</span><small>{entry.theorems.length} {entry.theorems.length === 1 ? "theorem" : "theorems"}</small>
      </summary>
      <div className={styles.contents}>
        <p>{entry.description}</p>
        {entry.theorems.map(t => <div key={t.name} className={styles.theorem}>
          <div><code>#check {t.name}</code><CopySnippet text={`#check ${t.name}`} label="Copy check"/></div>
          <code>{t.statement}</code>
        </div>)}
        <p>{entry.attribution} · {entry.license} · <a href={entry.sourceUrl}>Pinned source</a>
          {entry.implementationUrl && <> · <a href={entry.implementationUrl}>Verifier wrapper</a></>}
          {entry.exampleUrl && <> · <a href={entry.exampleUrl}>Follow-on file</a></>}
          {entry.recordUrl && <> · <a href={entry.recordUrl}>Original record</a></>}
          {entry.pilotUrl && <> · <a href={entry.pilotUrl}>Pilot replay</a></>}
        </p>
      </div>
    </details>
    <CopySnippet text={line} label="Copy import"/>
  </article>;
}

type Filters = { track?: string; q?: string; page?: string };
const normalize = (s: string) => s.normalize("NFKD").replace(/\p{M}/gu,"").toLowerCase();
export default async function Library({ searchParams }: { searchParams: Promise<Filters> }) {
  const params = await searchParams;
  const track = competitionTrackSchema.safeParse(params.track).data;
  const q = typeof params.q === "string" ? params.q.trim().slice(0,120) : "";
  const terms = normalize(q).split(/\s+/).map(term => term.replace(/^@|%$/g, ""));
  function matches(...parts: string[]) {
    const s = normalize(parts.join(" "));
    return terms.every(t => s.includes(t));
  }
  function url(board?: string, page = 1, query = q) {
    const qs = new URLSearchParams();
    if (board) qs.set("track",board);
    if (query) qs.set("q",query);
    if (page > 1) qs.set("page", String(page));
    return "/proof-library" + (qs.size ? "?" + qs : "");
  }
  const catalog = proofLibrary("ranked",track);
  const modules = catalog.entries.filter(entry => matches(entry.module,entry.title,entry.description,
    ...entry.theorems.map(t => t.name+" "+t.statement)));
  const examples = catalog.entries.flatMap(entry => entry.examples ?? []).filter(e => matches(e.title,e.description,e.url));
  const sources = acceptedProofExamples(await displayRecords()).filter(e =>
    (!track || e.track === track) && matches(e.author,e.id,e.method,e.scorePercent,e.track,e.proofUrl));
  const size = 10;
  const pages = Math.max(1, Math.ceil(sources.length/size));
  const page = Math.max(1,Math.min(pages,parseInt(params.page ?? "",10)||1));
  const pilot = track ? [] : proofLibrary("pilot").entries.filter(e => matches(e.module,e.title,e.description,e.attribution,...e.theorems.map(t=>t.name)));
  const empty = !(modules.length || examples.length || sources.length || pilot.length);
  return <main className={`shell ${styles.page}`} id="main-content">
    <header className={styles.head}>
      <h1>Proof library</h1>
      <form method="get" action="/proof-library" role="search">
        {track && <input type="hidden" name="track" value={track}/>}
        <input key={q} aria-label="Search proof library" type="search" defaultValue={q} name="q" maxLength={120} placeholder="Theorem, module, author or score"/>
        <button aria-label="Search"><Search size={16}/></button>
      </form>
    </header>
    <nav className={styles.filters} aria-label="Filter library by challenge">
      <Link prefetch={false} aria-current={!track ? "page" : undefined} href={url()}>All boards</Link>
      {boardIds.map(id => <Link prefetch={false} key={id} href={url(id)} aria-current={id===track ? "page" : undefined}>{competitions[id].shortTitle}</Link>)}
    </nav>
    {empty ? <p>No matches. <Link prefetch={false} href="/proof-library">Reset all filters</Link></p> : <>
    <nav className={styles.jump} aria-label="Library sections">
      <a href="#imports">Imports ({modules.length})</a>
      <a href="#examples">Examples ({examples.length})</a>
      <a href="#accepted">Proofs ({sources.length})</a>
      {pilot.length>0 && <a href="#pilot">Pilot</a>}
      {q && <Link prefetch={false} href={url(track,1,"")}>Clear search</Link>}
    </nav>
    <section id="imports">
      <div className={styles.head}><h2>Ranked imports</h2><a href={track ? `/api/proof-library?track=${track}` : "/api/proof-library"}>Catalog JSON</a></div>
      <p>Copy an import into your starter. Expand a module for exact signatures and <code>#check</code> commands.</p>
      {modules.map(entry => <Module key={entry.module} entry={entry} expanded={Boolean(q)} />)}
      {!modules.length && <p>No matching imports.</p>}
    </section>
    <section id="examples">
      <h2>Worked examples</h2>
      {examples.map(e => <details className={styles.example} key={e.url}>
        <summary><ChevronRight size={15}/><span>{e.title}</span>
          <a href={e.url} download><Download size={14}/>{e.url.split("/").at(-1)}</a></summary>
        <p>{e.description}</p>
      </details>)}
      {!examples.length && <p>No matching examples.</p>}
    </section>
    <section id="accepted">
      <div className={styles.head}><h2>Published proofs</h2><a href={catalog.acceptedExamplesUrl}>All sources JSON</a></div>
      <p>Adapt these files and credit their authors. Only ranked imports above are available as compiled modules.</p>
      {sources.slice((page-1)*size,page*size).map(e => <article className={styles.source} key={e.id}>
        <Link prefetch={false} href={`/submissions/${e.id}`}>{truncateDecimalString(e.scorePercent,10)}%</Link>
        <span>{competitions[competitionTrackSchema.parse(e.track)].shortTitle}</span>
        <Link prefetch={false} href={`/submissions/${e.id}`}>{e.author}</Link>
        <details><summary><ChevronRight size={14}/><span>{e.method}</span></summary><code>{e.id}</code></details>
        <div><a href={e.proofUrl}>{e.proofUrl.endsWith(".zip") ? "ZIP" : "Lean"}</a><a href={e.receiptUrl}>Receipt</a></div>
      </article>)}
      {!sources.length && <p>No matching published proofs.</p>}
      {pages>1 && <nav className={styles.jump} aria-label="Proof pages">
        {page>1 && <Link prefetch={false} href={url(track,page-1)+"#accepted"}>← Newer</Link>}
        Page {page} of {pages}
        {page<pages && <Link prefetch={false} href={url(track,page+1)+"#accepted"}>Older →</Link>}
      </nav>}
    </section>
    {pilot.length>0 && <section id="pilot">
      <h2>Pilot only</h2>
      <p>These modules require the pilot environment. Ranked submissions cannot import them.</p>
      {pilot.map(entry => <Module key={entry.module} entry={entry}/>)}
    </section>}
    </>}
    <details className={styles.policy}>
      <summary><ChevronRight size={15}/>Runtime and release policy</summary>
      <p><code>{catalog.leanToolchain}</code> · <code>{catalog.runtimeRelease}</code></p>
      <p>Lean and nanoda replay the dependencies of each result. A ranked proof must improve the exact bound in both windows. Before releasing an import, maintainers pin its source, check its signatures and replay a follow-on proof in the released environment.</p>
      <p>In the pilot, importing Kristian’s 85.669% proof reduced follow-on compilation from 16 minutes to 2.7 seconds on a 32 GB worker. Kernel replay was still required. <Link prefetch={false} href="/methodology">Verification policy</Link></p>
    </details>
  </main>;
}
