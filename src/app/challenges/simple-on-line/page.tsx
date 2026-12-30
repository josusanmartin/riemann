import Link from "next/link";
import { SimpleOnLineNotes } from "../simple-on-line-notes";
import styles from "../challenges.module.css";

export const metadata = { title: "Simple zeros on the critical line without RH" };

export default function Preview() {
  return <main id="main-content" className={`shell section-space ${styles.directory}`}>
    <Link href="/challenges" className="text-link">← All challenges</Link>
    <h1>Simple zeros on the critical line</h1>
    <p className={styles.lede}>How many zeros can you prove are both simple and on the line without using the supplied RH proof?</p>
    <aside className="current-record-chip" aria-label="Opening threshold">
      <span>Opening threshold</span><strong>67.3538200181%</strong><span>1669159/2478195</span>
    </aside>
    <p><strong>Preview · Ranked uploads are closed.</strong> You can start formalizing now. Uploads will open once the new verifier is released. The existing Simple zeros board counts simple zeros everywhere.</p>
    <a className="button button-dark" href="/previews/SimpleOnLine.lean" download>Download Lean statements</a>
    <section id="rules">
      <h2>What to prove</h2>
      <p>For every positive ε and sufficiently large T, prove that at least a fraction κ − ε of all nontrivial zeros counted with multiplicity are simple and on the critical line. Cover both (T, 2T] and (0, T]. Lean and nanoda must accept the proof.</p>
      <SimpleOnLineNotes />
    </section>
  </main>;
}
