import type { Metadata } from "next";
import Link from "next/link";
import styles from "../challenges/challenges.module.css";

const stagingRepo = "https://github.com/josusanmartin/riemann-proof-staging";

export const metadata: Metadata = {
  title: "Proof export staging",
  description: "Test a participant-built Lean certificate for either zero-counting challenge.",
  alternates: { canonical: "/staging" },
};

export default function ProofExportStaging() {
  return <main id="main-content" className={`shell section-space ${styles.directory}`}>
    <Link className="text-link" href="/challenges">← Challenges</Link>
    <h1>Proof export staging</h1>
    <p className={styles.lede}>Compile on your own machine, then submit one certificate per track for independent verification. Staging runs are unranked.</p>
    <div className={styles.actions}>
      <a className="button button-dark" href={`${stagingRepo}/issues/new?template=export.yml`}>Submit an export on GitHub</a>
      <a className="text-link" href={`${stagingRepo}#prepare-one-track`}>Export instructions</a>
    </div>
    <section><h2>What to submit</h2>
      <p>Include your track, exact score fraction, source commit, and a public release link to the compressed proof export with its SHA-256. The intake form is public. If you have private files or a larger export, send the sizes to the maintainer before sharing the files.</p>
    </section>
    <section><h2>What we verify</h2>
      <p>A separate worker generates the expected theorem statements for your fraction and both height intervals. It checks the statements and allowed axioms, then runs nanoda and Lean on the exported proof. A maintainer starts each replay.</p>
      <p>The pilot accepts exports under 2 GiB compressed and under 8 GiB expanded. Each replay has 13 GiB of checker memory and a five-hour time limit.</p>
      <div className={styles.cardLinks}>
        <a className="text-link" href={`${stagingRepo}/actions/workflows/replay.yml`}>Staging replays</a>
        <a className="text-link" href={`${stagingRepo}/actions/workflows/archive.yml`}>Historical proof tests</a>
      </div>
    </section>
  </main>;
}
