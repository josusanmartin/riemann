import type { Metadata } from "next";
import Link from "next/link";
import {
  ArrowRight,
  Box,
  CheckCircle2,
  FileSearch,
  UploadCloud,
  KeyRound,
  Network,
  ShieldCheck,
} from "lucide-react";
import { CodeBlock } from "@/components/code-block";
import { VerificationPipeline } from "@/components/verification-pipeline";
import { compactReplay } from "@/lib/compact-replay";
import { contract } from "@/lib/records";

export const metadata: Metadata = {
  title: "Verification methodology",
  description:
    "How untrusted Lean code is isolated, how statements are compared, how two kernels replay the proof, and how records are promoted.",
};

const command = `# In a fresh Linux x86-64 VM with Node 22 and systemd
npm ci
bash boat/compact/install-toolchain.sh /opt/riemann-lean
bash boat/compact/install-runtime.sh /opt/riemann-runtime "$PWD/challenge/compact-runtime.json"
sudo useradd --create-home --shell /usr/sbin/nologin proofcheck
sudo useradd --create-home --shell /usr/sbin/nologin referee
python3 boat/compact/records-at-admission.py <id> /opt/incumbent.json
RIEMANN_RECORDS_PATH=/opt/incumbent.json bash boat/compact/prepare-job.sh submissions/<id> /opt/prepared
sudo bash boat/compact/run-job.sh /opt/prepared /opt/riemann-runtime /opt/riemann-lean 12G /opt/replay.json`;

export default function MethodologyPage() {
  return (
    <main id="main-content">
      <section className="inner-hero methodology-hero shell-wrap">
        <div className="shell inner-hero-grid">
          <div>
            <span className="eyebrow">Verification methodology</span>
            <h1>How submissions are verified.</h1>
            <p>
              Acceptance is a deterministic formal check, so the process runs
              without any human judgment of the argument itself.
            </p>
          </div>
          <div className="trust-seal" aria-label="Verification guarantees">
            <ShieldCheck size={38} />
            <strong>Kernel verified</strong>
            <span>Exact statement · permitted axioms · isolated replay</span>
          </div>
        </div>
      </section>

      <section className="dark-section methodology-pipeline">
        <div className="shell"><VerificationPipeline /></div>
      </section>

      <section className="shell section-space">
        <div className="section-heading split-heading">
          <div><span className="eyebrow">Separation of duties</span><h2>Verification and publication use separate trust domains</h2></div>
          <p>Untrusted Lean and the credentialed publisher are separated so proof code can never read or use a write credential.</p>
        </div>
        <div className="trust-grid">
          <article><UploadCloud size={23} /><h3>Candidate sandbox</h3><p>Checks a server-generated manifest and the submitted Lean file or ZIP project in an isolated, network-restricted verifier environment with no application credentials. Queue admission separately seals the exact source in the maintainer archive.</p><span className="permission-chip">no secrets</span></article>
          <article><FileSearch size={23} /><h3>Comparator</h3><p>Reconstructs trusted declarations and rejects any proof whose statements differ, even if the names match.</p><span className="permission-chip">no secrets</span></article>
          <article><KeyRound size={23} /><h3>Publisher</h3><p>Rehashes the sandbox source and attestation, then atomically publishes accepted evidence and updates the ledger without a pull request.</p><span className="permission-chip">write after pass</span></article>
        </div>
      </section>

      <section className="shell methodology-detail">
        <article className="prose-section">
          <span className="eyebrow">Two independent kernels</span>
          <h2>Independent replay narrows the trusted computing base.</h2>
          <p>
            Lean elaborates source code into a compact proof object, which the Lean
            kernel checks first. Comparator then exports that object, and nanoda, a
            separate small implementation, checks it again. A bug in one checker is
            not enough to advance the record.
          </p>
          <div className="kernel-diagram" aria-label="Proof verification flow">
            <span>Lean source</span><ArrowRight size={16} /><span>Lean kernel</span><ArrowRight size={16} /><span>export</span><ArrowRight size={16} /><span>nanoda</span>
          </div>
        </article>
        <article className="axiom-card">
          <span className="eyebrow">Permitted axioms</span>
          <h3>The permitted axioms</h3>
          <ul>
            {contract.permittedAxioms.map((axiom) => <li key={axiom}><CheckCircle2 size={16} /><code>{axiom}</code></li>)}
          </ul>
          <p>The <Link className="text-link" href="/challenges/simple-on-line">simple zeros on the line challenge</Link> omits the RH interface and proof. Both kernels check the three candidate theorems with only the standard axioms.</p>
          <p>On the other boards, Lean {contract.trustedUpstream.leanToolchain.split(":v")[1]} submissions can import <code>Main</code> to use <code>riemannHypothesis</code>. Before either kernel replays the submission, the worker links that declaration to the compact proof of RH. Comparator checks the RH statement, the strict improvement and both interval bounds. Every dependency of those theorems must satisfy the three-axiom policy.</p>
          <p><a className="text-link" href={contract.trustedUpstream.rh.verificationUrl}>Independent verification of the RH release</a></p>
          <p><a className="text-link" href={`https://github.com/${contract.trustedUpstream.rh.repository}/tree/${contract.trustedUpstream.rh.commit}`}>Pinned release</a> · Reference export SHA-256 <code style={{ overflowWrap: "anywhere" }}>{contract.trustedUpstream.rh.referenceExportSha256}</code></p>
          <p>The <Link href={`/submissions/${compactReplay.recordId}`}>85.4225% record</Link> also has a separate Lean 4.35 certificate. Lean and nanoda checked both bounds with the compact RH proof included, using only <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code>.</p>
        </article>
      </section>

      <section className="isolation-section">
        <div className="shell isolation-grid">
          <div>
            <span className="eyebrow">Untrusted-code model</span>
            <h2>Elaborating a Lean proof runs code, so the verifier treats every submission as untrusted.</h2>
            <p>Formal correctness does not imply the code is safe to run, so resource limits and filesystem isolation protect the runner while the kernels protect the theorem.</p>
          </div>
          <div className="isolation-list">
            <div><Network size={20} /><span><strong>No outbound network</strong><small>Dependencies are pinned into the template before untrusted code runs, and a live probe must confirm that egress is disabled.</small></span></div>
            <div><KeyRound size={20} /><span><strong>Credentials absent</strong><small>The verifier cannot publish, push, or read application secrets.</small></span></div>
            <div><Box size={20} /><span><strong>Resources bounded</strong><small>CPU time, memory, processes, and writable paths are restricted.</small></span></div>
          </div>
        </div>
      </section>

      <section className="shell section-space local-check">
        <div>
          <span className="eyebrow">Reproduce the check</span>
          <h2>Run the verifier yourself.</h2>
          <p>The tool installer checks out every verifier component at the commit recorded in the challenge contract.</p>
          <Link className="text-link" href="/submit">Prepare your submission <ArrowRight size={16} /></Link>
        </div>
        <CodeBlock label="Linux verifier runner">{command}</CodeBlock>
      </section>
    </main>
  );
}
