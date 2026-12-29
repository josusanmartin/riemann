import { ExactBound } from "@/components/exact-bound";
import { ChallengeSwitcher } from "@/components/challenge-switcher";
import Link from "next/link";
import { ArrowRight, BadgeCheck, CircleDot, Github, LockKeyhole, Sigma } from "lucide-react";
import { ZetaField } from "@/components/zeta-field";
import { BoundChart } from "@/components/bound-chart";
import { Leaderboard } from "@/components/leaderboard";
import { VerificationPipeline } from "@/components/verification-pipeline";
import { contract, getCurrentRecord } from "@/lib/records";
import { displayRecords } from "@/lib/display-records";
import { compactCertificateUrl } from "@/lib/compact-replay";
import { repository, repositoryUrl } from "@/lib/site";
import { truncateDecimalString } from "@/components/format";
import { CodeBlock } from "@/components/code-block";

export default async function Home() {
  const history = (await displayRecords()).filter(r => r.track === "critical-line");
  const currentId = getCurrentRecord().id;
  const current = history.find(record => record.id === currentId)!;
  const repoName = repository.split("/").at(-1) ?? "riemann";
  const quickstart = `git clone ${repositoryUrl}.git
cd ${repoName}
node public/cli/riemann.mjs record
node public/cli/riemann.mjs library`;
  // The starting point for this arena is the Anthropic paper; improvement is
  // measured against that fixed baseline, so it reads 0 until a record beats it.
  const currentPercent = Number(current.scorePercent);
  const baselinePercent = Number(contract.baseline.percent);
  const improvement = currentPercent - baselinePercent;

  return (
    <main id="main-content">
      <ChallengeSwitcher selected="critical-line" />
      <section className="hero shell-wrap">
        <div className="shell hero-panel">
          <ZetaField />
          <div className="hero-content">
            <div className="status-pill"><span className="pulse-dot" /> Open for submissions <span>·</span> Verified in Lean</div>
            <h1>How many zeros are <em>distinct</em> and on the critical line?</h1>
            <p className="hero-lede">This board counts distinct zeros on the critical line. Lean and nanoda verify each bound together with the compact proof of the Riemann hypothesis.</p>
            <div className="hero-actions">
              <Link className="button button-lime" href="/submit">Submit a result <ArrowRight size={17} /></Link>
              <a className="button button-ghost-light" href={repositoryUrl} target="_blank" rel="noreferrer"><Github size={17} /> View source</a>
            </div>
          </div>

          <div className="record-display">
            <div className="record-label"><BadgeCheck size={17} /> Current kernel-verified record</div>
            <div className="record-number"><span>{truncateDecimalString(current.scorePercent, 10)}</span><sup>%</sup></div>
            <Link href={`/submissions/${current.id}`} className="record-author">{current.author} · View proof <ArrowRight size={14} aria-hidden="true" /></Link>
            <ExactBound exactRational={current.exactRational} exactExpression={current.exactExpression} />
            <div className="frontier-progress">
              <div className="progress-labels"><span>Certified fraction</span><strong>{truncateDecimalString(current.scorePercent, 4)} / 100</strong></div>
              <div className="progress-track" role="meter" aria-label="Certified critical-line proportion" aria-valuenow={currentPercent} aria-valuemin={0} aria-valuemax={100} aria-valuetext={`${truncateDecimalString(current.scorePercent, 4)} percent of nontrivial zeros certified`}>
                <span className="prior-marker" style={{ left: `${baselinePercent}%` }} aria-hidden="true" />
                <span className="progress-fill" style={{ width: `${currentPercent}%` }} />
              </div>
              <div className="progress-scale"><span>0%</span><span>Baseline {truncateDecimalString(contract.baseline.percent, 2)}%</span><Link href="/challenge#meaning" aria-label="What a 100% score would mean">100%</Link></div>
            </div>
          </div>

          <div className="hero-metrics">
            <div><span>Increase</span><strong>+{improvement.toFixed(2)}<small> pts</small></strong><p>over the Anthropic 2026 starting record</p></div>
            <div><span>Verification</span><strong>2<small> kernels</small></strong><p>the Lean kernel and an independent nanoda replay</p></div>
            <div><span>Record foundation</span><strong>{current.rhFoundationCommit ? "RH" : "Original"}</strong><p>{compactCertificateUrl(current) ? "compact RH proof replayed with the record" : current.rhFoundationCommit ? "published RH theorem accepted as a premise" : "checked under the earlier rules without an RH premise"}</p></div>
          </div>
        </div>
      </section>

      <section className="shell section-space intro-grid">
        <div className="intro-copy">
          <Link className="text-link" href="/challenges">Explore all challenges <ArrowRight size={16} /></Link>
          <h2>A single number, compared exactly.</h2>
        </div>
        <div className="intro-text">
          <p>The score κ is the proven lower bound for the count of distinct nontrivial zeros on the critical line, divided by all nontrivial zeros counted with multiplicity. Using RH, a score of 100% would prove that almost all zeros are simple.</p>
          <p>Each candidate is an exact rational. Records are ordered by exact integer comparison, so the ranking does not depend on a rounded decimal.</p>
          <p>The leaderboard uses <a className="text-link" href="https://www.anthropic.com/research/riemann-zeta" target="_blank" rel="noreferrer">Anthropic’s 2026 research article</a> and its Zeta23 formalization as the starting point. <Link className="text-link" href="/challenge#baseline">Why the board started at 67.25%</Link></p>
        </div>
      </section>

      <section className="shell chart-section">
        <BoundChart records={history} />
      </section>

      <section className="shell section-space">
        <Leaderboard records={history} />
      </section>

      <section className="shell section-space participate">
        <div className="participate-intro">
          <span className="eyebrow">Participate</span>
          <h2>Submit from the site or the CLI.</h2>
          <p>Both use your GitHub account and the same two-kernel verifier.</p>
        </div>
        <div className="participate-paths">
          <div className="participate-card">
            <h3>From the site</h3>
            <p>Sign in with GitHub, then paste an exact bound and its Lean proof. A private sandbox rechecks it with Comparator, the Lean kernel, and nanoda, and publishes the evidence if it beats the current record.</p>
            <Link className="button button-lime" href="/submit">Submit a result <ArrowRight size={16} /></Link>
          </div>
          <div className="participate-card">
            <h3>Locally, or with a coding agent</h3>
            <CodeBlock label="terminal">{quickstart}</CodeBlock>
            <p className="participate-note">Check the current record and available imports before signing in. <Link href="/submit/agent">CLI setup, submission and status commands</Link></p>
          </div>
        </div>
      </section>

      <section className="dark-section">
        <div className="shell"><VerificationPipeline /></div>
      </section>

      <section className="shell section-space contract-grid">
        <div className="contract-copy">
          <span className="eyebrow">How scoring works</span>
          <h2>Each submission is a Lean proof of a fixed theorem.</h2>
          <p>The build inserts the candidate value into a fixed statement. The proof must establish the asymptotic inequality and separately show that the candidate rational exceeds the current record.</p>
          <Link className="text-link" href="/challenge">Read the full challenge contract <ArrowRight size={16} /></Link>
        </div>
        <div className="theorem-card">
          <div className="theorem-top"><Sigma size={18} /><span>candidate_critical_line_bound</span><span className="locked"><LockKeyhole size={13} /> Locked</span></div>
          <div className="theorem-body">
            <p className="theorem-math">∀ ε &gt; 0, ∃ T₀, ∀ T ≥ T₀,</p>
            <p className="theorem-main">(κ − ε) · N(T, 2T) ≤ N₀*(T, 2T)</p>
            <div className="theorem-defs"><span><i>N</i> counts with multiplicity</span><span><i>N₀*</i> counts distinct zeros on Re(s)=½</span></div>
          </div>
          <div className="theorem-bottom"><CircleDot size={14} /> The only candidate-controlled value is κ = p/q</div>
        </div>
      </section>

      <section className="shell final-cta">
        <div>
          <span className="eyebrow eyebrow-light">Submissions</span>
          <h2>Submit a new lower bound.</h2>
          <p>A result is published once its exact theorem passes both kernels.</p>
        </div>
        <div className="final-actions">
          <Link className="button button-lime" href="/submit">Submit a result <ArrowRight size={17} /></Link>
          <Link className="button button-ghost-light" href="/methodology">Read the verification method</Link>
        </div>
      </section>
    </main>
  );
}
