import { truncateDecimalString } from "@/components/format";
import { ExactBound } from "@/components/exact-bound";
import { verificationDuration } from "@/lib/verification-duration";
import { compactRuntimePinned } from "@/lib/compact-runtime";
import { boatSelected,boatConfigured } from "@/lib/boat-worker";
import type { Metadata } from "next";
import Link from "next/link";
import {
  ArrowUpRight,
  ChevronRight,
  BookOpen,
  History,
  Terminal,
  Check,
  Clock3,
  Download,
  FileCode2,
  Github,
  LockKeyhole,
  ShieldCheck,
  UploadCloud,
} from "lucide-react";
import { getSession, isGitHubAuthConfigured } from "@/auth";
import { CopyAgentInstructions } from "@/components/copy-agent-instructions";
import { CodeBlock } from "@/components/code-block";
import { DirectSubmissionForm } from "@/components/direct-submission-form";
import { BoatSmokeButton } from "@/components/boat-smoke-button";
import { isBoatSmokeConfigured } from "@/lib/boat-smoke";
import { FlowTestPanel } from "@/components/flow-test-panel";
import { signInToAccountView } from "@/lib/auth-actions";
import { repositoryUrl } from "@/lib/site";
import { competitions } from "@/lib/competitions";
import { notFound } from "next/navigation";
import { boardRules, competitionIncumbent, competitionTrackSchema, rationalToDecimal } from "@/lib/challenge";
import { readFileSync } from "node:fs";
import { records } from "@/lib/records";
import { isGitHubPromotionConfigured } from "@/lib/github-promotion";
import {
  FLOW_TEST_DOWNLOAD_PATH,
  FLOW_TEST_GIST_URL,
  flowTestSolutionSource,
  isFlowTestOperator,
} from "@/lib/flow-test";
import {
  getDailySubmissionUsage,
  isSubmissionQueueConfigured,
  MAX_DAILY_SUBMISSIONS,
} from "@/lib/submission-queue";
import { isSubmissionArchiveMaintainer } from "@/lib/submission-archive-store";
import {
  submissionStarterSource,
} from "@/lib/submission-starter";

export const dynamic = "force-dynamic";

export const metadata: Metadata = {
  title: "Submit a proof",
  description:
    "Upload an exact rational and Lean proof for isolated two-kernel verification.",
};

export default async function SubmitPage({ searchParams }: { searchParams: Promise<{ track?: string }> }) {
  const parsed = competitionTrackSchema.safeParse((await searchParams).track ?? "critical-line");
  if (!parsed.success) notFound();
  const track = parsed.data;
  const rules = boardRules[track];
  const competition = competitions[track];
  const guide = `/submit/agent?track=${track}`;
  const source = track === "critical-line" ? submissionStarterSource : readFileSync(`challenge/templates/${rules.template}`, "utf8");
  const session = await getSession();
  const github = session?.user.githubLogin;
  const current = competitionIncumbent(records, track);
  const queueConfigured = isSubmissionQueueConfigured();
  const flowTestAllowed = github ? isFlowTestOperator(github, session?.user.githubId) : false;
  const archiveMaintainer = isSubmissionArchiveMaintainer(github, session?.user.githubId);
  const verifierConfigured =
    (boatSelected() && boatConfigured() && compactRuntimePinned()) &&
    isGitHubPromotionConfigured() &&
    queueConfigured;
  const dailyUsage =
    github && queueConfigured
      ? await getDailySubmissionUsage(github, { githubId: session?.user.githubId }).catch((error) => {
          console.error("Unable to read the submitter's daily usage", error);
          return null;
        })
      : null;
  const dailyLimit = dailyUsage?.limit ?? MAX_DAILY_SUBMISSIONS;
  const uploadsRemaining = dailyUsage
    ? Math.max(0, dailyUsage.limit - dailyUsage.used)
    : dailyLimit;

  return (
    <main id="main-content">
      <section className="inner-hero submit-hero shell-wrap">
        <div className="shell inner-hero-grid">
          <div>
            <span className="eyebrow">Submit a formal improvement</span>
            <h1>{competition.shortTitle}</h1>
            <Link className="agent-guide-link" href="/challenges">Choose a different challenge</Link>
            <p>{competition.description} Enter the exact score and upload a Lean file or a ZIP project. <Link className="agent-guide-link" href={competition.rules}>Scoring rules</Link></p>
            <Link className="agent-guide-link" href="/privacy">What stays private and what gets published</Link>
            <div className="hero-actions">
              <a className="button button-lime" href="#submit-proof">{github ? "Go to submission form" : "View score to beat"}</a>
              <a className="button button-ghost-light" href={competition.starter} download="Solution.lean">Download starter</a>
            </div>
            <div className="submit-resources">
              <section className="submit-agent-panel" aria-labelledby="agent-option">
                <h2 id="agent-option"><Terminal aria-hidden="true" size={21} />Submit with your AI agent</h2>
                <p>Give your agent the open-source Riemann CLI instructions to submit your proof and track the verdict.</p>
                <div className="agent-actions">
                  <CopyAgentInstructions track={track} />
                  <Link className="agent-guide-link" href={guide}>Open CLI guide <ChevronRight aria-hidden="true" size={16} /></Link>
                </div>
              </section>
              <nav className="submit-resource-nav" aria-label="Submission resources">
                <a href="#projects"><FileCode2 aria-hidden="true" size={18} />How to submit a project ZIP<ChevronRight aria-hidden="true" size={16} /></a>
                <Link href={`/proof-library?track=${track}#examples`}><BookOpen aria-hidden="true" size={18} />Reuse a proof · worked Lean examples<ChevronRight aria-hidden="true" size={16} /></Link>
                {(track === "critical-line" || track === "simple-zeros") && <a href="https://staging.riemannzeta.fun/"><BookOpen aria-hidden="true" size={18} />Test a proof export in staging · unranked<ChevronRight aria-hidden="true" size={16} /></a>}
                <Link href="/dashboard"><History aria-hidden="true" size={18} />My submission history<ChevronRight aria-hidden="true" size={16} /></Link>
                <Link href="/challenge#sandbox"><ShieldCheck aria-hidden="true" size={18} />Sandbox and upload limits<ChevronRight aria-hidden="true" size={16} /></Link>
              </nav>
              <p className="submit-research">Need custom dependencies or a larger project?<br />
                <a href={`${repositoryUrl}/issues/new?template=research-evidence.yml`}>Share a pinned source package <span>for review <ArrowUpRight aria-hidden="true" size={15} /></span></a>
              </p>
            </div>
            {!github && isGitHubAuthConfigured && (
              <form action={signInToAccountView.bind(null, track)}>
                <button className="button button-lime" type="submit">
                  <Github size={17} /> Sign in to submit
                </button>
              </form>
            )}
          </div>
          <aside className="submit-status-card">
            <span className="eyebrow eyebrow-light">Submission boundary</span>
            <strong>
              {github ? `Authenticated as @${github}` : "GitHub identity required"}
            </strong>
            <p>
              The browser never receives a sandbox or repository credential. Your
              source enters a no-egress verifier with fixed tools. Once admitted,
              your source files enter an encrypted archive for maintainers.
            </p>
            {archiveMaintainer && (
              <Link className="archive-admin-link" href="/admin">
                <LockKeyhole size={15} /> Open verification desk
              </Link>
            )}
          </aside>
        </div>
      </section>

      <section className="shell section-space submit-steps">
        <div className="section-heading split-heading">
          <div>
            <span className="eyebrow">The process</span>
            <h2>From source to proof object</h2>
          </div>
          <p>The public number changes only after both kernels accept.</p>
        </div>
        <ol className="numbered-steps">
          <li><span>01</span><div><h3>Upload source</h3><p>The server derives your author identity and a strict manifest, then atomically archives the encrypted source when the queue admits it.</p></div></li>
          <li><span>02</span><div><h3>Verify in {boatSelected() ? "Boat" : "E2B"}</h3><p>Each proof gets a fresh isolated sandbox. Up to three workers can run in parallel on different leaderboards, including one 32 GB memory retry. They check the theorem statements and permitted axioms, then replay the proof with Lean and nanoda.</p></div></li>
          <li><span>03</span><div><h3>Publish evidence</h3><p>A passing result is bound to the exact source digest before it can enter the public record.</p></div></li>
        </ol>
      </section>

      <section id="projects" className="shell project-guide">
        <div>
          <span className="eyebrow">Multi-file submissions</span>
          <h2>Bring your Lean project</h2>
          <p>Put <code>Solution.lean</code> at the ZIP root. Use <code>import MyProof.Bounds</code> to load a helper from <code>MyProof/Bounds.lean</code>. Include only the Lean sources your proof uses. After selecting a ZIP, you can check its layout before using a submission slot.</p>
          <div className="template-actions">
            <a className="button button-dark" href={`/templates/project?track=${track}`} download="Project.zip"><Download size={17} /> Download starter ZIP</a>
            <Link className="text-link" href="/challenge#sandbox">Project rules →</Link>
            <Link className="text-link" href="/changelog#project-uploads">What changed</Link>
          </div>
        </div>
        <div className="project-example">
          <CodeBlock label="Project.zip">{`Solution.lean
MyProof/
  Bounds.lean
  Estimates.lean`}</CodeBlock>
          <p>1,000 files maximum · 2 MB per file · 20 MB extracted. One slot per project. All modules and both kernel checks share {verificationDuration} per attempt.</p>
        </div>
      </section>
      <section className="shell submission-template" id="starter-template">
        <div className="template-copy">
          <span className="eyebrow">Solution.lean · project entry point</span>
          <h2>Keep the signatures. Replace every <code>sorry</code>.</h2>
          <p>
            Use this file on its own or at the root of your project ZIP.
            The server supplies your exact fraction and both κ definitions.
          </p>
          <div className="template-actions">
            <a
              className="button button-dark"
              href={competition.starter}
              download="Solution.lean"
            >
              <Download size={17} /> Download Solution.lean
            </a>
            <Link className="text-link" href={competition.rules}>
              Read the competition rules
            </Link>
          </div>
          <p><Link className="text-link" href={`/proof-library?track=${track}`}>Find theorems you can import</Link></p>
          <ul className="template-check-list">
            <li><Check size={15} /> Exactly three required theorem declarations</li>
            <li><Check size={15} /> Up to 1,000 Lean files · 2 MB each · 20 MB total</li>
            <li><Check size={15} /> {rules.rh ? "The verifier includes the pinned proof of RH in the kernel replay." : "The verifier omits the supplied RH proof and interface on this board."}</li>
          </ul>
        </div>
        <CodeBlock label="Solution.lean · downloadable starter">
          {source}
        </CodeBlock>
      </section>

      <section className="shell submission-rate-card" aria-label="Submission rate limit">
        <div className="rate-limit-icon"><Clock3 size={25} /></div>
        <div className="rate-limit-copy">
          <span className="eyebrow eyebrow-light">Rate limit · UTC calendar day</span>
          <strong>
            {dailyUsage
              ? `${uploadsRemaining} of ${dailyUsage.limit} uploads remaining today`
              : `${dailyLimit} admitted uploads per day`}
          </strong>
          <p>
            Queue admission reserves a slot. A provider setup failure before proof transfer releases it.
            Once verification starts, Lean errors, kernel rejections and timeouts count. A confirmed memory failure gets one larger-worker retry using the same slot.
          </p>
        </div>
        <dl className="rate-limit-facts">
          <div><dt>Used</dt><dd>{dailyUsage ? `${dailyUsage.used}/${dailyUsage.limit}` : github ? "Usage unavailable" : "Sign in to view"}</dd></div>
          <div><dt>Reset</dt><dd>{dailyUsage ? `${dailyUsage.retryAt.slice(0, 10)} 00:00 UTC` : "00:00 UTC"}</dd></div>
          <div><dt>Queue</dt><dd>Up to 3 workers, one per board</dd></div>
        </dl>
      </section>

      {flowTestAllowed && isBoatSmokeConfigured() && <BoatSmokeButton />}

      {flowTestAllowed && (
        <FlowTestPanel
          officialSource={flowTestSolutionSource}
          downloadPath={FLOW_TEST_DOWNLOAD_PATH}
          gistUrl={FLOW_TEST_GIST_URL}
          verifierConfigured={boatSelected() && boatConfigured() && compactRuntimePinned()}
        />
      )}

      <section className="shell direct-submit-section" id="submit-proof">
        <div className="direct-submit-heading">
          <div>
            <span className="eyebrow">Competitive direct verifier</span>
            <h2>Submit your proof</h2>
            {track === "second-moment" && <p>For an upper bound C = p/q on the second moment, enter the reciprocal score q/p. For example, C = 5/4 gives a score of 4/5. Check the current record before submitting.</p>}
            <p>Beat the exact fraction in both intervals. A submission uses one daily slot when it joins the queue.</p>
            {github && <p><Link className="text-link" href="/dashboard">Find earlier attempts and logs across all boards</Link></p>}
            {boatSelected() && <p>Verification can take up to {verificationDuration} per attempt, plus time in the queue.</p>}
          </div>
          <div className="current-record-chip">
            <span>{current.id.endsWith(":opening") ? "Opening threshold" : "Current formal record"}</span>
            <strong>{truncateDecimalString("scorePercent" in current ? current.scorePercent :
              rationalToDecimal((BigInt(current.exactRational.numerator) * 100n).toString(), current.exactRational.denominator, 12), 10)}%</strong>
            <ExactBound exactRational={current.exactRational} exactExpression={current.exactExpression} />
          </div>
        </div>

        <div className="agent-form-shortcut">
          <span><Terminal aria-hidden="true" size={18} />Prefer to submit with your agent?</span>
          <div className="agent-actions">
            <CopyAgentInstructions track={track} />
            <Link className="agent-guide-link" href={guide}>CLI guide <ChevronRight aria-hidden="true" size={15} /></Link>
          </div>
        </div>

        {github && !session?.user.githubId && isGitHubAuthConfigured && (
          <form action={signInToAccountView.bind(null, track)} className="submission-locked-card">
            <p>Refresh your GitHub sign-in to attach new submissions to your permanent account ID.</p>
            <button className="button button-dark" type="submit"><Github size={17} /> Refresh GitHub sign-in</button>
          </form>
        )}
        {github ? (
          <DirectSubmissionForm
            key={track}
            github={github}
            verifierConfigured={verifierConfigured}
            track={track}
            starterSource={source}
            flowTestSource={flowTestSolutionSource}
            flowTestAvailable={flowTestAllowed}
          />
        ) : (
          <div className="submission-locked-card">
            <ShieldCheck size={28} />
            <div>
              <h3>Sign in before uploading proof code</h3>
              <p>Accepted records show your GitHub handle and the public name you choose.</p>
            </div>
            {isGitHubAuthConfigured ? (
              <form action={signInToAccountView.bind(null, track)}>
                <button className="button button-dark" type="submit"><Github size={17} /> Sign in with GitHub</button>
              </form>
            ) : (
              <span className="verification-badge paper">OAuth unavailable</span>
            )}
          </div>
        )}
      </section>

      <section className="shell submit-final-card">
        <UploadCloud size={31} />
        <div>
          <h2>Browser checks are only a preview.</h2>
          <p>Exact acceptance is recomputed inside the isolated, pinned environment; the checks shown here do not determine the result.</p>
        </div>
        <ul className="inline-proof-rules">
          <li><FileCode2 size={15} /> Starter available above</li>
          <li><Check size={15} /> Lean source only</li>
          <li><Check size={15} /> 2 MB per file · 20 MB per project</li>
          <li><Check size={15} /> {dailyLimit} admitted uploads per UTC day</li>
          <li><Check size={15} /> One active job per board</li>
          <li><Check size={15} /> Apache-2.0</li>
        </ul>
      </section>
    </main>
  );
}
