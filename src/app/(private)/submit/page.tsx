import { truncateDecimalString } from "@/components/format";
import { ExactBound } from "@/components/exact-bound";
import { verificationDuration } from "@/lib/verification-duration";
import { compactRuntimePinned } from "@/lib/compact-runtime";
import { cubicleSelected } from "@/lib/cubicle-worker";
import { boatSelected,boatConfigured } from "@/lib/boat-worker";
import type { Metadata } from "next";
import Link from "next/link";
import { ChevronRight, Github, ShieldCheck, Terminal } from "lucide-react";
import styles from "./upload.module.css";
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
      <section className={`shell ${styles.upload}`} id="submit-proof">
        <div className={styles.top}>
          <div>
            <Link href="/challenges">← Choose a different challenge</Link>
            <h1>Submit a proof <span>{competition.shortTitle}</span></h1>
            <p>{competition.description} Beat the exact fraction in both intervals.</p>
            {track === "second-moment" && <p>For an upper bound C = p/q, submit its reciprocal q/p.</p>}
          </div>
          <div className="current-record-chip">
            <span>{current.id.endsWith(":opening") ? "Opening threshold" : "Current verified record"}</span>
            <strong>{truncateDecimalString("scorePercent" in current ? current.scorePercent :
              rationalToDecimal((BigInt(current.exactRational.numerator) * 100n).toString(), current.exactRational.denominator, 12), 10)}%</strong>
            <ExactBound exactRational={current.exactRational} exactExpression={current.exactExpression} />
          </div>
        </div>
        <nav className={styles.tools} aria-label="Submission tools">
          <a href={competition.starter} download="Solution.lean">Solution.lean ↓</a>
          <a href={`/templates/project?track=${track}`} download="Project.zip">Starter ZIP ↓</a>
          <Link href={competition.rules}>Scoring rules</Link>
          <Link href={`/proof-library?track=${track}#examples`}>Proof library</Link>
          <Link href="/dashboard">My submission history</Link>
          <Link href="/challenge#sandbox">Sandbox limits</Link>
          {archiveMaintainer && <Link href="/admin">Admin</Link>}
        </nav>
        <div className="agent-form-shortcut" id="agent-option">
          <span><Terminal aria-hidden="true" size={18} />Submit with an agent or CLI</span>
          <div className="agent-actions">
            <CopyAgentInstructions track={track} />
            <Link className="agent-guide-link" href={guide}>CLI guide <ChevronRight aria-hidden="true" size={15} /></Link>
          </div>
        </div>
        <p><strong>{dailyUsage ? `${uploadsRemaining} of ${dailyLimit} uploads remaining` : `${dailyLimit} uploads per UTC day`}</strong> · Resets at 00:00 UTC · 2 MB per file · 20 MB extracted per ZIP · {verificationDuration} per attempt</p>
        <p>Use a single Lean file or a <a href="#projects">project ZIP</a>. <a href="#starter-template">Required statements</a></p>
        <p>A private {cubicleSelected() ? "Cubicle" : "Boat"} worker checks each submission. We archive admitted source privately. Accepted proofs are published under Apache-2.0. <Link href="/privacy">Privacy and attribution</Link></p>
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
      <section className={`shell ${styles.reference}`} aria-label="Proof preparation">
        <h2 id="projects">Multi-file projects</h2>
        <p>Put <code>Solution.lean</code> at the ZIP root. Include only the Lean modules it imports, up to 1,000 files. For example, <code>import MyProof.Bounds</code> loads <code>MyProof/Bounds.lean</code>. All files share one slot and time limit.</p>
        <p><a href={`/templates/project?track=${track}`} download="Project.zip">Download starter ZIP</a> · <Link href="/changelog#project-uploads">Project checks</Link> · <a href={`${repositoryUrl}/issues/new?template=research-evidence.yml`}>Request research review for larger dependencies</a></p>
        <h2>Required statements</h2>
        <p>Keep all three signatures and replace each <code>sorry</code>. The server supplies both κ definitions. {rules.rh ? "The verifier links the pinned RH proof." : "This board omits the supplied RH proof and interface."}</p>
        <details>
          <summary>View Solution.lean</summary>
          <div id="starter-template"><CodeBlock label="Solution.lean">{source}</CodeBlock></div>
        </details>
        <h2>Verification and daily limits</h2>
        <p>Jobs run in order on each board. Up to three boards can run concurrently. A private sandbox with outbound network access disabled checks the theorem statements and axioms. Lean and nanoda replay the proof before publication.</p>
        <p>Queue admission reserves one slot. Setup failure before transfer releases it. Proof errors, rejections and timeouts count. Each proof starts on a 32 GB worker with a 28 GiB verifier cap. Exceeding memory ends the attempt.</p>
        {github && <p>Signed in as @{github}. {dailyUsage ? `${dailyUsage.used} uploads used today.` : "Usage unavailable."}</p>}
        {(track === "critical-line" || track === "simple-zeros") && <a href="https://staging.riemannzeta.fun/">Test a proof export in staging · unranked</a>}
      </section>
      {flowTestAllowed && isBoatSmokeConfigured() && <BoatSmokeButton />}
      {flowTestAllowed && <FlowTestPanel officialSource={flowTestSolutionSource}
        downloadPath={FLOW_TEST_DOWNLOAD_PATH} gistUrl={FLOW_TEST_GIST_URL} verifierConfigured={boatSelected() && boatConfigured()} />}
    </main>
  );
}
