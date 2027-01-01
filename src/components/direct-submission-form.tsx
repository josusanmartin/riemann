"use client";

import { STATUS_POLL_MS, waitForVisiblePoll } from "@/lib/poll-timing";

import type { CompetitionTrack } from "@/lib/challenge";
import { isPublicationMismatch } from "@/lib/publication-feedback";
import { privateDiagnostic } from "@/lib/private-diagnostic";
import { useCallback, useEffect, useRef, useState } from "react";
import {
  CheckCircle2,
  FileCode2,
  FilePlus2,
  LoaderCircle,
  ShieldAlert,
  Upload,
} from "lucide-react";

type JobPhase =
  | "idle"
  | "starting"
  | "allocation"
  | "staging"
  | "queued"
  | "running"
  | "verified"
  | "publication-blocked"
  | "superseded"
  | "rejected"
  | "error";

type VerifierFeedbackPayload = {
  code: string;
  stage: string;
  title: string;
  detail: string;
  action: string;
  retryable: boolean;
  location?: {
    file: "Solution.lean";
    line: number;
    column: number;
  };
};

type StatusPayload = {
  status?: "queued" | "running" | "verified" | "rejected";
  stage?: "allocation" | "staging" | "checking";
  stageStartedAt?: number | null;
  submissionId?: string;
  proofDigest?: string;
  message?: string;
  log?: string;
  jobId?: string;
  jobToken?: string;
  queuePosition?: number;
  dailyUsed?: number;
  dailyLimit?: number;
  feedback?: VerifierFeedbackPayload;
  promotion?: {
    status?: string;
    reason?: string;
    message?: string;
    evidenceUrl?: string;
  };
};

type RecoveryPayload = Omit<StatusPayload, "status"> & {
  status?: StatusPayload["status"] | "none";
};

const MAX_FILE_BYTES = 2_000_000;

async function stageProject(file: File, progress: (message: string) => void) {
  const bytes = await file.arrayBuffer();
  const sha = await crypto.subtle.digest("SHA-256", bytes);
  const digest = Array.from(new Uint8Array(sha), b => b.toString(16).padStart(2, "0")).join("");
  const step = 2_700_000;
  const projectParts: unknown[] = [];
  for (let offset = 0; offset < bytes.byteLength; offset += step) {
    progress(`Uploading project · part ${projectParts.length + 1} of ${Math.ceil(file.size / step)}`);
    const data = await new Promise<string>((resolve, reject) => {
      const reader = new FileReader();
      reader.onload = () => resolve(String(reader.result).split(",")[1]);
      reader.onerror = () => reject(new Error("Cannot read the selected project. No slot used."));
      reader.readAsDataURL(new Blob([bytes.slice(offset, offset + step)]));
    });
    const res = await fetch("/api/submissions/parts", { method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ size: file.size, index: projectParts.length, digest, data }) });
    const result = await res.json().catch(() => null);
    if (!res.ok || !result?.part) throw new Error(result?.message ?? `Upload failed (HTTP ${res.status}). No slot used.`);
    projectParts.push(result.part);
  }
  progress("Checking project layout and source sizes…");
  return { projectParts };
}
const ACTIVE_JOB_STORAGE_PREFIX = "riemann.fail:active-verification:v1";

const feedbackStageLabels: Record<string, string> = {
  submission: "Submission intake",
  "lean-compilation": "Lean compilation",
  "theorem-contract": "Theorem contract",
  "axiom-audit": "Axiom audit",
  "nanoda-kernel": "Nanoda kernel",
  "lean-kernel": "Lean kernel",
  runtime: "Runtime limit",
  infrastructure: "Verifier infrastructure",
  unknown: "Unclassified verifier stage",
};

type StoredActiveJob = {
  jobToken: string;
  proofDigest: string;
};

function readStoredActiveJob(storageKey: string): StoredActiveJob | null {
  try {
    const value = JSON.parse(window.localStorage.getItem(storageKey) ?? "null") as unknown;
    if (
      typeof value === "object" &&
      value !== null &&
      "jobToken" in value &&
      typeof value.jobToken === "string" &&
      value.jobToken.length > 0 &&
      "proofDigest" in value &&
      typeof value.proofDigest === "string" &&
      /^[0-9a-f]{64}$/.test(value.proofDigest)
    ) {
      return value as StoredActiveJob;
    }
  } catch {
    // Treat corrupt or unavailable browser storage as an absent job handle.
  }
  return null;
}

function storeActiveJob(storageKey: string, job: StoredActiveJob): void {
  try {
    window.localStorage.setItem(storageKey, JSON.stringify(job));
  } catch {
    // Verification still works in browsers that block local storage; only
    // cross-refresh recovery is unavailable.
  }
}

function clearActiveJob(storageKey: string): void {
  try {
    window.localStorage.removeItem(storageKey);
  } catch {
    // Nothing else is required when browser storage is unavailable.
  }
}

export function DirectSubmissionForm({
  track,
  github,
  verifierConfigured,
  starterSource,
  flowTestSource,
  flowTestAvailable,
}: {
  track: CompetitionTrack;
  github: string;
  verifierConfigured: boolean;
  starterSource: string;
  flowTestSource: string;
  flowTestAvailable: boolean;
}) {
  const [solution, setSolution] = useState("");
  const [project, setProject] = useState<File | null>(null);
  const [checking, setChecking] = useState(false);
  const [layout, setLayout] = useState("");
  const [phase, setPhase] = useState<JobPhase>("idle");
  const [message, setMessage] = useState("");
  const [log, setLog] = useState("");
  const [feedback, setFeedback] = useState<VerifierFeedbackPayload | null>(null);
  const [jobId, setJobId] = useState("");
  const [digest, setDigest] = useState("");
  const [evidenceUrl, setEvidenceUrl] = useState("");
  const pollGeneration = useRef(0);
  const pollController = useRef<AbortController | null>(null);
  const storageKey = `${ACTIVE_JOB_STORAGE_PREFIX}:${github.toLowerCase()}:${track}`;
  const excerpt = phase === "rejected" ? privateDiagnostic(log) : undefined;
  const busy = checking || ["starting", "queued", "allocation", "staging", "running"].includes(phase);

  function replaceEditorSource(nextSource: string, nextMessage: string): void {
    setSolution(nextSource);
    setPhase("idle");
    setMessage(nextMessage);
    setLog("");
    setFeedback(null);
    setDigest("");
    setJobId("");
    setEvidenceUrl("");
  }

  const poll = useCallback(async (jobToken: string, initialDelayMs = 5_000) => {
    pollController.current?.abort();
    const controller = new AbortController();
    pollController.current = controller;
    const generation = ++pollGeneration.current;
    let transientFailures = 0;
    let delayMs = initialDelayMs;
    for (;;) {
      if (!await waitForVisiblePoll(delayMs, controller.signal)) return;
      if (pollGeneration.current !== generation) return;
      let lastCheck = "Could not connect to the status service.";
      try {
        const response = await fetch(
          "/api/submissions/status",
          { cache: "no-store", headers: { "X-Verification-Job": jobToken } },
        );
        const requestId = response.headers.get("x-vercel-id");
        lastCheck = `Status check returned HTTP ${response.status}.${requestId ? ` Request ID ${requestId}.` : ""}`;
        const payload = (await response.json()) as StatusPayload;
        if (pollGeneration.current !== generation) return;
        if (payload.jobId) setJobId(payload.jobId);
        if (response.status === 429) {
          delayMs = Math.max(STATUS_POLL_MS, Number(response.headers.get("retry-after")) * 1000 || 0);
          setMessage("Status checks are briefly rate limited. Your saved job will reconnect automatically.");
          continue;
        }
        if (!response.ok) {
          if (response.status >= 400 && response.status < 500) {
            clearActiveJob(storageKey);
            setFeedback(payload.feedback ?? null);
            setPhase(payload.feedback ? "rejected" : "error");
            setMessage(`${payload.message ?? "This verification job is no longer available."} ${lastCheck}`);
            return;
          }
          throw new Error(payload.message ?? "Unable to read verifier status.");
        }
        transientFailures = 0;

        if (payload.status === "queued") {
          delayMs = STATUS_POLL_MS;
          setPhase("queued");
          const ahead = payload.queuePosition ?? 1;
          setMessage(payload.message ?? `${ahead} ${ahead === 1 ? "submission" : "submissions"} ahead. Your turn starts when earlier jobs finish.`);
          continue;
        }
        if (payload.status === "running") {
          const settingUp = payload.stage === "allocation" || payload.stage === "staging";
          delayMs = settingUp ? 5_000 : STATUS_POLL_MS;
          setPhase(payload.stage === "allocation" || payload.stage === "staging" ? payload.stage : "running");
          const seconds = payload.stageStartedAt ? Math.max(0, Math.floor((Date.now() - payload.stageStartedAt) / 1000)) : null;
          const elapsed = seconds === null ? "" : ` Elapsed: ${seconds < 60 ? seconds + "s" : Math.floor(seconds / 60) + "m"}.`;
          setMessage((payload.message ?? "Lean and both kernels are checking the frozen theorem contract.") + elapsed);
          continue;
        }

        setDigest(payload.proofDigest ?? "");
        setLog(payload.log ?? "");
        setFeedback(payload.feedback ?? null);
        // Keep the finished job's handle: a refresh then reloads this verdict
        // and its retained log instead of losing both. A new upload replaces it.
        if (payload.status === "verified") {
          if (payload.promotion?.status === "superseded") {
            setPhase(payload.promotion.reason === "publication-blocked" || isPublicationMismatch(payload.promotion.message) ? "publication-blocked" : "superseded");
            setMessage(
              payload.promotion.message ??
                "The proof passed, but another record landed first. Verify again against the new record.",
            );
          } else {
            setPhase("verified");
            setEvidenceUrl(payload.promotion?.evidenceUrl ?? "");
            setMessage(
              payload.promotion?.status === "promoted" ||
                payload.promotion?.status === "already-promoted"
                ? "Lean and nanoda accepted your proof. Its evidence is on GitHub. The leaderboard updates when the website deployment succeeds."
                : payload.promotion?.message ??
                    "Lean and nanoda accepted the exact uploaded source.",
            );
          }
        } else {
          setPhase("rejected");
          setMessage(
            payload.message ?? "The formal verifier rejected this candidate.",
          );
        }
        return;
      } catch {
        if (pollGeneration.current !== generation) return;
        transientFailures += 1;
        delayMs = Math.min(60_000, 5_000 * 2 ** Math.min(transientFailures, 4));
        setMessage(`${lastCheck} Retrying in ${delayMs / 1000}s. Your job handle is saved.`);
      }
    }
  }, [storageKey]);

  useEffect(() => {
    let cancelled = false;
    const generation = pollGeneration.current;
    const restoreController = new AbortController();
    const restore = async () => {
      if (!await waitForVisiblePoll(0, restoreController.signal) || generation !== pollGeneration.current) return;
      // A queued or running job (possibly started on another device) wins
      // over the remembered handle, which may belong to a finished job.
      let storedJob = readStoredActiveJob(storageKey);
      let recoveredStatus: "queued" | "running" | "latest" = "latest";
      let queuePosition: number | undefined;
      try {
        const response = await fetch(`/api/submissions/active?track=${track}`, {
          cache: "no-store",
        });
        const payload = (await response.json()) as RecoveryPayload;
        if (cancelled || pollGeneration.current !== generation) return;
        if (
          response.ok &&
          payload.status !== "none" &&
          payload.jobToken &&
          payload.proofDigest &&
          /^[0-9a-f]{64}$/.test(payload.proofDigest)
        ) {
          storedJob = {
            jobToken: payload.jobToken,
            proofDigest: payload.proofDigest,
          };
          recoveredStatus = payload.status === "queued" ? "queued" : "running";
          queuePosition = payload.queuePosition;
          storeActiveJob(storageKey, storedJob);
        }
      } catch {
        // Fall back to the remembered handle below.
      }
      if (cancelled || pollGeneration.current !== generation || !storedJob) return;
      setDigest(storedJob.proofDigest);
      setPhase(recoveredStatus === "queued" ? "queued" : "running");
      setMessage(
        recoveredStatus === "queued"
          ? `Recovered queued verification · position ${queuePosition ?? 1}.`
          : recoveredStatus === "running"
            ? "Recovered the active verification job. Reconnecting now."
            : "Loading your latest verification result.",
      );
      void poll(storedJob.jobToken, 0);
    };
    const restoreTimer = window.setTimeout(() => void restore(), 0);
    return () => {
      cancelled = true;
      restoreController.abort();
      window.clearTimeout(restoreTimer);
      pollController.current?.abort();
      pollGeneration.current += 1;
    };
  }, [poll, storageKey, track]);

  async function submit(event: React.FormEvent<HTMLFormElement>) {
    event.preventDefault();
    setLog("");
    setFeedback(null);
    setDigest("");
    setJobId("");
    setEvidenceUrl("");
    const normalizedSolution = solution.replace(/\r\n?/g, "\n").trim();
    const normalizedFlowTest = flowTestSource.replace(/\r\n?/g, "\n").trim();
    if (!project && normalizedSolution === normalizedFlowTest) {
      setPhase("error");
      setMessage(
        flowTestAvailable
          ? "This is the official noncompetitive test proof. Use ‘Run full flow test’ above; nothing was submitted and no daily slot was used."
          : "This is the official noncompetitive test proof, not a record improvement. Nothing was submitted and no daily slot was used.",
      );
      if (flowTestAvailable) {
        document
          .getElementById("verifier-flow-test")
          ?.scrollIntoView({ behavior: "smooth", block: "start" });
      }
      return;
    }
    if (!verifierConfigured) {
      setPhase("error");
      setMessage("The pinned verifier template is still being configured.");
      return;
    }
    const starterPlaceholders = solution.match(/^\s{2}sorry\s*$/gm)?.length ?? 0;
    if (!project && starterPlaceholders > 0) {
      setPhase("error");
      setMessage(
        `Replace the ${starterPlaceholders} starter sorry placeholder${starterPlaceholders === 1 ? "" : "s"} before verifying. Nothing was submitted, so no daily slot was used.`,
      );
      return;
    }
    if (!project && new Blob([solution]).size > MAX_FILE_BYTES) {
      setPhase("error");
      setMessage("Solution.lean exceeds the 2 MB source limit.");
      return;
    }

    pollController.current?.abort();
    pollGeneration.current += 1;
    setPhase("starting");
    setMessage("Uploading the proof and saving a private copy in the queue. Larger files can take longer.");
    const form = new FormData(event.currentTarget);
    const model = (form.get("model")?.toString() ?? "").trim();
    const harness = (form.get("harness")?.toString() ?? "").trim();
    try {
      const response = await fetch(`/api/submissions?track=${track}`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          id: form.get("id"),
          displayName: form.get("displayName")?.toString().trim() || github,
          score: {
            numerator: form.get("numerator"),
            denominator: form.get("denominator"),
          },
          summary: form.get("summary"),
          method: form.get("method"),
          model: model || null,
          harness: harness || null,
          ...(project ? await stageProject(project, setMessage) : { solution }),
          acceptLicense: form.get("acceptLicense") === "on",
        }),
      });
      const payload = (await response.json()) as StatusPayload;
      if (!response.ok || !payload.jobToken) {
        const requestId = response.headers.get("x-vercel-id");
        throw new Error(`${payload.message ?? "The verifier could not start."} (HTTP ${response.status})${requestId ? ` · Request ID ${requestId}` : ""}`);
      }
      const queued = payload.status === "queued";
      setPhase(queued ? "queued" : payload.stage === "allocation" ? "allocation" : "running");
      setDigest(payload.proofDigest ?? "");
      setJobId(payload.jobId ?? "");
      const receipt = queued
        ? `Upload sealed · queue position ${payload.queuePosition ?? 1}.`
        : payload.message ?? "Upload sealed. Formal verification is running.";
      const usage = payload.dailyUsed != null && payload.dailyLimit != null
        ? ` ${payload.dailyUsed}/${payload.dailyLimit} submissions used today.`
        : "";
      setMessage(receipt + usage);
      storeActiveJob(storageKey, {
        jobToken: payload.jobToken,
        proofDigest: payload.proofDigest ?? "",
      });
      void poll(payload.jobToken, 1_000);
    } catch (error) {
      setPhase("error");
      setMessage(error instanceof Error ? error.message : "The verifier could not start.");
    }
  }

  async function checkLayout() {
    if (!project || busy) return;
    setChecking(true);
    try {
      const parts = await stageProject(project, setLayout);
      const response = await fetch("/api/submissions/parts", {
        method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(parts),
      });
      const result = await response.json();
      if (!response.ok || result.status !== "layout-checked") throw new Error(result.message || "Could not check the ZIP.");
      setLayout(`ZIP checked · ${result.fileCount} files · ${result.sourceBytes.toLocaleString()} source bytes. No compilation or slot used.${result.starterPlaceholder ? " Replace the starter sorry placeholders before submitting." : ""}`);
    } catch (error) {
      setLayout(error instanceof Error ? error.message : "Could not check the ZIP. No slot used.");
    } finally { setChecking(false); }
  }

  async function loadFile(event: React.ChangeEvent<HTMLInputElement>) {
    const file = event.target.files?.[0];
    if (!file) return;
    event.target.value = "";
    setLayout("");
    if (file.name.toLowerCase().endsWith(".zip")) {
      if (file.size < 22 || file.size > 21_000_000) {
        setPhase("error");
        setMessage("Choose a ZIP of at most 21 MB containing up to 20 MB of Lean source.");
        return;
      }
      setProject(file);
      replaceEditorSource(solution, "Project selected. The server checks its contents before queue admission.");
      return;
    }
    if (!file.name.endsWith(".lean") || file.size > MAX_FILE_BYTES) {
      setPhase("error");
      setMessage("Choose one .lean source file no larger than 2 MB.");
      event.target.value = "";
      return;
    }
    setProject(null);
    replaceEditorSource(
      await file.text(),
      `${file.name} loaded into the source editor.`,
    );
  }

  function loadStarterTemplate(): void {
    setProject(null);
    replaceEditorSource(
      starterSource,
      "Starter loaded. Replace all three sorry placeholders before submitting.",
    );
  }

  return (
    <form className="direct-submission-form" onSubmit={submit}>
      <div className="submission-fields">
        <label>
          <span>Record name</span>
          <input name="id" required maxLength={80} pattern="[a-z0-9]([a-z0-9]|-)*" placeholder="your-bound-2026" disabled={busy} />
          <small>A short identifier for this record — lowercase letters, digits, and hyphens. It becomes the record’s URL and its entry in the public ledger, so pick something recognizable.</small>
        </label>
        <label>
          <span>Public name on the leaderboard <span className="optional">optional</span></span>
          <input name="displayName" maxLength={100} placeholder={github} disabled={busy} />
          <small>You can edit this public name later in your dashboard. Leave blank for @{github}, or enter the full name or pseudonym you want published alongside your handle if this proof is accepted.</small>
        </label>
        <label>
          <span>Exact numerator p</span>
          <input name="numerator" required maxLength={200} inputMode="numeric" pattern="[1-9][0-9]*" placeholder="672500704" disabled={busy} />
        </label>
        <label>
          <span>Exact denominator q</span>
          <input name="denominator" required maxLength={200} inputMode="numeric" pattern="[1-9][0-9]*" placeholder="1000000000" disabled={busy} />
        </label>
        <label className="field-wide">
          <span>Method</span>
          <input name="method" required minLength={3} maxLength={200} placeholder="Name the mathematical method" disabled={busy} />
        </label>
        <label>
          <span>AI model <span className="optional">optional</span></span>
          <input name="model" maxLength={80} placeholder="e.g. Claude Opus 4.8, GPT-5" disabled={busy} />
          <small>The model that produced the proof. Credited in the public record.</small>
        </label>
        <label>
          <span>Coding agent or harness <span className="optional">optional</span></span>
          <input name="harness" maxLength={80} placeholder="e.g. Claude Code, autoresearch" disabled={busy} />
          <small>Any agent or harness you used to generate or drive the proof.</small>
        </label>
        <label className="field-wide">
          <span>Summary</span>
          <textarea name="summary" required minLength={20} maxLength={1000} rows={4} placeholder="Describe the formal improvement and its mathematical idea." disabled={busy} />
          <small>Up to 1,000 characters. Model and harness attribution are stored separately.</small>
        </label>
      </div>

      <div className="lean-source-field">
        <div className="lean-source-heading">
          <div><FileCode2 size={20} /><span>{project ? "Lean project" : "Solution.lean"}</span></div>
          <div className="lean-source-actions">
            <button
              className="starter-picker"
              type="button"
              onClick={loadStarterTemplate}
              disabled={busy}
            >
              <FilePlus2 size={15} /> Use starter
            </button>
            <label className="file-picker">
              <Upload size={15} /> Choose .lean or .zip
              <input type="file" accept=".lean,.zip,application/zip,text/plain" onChange={loadFile} disabled={busy} />
            </label>
          </div>
        </div>
        {project ? <div className="selected-project">
          <strong>{project.name}</strong>
          <span>{project.size.toLocaleString()} bytes · ZIP archive</span>
          <p>Only this ZIP will be submitted. Its root must contain Solution.lean and all the local modules it imports.</p>
          <button type="button" className="starter-picker" disabled={busy} onClick={checkLayout}>Upload and check ZIP without submitting</button>
          <span role="status">{layout}</span>
          <button type="button" className="starter-picker" disabled={busy} onClick={() => {
            setProject(null);
            replaceEditorSource(solution, "Restored the single-file editor.");
          }}>Remove ZIP and return to editor</button>
        </div> : <>
        <textarea
          aria-label="Lean source"
          className="lean-editor"
          required
          value={solution}
          onChange={(event) => {
            const nextSolution = event.target.value;
            if (phase === "idle") {
              setSolution(nextSolution);
            } else {
              replaceEditorSource(nextSolution, "Source changed. Ready to verify again.");
            }
          }}
          placeholder="Paste the three complete Lean theorem declarations here…"
          spellCheck={false}
          disabled={busy}
        />
        <div className="source-meter">
          <span>{new Blob([solution]).size.toLocaleString()} / {MAX_FILE_BYTES.toLocaleString()} bytes</span>
          <span>Plain Lean source only</span>
        </div></>}
      </div>

      <p>Every admitted upload enters the encrypted maintainer archive, including failed attempts. The archive currently has no automatic expiry. <a className="text-link" href="/privacy">Privacy and data use</a></p>
      <label className="license-consent">
        <input name="acceptLicense" type="checkbox" required disabled={busy} />
        <span>If accepted, I authorize publication of all submitted Lean source files under Apache-2.0 with my GitHub login, submitted attribution and verification evidence.</span>
      </label>

      <div className={`verification-job-card ${phase}`} aria-live="polite">
        <div className="job-icon">
          {busy ? <LoaderCircle className="spin" size={23} /> : phase === "verified" ? <CheckCircle2 size={23} /> : <ShieldAlert size={23} />}
        </div>
        <div>
          <strong>{phase === "idle" ? "Ready for isolated verification" : phase === "starting" ? "Saving your submission" : phase === "allocation" ? "Requesting a worker" : phase === "staging" ? "Transferring proof files" : phase === "verified" ? "Kernel verified" : phase === "publication-blocked" ? "Verified · publication blocked" : phase === "superseded" ? "Verified against an older record" : phase === "rejected" ? feedback?.title ?? "Proof rejected" : phase === "error" ? "Submission unavailable" : phase === "queued" ? "Waiting in the verification queue" : "Verification running"}</strong>
          <p>{message || "Nothing is accepted until Lean and nanoda independently replay the proof."}</p>
          {jobId && <code>Job {jobId}</code>}
          {digest && <code>sha256:{digest}</code>}
          {evidenceUrl && <a href={evidenceUrl} target="_blank" rel="noreferrer">Open immutable evidence</a>}
        </div>
        <button className="button button-dark" type="submit" disabled={busy || (!project && !solution)}>
          {phase === "starting" ? "Sending…" : phase === "queued" ? "Queued…" : busy ? "Checking…" : "Submit competitive proof"}
        </button>
      </div>

      {phase === "rejected" && feedback && (
        <section className="verification-feedback" aria-label="Verifier diagnosis">
          <div className="verification-feedback-meta">
            <span>
              Failed at {feedbackStageLabels[feedback.stage] ?? "Verification"}
              {feedback.location
                ? ` · ${feedback.location.file}:${feedback.location.line}:${feedback.location.column}`
                : ""}
            </span>
            <code>{feedback.code}</code>
          </div>
          {excerpt && <><h4>First diagnostic in the retained output</h4><pre className="private-diagnostic">{excerpt}</pre></>}
          <h4>What to do next</h4>
          <p>{feedback.action}</p>
          <small>
            {feedback.retryable
              ? "The checker marked this as retryable infrastructure trouble; it is not a mathematical rejection."
              : "Change or diagnose the source before using another daily submission."}
          </small>
        </section>
      )}

      {log && <details className="verification-log"><summary>Technical verifier log (not published)</summary><pre>{log}</pre></details>}
    </form>
  );
}
