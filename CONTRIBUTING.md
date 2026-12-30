# Contributing a new formal record

The formal leaderboard has one objective: maximize the unconditional critical-line constant while preserving the exact counting functions and theorem shape.

## Scored theorem

For a submitted exact rational `κ = p/q`, the verifier generates these declarations from trusted templates:

```lean
theorem candidate_strict_improvement :
    currentRecordKappa < candidateKappa

theorem candidate_critical_line_bound :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Ncount T (2 * T) : ℝ) ≤ N0star T (2 * T)

theorem candidate_critical_line_bound_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Ncount 0 T : ℝ) ≤ N0star 0 T
```

`Ncount` counts nontrivial zeros with multiplicity. `N0star` counts distinct zeros on the critical line. The statement has no Riemann-hypothesis assumption and no candidate-controlled hypotheses.

## Direct submission

Sign in with GitHub at `/submit`. Supply a public display name, method, summary, exact numerator and denominator, and either `Solution.lean` or a source ZIP. You may also name the AI model and coding harness; these are optional structured attribution fields and do not affect scoring. Scores are positive integers encoded as strings:

```json
"score": {
  "numerator": "672500704",
  "denominator": "1000000000"
}
```

Floating-point scores are rejected. The dashboard decimal is derived from the exact rational.

Start from the downloadable [`Solution.lean` template](https://www.riemannzeta.fun/templates/Solution.lean), also checked in at `submissions/example/proof/Solution.lean`. Keep all three theorem names and statements unchanged, replace all three `sorry` placeholders, and import any helper modules. The form supplies the exact numerator and denominator used to generate `candidateKappa`.

The authenticated GitHub login becomes `author.github`; it cannot be supplied or overridden in the request body. The trusted server also generates the manifest, fixed proof path, theorem names, track, and Apache-2.0 license declaration. [Download a project starter](https://www.riemannzeta.fun/templates/project?track=critical-line) or choose a board at /submit. Project.zip must put Solution.lean at the root with only its direct and transitive local Lean imports. Use plain UTF-8 sources in your own namespace, such as MyProof/Bounds.lean. Omit build files, binaries and hidden files. Each path component starts with an ASCII letter and contains only letters, digits, underscores and apostrophes. The full path limit is 240 characters. Maximum 1,000 files including the entry point, 2 MB each, 20 MB total after extraction, 21 MB uploaded ZIP. All modules share the six-hour budget per attempt.

Run `riemann submit Project.zip --metadata candidate.json --dry-run` for metadata and ZIP header checks. Run `riemann check-project Project.zip` to upload the ZIP and check layout and sizes without starting a worker or using a slot. Use `--accept-license` in place of `--dry-run` to submit the full project. Pass the correct `--track` to both commands. The server validates source contents before admission. The worker checks dependencies and compiles inside the isolated job. Compilation errors, missing modules and cycles consume a slot after admission.

The [agent submission guide](https://www.riemannzeta.fun/submit/agent) provides a standalone Node.js CLI, sample metadata, offline validation, submission receipts, and status polling. Agents can also read the [Markdown guide](https://www.riemannzeta.fun/agent-guide.md). Run `node riemann.mjs login` to approve the CLI in your existing website account, or use `login --manual` on a remote agent. The scoped session lasts 24 hours. A dedicated GitHub user token remains available for existing API integrations. Status requests carry the job handle in the X-Verification-Job header.

Single-file uploads send JSON with `Content-Type: application/json`. The complete JSON-encoded
request is limited to 4 MB (including escaping); the decoded Lean source is
separately limited to 2 MB. Both limits are enforced on actual bytes, including
requests without a `Content-Length` header.

The service accepts at most **five admitted uploads per GitHub account per UTC calendar day**, resetting at **00:00 UTC**. An input rejected before durable queue admission does not count toward the daily limit. Encrypted project parts may remain with GitHub after the 30-minute upload receipts expire. Admission reserves a slot. A provider setup failure before the proof is staged releases that slot. Proof errors, kernel rejections, verification timeouts and successful runs count. Competitive jobs start on a 16 GB worker with a 12 GiB verifier limit. A kernel-confirmed out-of-memory kill triggers one retry on a 32 GB worker with a 28 GiB limit. The retry keeps the same proof, queue position and daily slot. Admitted uploads run in order within each leaderboard. Three sandboxes can verify concurrently, one per leaderboard. At most one can be a 32 GB retry. Other uploads remain in the encrypted queue until their turn. Refreshing the page does not change order or reset the limit.

Every admitted manifest and exact Lean source is retained indefinitely in a gzip-compressed, AES-256-GCM encrypted maintainer archive, including rejected, timed-out, and infrastructure-failed attempts. Archive ciphertext is committed atomically with queue admission; plaintext rejected source is not published. A proof that passes is also published under Apache-2.0 as immutable public evidence. The form states this retention boundary before submission.

The browser cannot modify the challenge contract, generated theorem templates, record data, lockfiles, verifier, dependency pins, or publication logic. Infrastructure changes use the repository's ordinary development process and never receive a formal score.

## Acceptance

A submission becomes a formal record when all of the following hold automatically:

1. Its authenticated fields and server-generated manifest validate.
2. Comparator proves exact equality with the trusted generated statements.
3. On RH-enabled boards the worker links the proof of RH, checks the exact Mathlib RH statement and audits all four targets for the three permitted axioms `propext`, `Classical.choice` and `Quot.sound`.
4. Lean accepts the exported proof.
5. The independent nanoda kernel accepts the proof.
6. `candidate_strict_improvement` proves the rational exceeds the exact current record.
7. Both dyadic and cumulative critical-line theorems pass.

Human review is welcome but is not a formal-record prerequisite. A result without a complete machine proof may be discussed in an issue, but it cannot change the displayed record.

## Optional independent review

After formal acceptance, a maintainer may attach an `independentReview` entry to the trusted ledger when a public review identifies its reviewer, date, evidence URL, and summary. The dashboard renders that as a separate **Expert reviewed** badge. It is never read by the score comparator or promotion decision, and the default for every machine-promoted record is `null`.

Review metadata is a separate infrastructure change. It is never accepted from the scored upload.

## Security

Lean elaboration executes contributor-controlled metaprograms. Never run an unfamiliar proof directly on a workstation with credentials. Authoritative verification runs without repository secrets or network access in a resource-limited Boat worker. See [SECURITY.md](SECURITY.md).

## Test the verifier

The operator flow test submits the fixed 2/3 proof against the 1/3 test incumbent through the same production worker. Its receipt stays outside the competitive ranking. To qualify a new runtime against the archived 85.4225% upload, use the **Qualify the compact verifier** workflow. On Cubicle, supply a short-lived Actions secret named `RIEMANN_CUBICLE_QUALIFICATION_KEY` and the organization name. Revoke this separate key after the test. Each launch uses a paid worker. The GitHub runner allows 355 minutes for this manual test. Competitive jobs run independently of GitHub-hosted runners. [Worker build and local replay](boat/compact/README.md).

## Research evidence

The site has separate competitive tracks for distinct zeros on the critical line and simple zeros. Multi-file projects, larger dependencies and results checked in a different environment can be shared through the **Research evidence** issue form. Include a full source commit or archive digest, dependency pins, assumptions and replay instructions.

Promotion to the competitive leaderboard requires an official verification of the unconditional statements.

## On-demand verification with Cubicle

Set `RIEMANN_VERIFIER_PROVIDER=cubicle` for competitive submissions and operator tests. Use a dedicated organization key with write scope, desktop access disabled and an expiry. Its scope includes other boxes in that organization. Keep unrelated workloads and credentials separate. Set `RIEMANN_CUBICLE_ORG` and `RIEMANN_CUBICLE_API_KEY` as production secrets. To install or rotate these via the release workflow, temporarily set both as Actions secrets, run the production workflow with `sync_cubicle_key`, verify the deployed provider and remove the temporary copies. Set `RIEMANN_SYNC_CUBICLE=1` only during an initial cutover on push. Clear it immediately after that deployment.

Each new Ubuntu CI worker starts from a clean image with no attached environment, snapshot or fork. The verifier checks the organization, role, job, revision, size and digest before sending source, then compares the checkout marker. The signed callback carries no verdict. The server reads the sealed receipt independently. The six-hour check allows twenty additional minutes of worker overhead. The service deletes finished boxes and sweeps abandoned ones. Idle pause is a backstop, not a deletion mechanism.

For rollback, select `RIEMANN_VERIFIER_PROVIDER=boat` after the queue drains and redeploy. Keep the prior provider configured until outstanding receipts have been collected. The website and the encrypted Git-backed FIFO remain on their existing services. A waiting competitive proof has a logical job ID. The oldest eligible job on each leaderboard can provision its own VM. A job-specific signed notification wakes the website when a competitive receipt is ready. The website fetches that receipt from the worker assigned to the job. Status polling and the scheduled sweep resume interrupted provisioning and recover missed notifications. Boat automatically stops an orphaned worker after 6 hours 20 minutes.

Create the Boat environment `riemann-production` with **Safe for third parties** enabled. Restrict its expiring API key to this environment and the actions `sandbox.create`, `sandbox.read`, `sandbox.stop`, `file.read`, and `file.write`. Set the GitHub Actions secret `RIEMANN_BOAT_API_KEY` and the repository variable `RIEMANN_VERIFIER_PROVIDER`. Dispatch **Deploy production website** on main with `sync_boat_key` enabled to put the key in the production project's sensitive environment. Rotate the key before expiry. Use these settings only for Boat fallback.

Each worker boots from a fixed site commit and fetches the pinned toolchains and libraries. It receives only the submitted files, with snapshots and provider monitoring disabled. One isolated account compiles and exports the submission. A separate checker account compares the sealed export with the trusted reference and runs both kernels. The supervisor seals the receipt, and the website checks the archived source digest, statement, axiom and kernel evidence before promotion.

## Challenge directory and records

The Challenges directory links each mathematical question to its rules and ledger. The distinct-zero board keeps its original URLs. The simple-zero board lives at `/challenges/simple-zeros`. Its Xu formalization page accepts a pinned project for manual review of the cumulative theorem. A reviewed project can also compete by submitting a proof of both interval statements to the ranked verifier.

Use the same `?track=` value on `/api/leaderboard` and `/api/submissions`. The current boards are `critical-line`, `simple-zeros`, `simple-or-double`, `second-moment` and `simple-on-line`. Discover their exact thresholds at `/api/challenges`. Omitting the parameter selects the original distinct-zero board. A board with no accepted entries returns `current: null` and an exact `entryThreshold`. All boards share a durable queue and a daily quota per account. Up to three workers can run concurrently on different boards, including at most one large retry.

On `simple-on-line`, prove a lower bound for `Zeta23.N0simple` relative to `Zeta23.Ncount` in both windows. The verifier omits the supplied RH module and audits only the three candidate declarations. Use `riemann library --track simple-on-line` for the dyadic transfer example. The opening threshold is 1669159/2478195. Yi Liu’s >67.388236% is a research target.

The selected track travels in the signed upload’s manifest, trusted reference selection, queue entry and verifier attestation. Older receipts belong to the original competition. All tracks use the original three verifier declaration names for compatibility. The fixed Lean statements specify the count for the selected board. On the second-moment board the score is the reciprocal of the upper bound. Promotion compares the candidate with its own track’s incumbent, then appends the evidence and record to the shared ledger. Score comparisons, ranks and history are per track.

Before assigning a competitive worker, the queue checks that leaderboard’s current record. If the record advanced, the verifier compares the archived claim by exact rational arithmetic. A higher claim keeps its slot and is replayed from the revision containing the new incumbent. Equal and lower claims are skipped. The original Lean source must prove strict improvement against the generated target and pass both kernel checks.

## Communicating theorem imports

Share `/proof-library` with participants. The submission page and agent guide link to it. The page and `/api/proof-library` use the same reviewed entries in `data/proof-library.json`; the default API response includes ranked imports only. Experimental record modules are opt-in at `?status=pilot`. CI checks the ranked example signatures in the pinned environment and verifies pilot attribution sources against accepted records.

Before supporting ranked record imports, pin the original evidence commit, source SHA-256, theorem statements, attribution, license, Lean/Mathlib/verifier revisions and all transitive module versions. Build compiled modules from those sources in an isolated verifier. Provide only operator-built, hash-verified objects through the worker’s read-only import path. Require a valid follow-on and negative controls under the released dual-kernel verifier. Include the exact dependency lock and compiled hashes in the new submission’s receipt. Expose a module as ranked only once that worker release is live. The catalog itself grants no execution or import permissions.

Publish revisions under distinct versions. If a module is withdrawn, remove it from current availability and preserve the immutable sources, lock and evidence for previously accepted results.
