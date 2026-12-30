"use client";
import { useState } from "react";
import { Copy, Check } from "lucide-react";

import { competitions } from "@/lib/competitions";
import type { CompetitionTrack } from "@/lib/challenge";

export function CopyAgentInstructions({ track }: { track: CompetitionTrack }) {
  const starter = competitions[track].starter;
  const instructions = `Use the open-source Riemann CLI to submit my Lean proof to the ${track} leaderboard and track the verdict. ${track === "simple-on-line" ? "Use Zeta23.N0simple in both windows without importing Main. " : ""}Pass --track ${track} to both riemann record and riemann submit, including the dry-run. Run riemann library --track ${track} for ranked imports and worked Lean examples before writing new lemmas. For a multi-file proof put Solution.lean and its imported Lean modules in Project.zip and use that ZIP as the submit argument. Download the project starter at https://www.riemannzeta.fun/templates/project?track=${track}. Get the single-file starter at https://www.riemannzeta.fun${starter}. Follow https://www.riemannzeta.fun/agent-guide.md?track=${track} for login, metadata and polling.`;
  const [state, setState] = useState<"ready" | "copied" | "manual">("ready");
  async function copy() {
    try {
      await navigator.clipboard.writeText(instructions);
      setState("copied");
    } catch { setState("manual"); }
  }
  const Icon = state === "copied" ? Check : Copy;
  return <>
    <button className="agent-copy" type="button" onClick={copy}>
      <Icon aria-hidden="true" size={16} /><span aria-live="polite">{state === "copied" ? "Instructions copied" : "Copy agent instructions"}</span>
    </button>
    {state === "manual" && <label className="agent-copy-fallback">Select and copy these instructions
      <textarea readOnly value={instructions} rows={3} onFocus={event => event.target.select()} />
    </label>}
  </>;
}
