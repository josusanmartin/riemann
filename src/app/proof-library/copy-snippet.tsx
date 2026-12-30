"use client";
import { useState } from "react";
import { Copy, Check } from "lucide-react";
import styles from "./library.module.css";

export function CopySnippet({ text, label }: { text: string; label: string }) {
  const [copied, setCopied] = useState(false);
  const [manual, setManual] = useState(false);
  async function copy() {
    try {
      await navigator.clipboard.writeText(text);
      setCopied(true);
      window.setTimeout(() => setCopied(false), 2000);
    } catch { setManual(!manual); }
  }
  return <div className={styles.copy}>
    <button type="button" aria-label={`Copy ${text}`} onClick={copy}>
      {copied ? <Check size={14}/> : <Copy size={14}/>}
      <span aria-live="polite">{copied ? "Copied" : label}</span>
    </button>
    {manual && <textarea aria-label="Select and copy Lean code" readOnly value={text} onFocus={e => e.currentTarget.select()} />}
  </div>;
}
