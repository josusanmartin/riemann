"use client";
import { useState } from "react";
import { Copy, Check } from "lucide-react";
import styles from "./ledger.module.css";

export function ScoreCopy({ value, label }: { value: string; label: string }) {
  const [message,setMessage] = useState("");
  async function copy() {
    if (message === value) { setMessage(""); return; }
    try {
      await navigator.clipboard.writeText(value);
      setMessage("Copied");
      window.setTimeout(() => setMessage(""), 2000);
    } catch { setMessage(value); }
  }
  return <span className={styles.copy}>
    <button type="button" onClick={copy} title={`Copy ${value}`} aria-label={`Copy exact bound for ${label}`}>
      {message === "Copied" ? <Check size={15}/> : <Copy size={14}/>}
    </button>
    <span role="status">{message}</span>
  </span>;
}
