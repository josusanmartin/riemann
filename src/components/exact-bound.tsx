"use client";

import { useState } from "react";
import { Copy } from "lucide-react";
import type { RecordEntry } from "@/lib/challenge";
import styles from "./exact-bound.module.css";

type Props = Pick<RecordEntry, "exactRational" | "exactExpression">;

export function ExactBound({ exactRational, exactExpression }: Props) {
  const value = exactRational
    ? `${exactRational.numerator}/${exactRational.denominator}`
    : exactExpression;
  const [message, setMessage] = useState("");

  async function copy() {
    try {
      await navigator.clipboard.writeText(value);
      setMessage("Copied");
    } catch {
      setMessage("Expand and select the value to copy it manually.");
    }
  }

  return (
    <div className={styles.bound}>
      <details>
        <summary>Exact {exactRational ? "fraction" : "expression"}</summary>
        <code>{value}</code>
      </details>
      <button type="button" onClick={copy} aria-label="Copy exact bound">
        <Copy size={14} aria-hidden="true" /> Copy
      </button>
      <span role="status">{message}</span>
    </div>
  );
}
