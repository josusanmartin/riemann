"use client";

import { useActionState, useState } from "react";
import Link from "next/link";
import { savePublicName } from "./credit-action";
import styles from "./public-name.module.css";

type Props = { jobId: string; recordId: string; title: string; name: string; handle: string };

export function PublicNameForm({ jobId, recordId, title, name, handle }: Props) {
  const [value, setValue] = useState(name);
  const [state, submit, pending] = useActionState<{ name?: string; error?: string }, FormData>(
    async (prior: { name?: string; error?: string }, form: FormData) => {
      const result = await savePublicName(jobId, prior.name ?? name, form);
      if (result.name) setValue(result.name);
      return { name: result.name ?? prior.name, error: result.error };
    }, {});
  const current = state.name ?? name;
  return <form id="edit-name" action={submit} className={styles.form}>
    <div className={styles.header}>
      <strong>{title}</strong>
      <Link href={`/submissions/${recordId}`} className="text-link">View record →</Link>
    </div>
    <p className={styles.record}>{recordId}</p>
    <label htmlFor="public-credit">Public name on this submission</label>
    <div className={styles.controls}>
      <input id="public-credit" name="name" required maxLength={100} disabled={pending}
        aria-describedby="credit-help" value={value} onChange={event => setValue(event.target.value)} />
      <button className="button button-dark" disabled={pending || !value.trim() || value.trim() === current}>
        {pending ? "Saving…" : "Save name"}
      </button>
    </div>
    <button className={styles.handle} type="button" disabled={pending || value === handle} onClick={() => setValue(handle)}>
      Use GitHub handle ({handle})
    </button>
    <p id="credit-help">Use your name, a pseudonym or your handle. This changes only the public credit for this record. Your GitHub login, proof, score, URL and original verification evidence stay the same.</p>
    {state.error ? <p role="alert">{state.error}</p> : state.name && value === current &&
      <p role="status">Saved as <strong>{current}</strong>. Cached previews may take a few minutes to update.</p>}
  </form>;
}
