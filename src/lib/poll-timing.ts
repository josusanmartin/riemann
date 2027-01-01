export const STATUS_POLL_MS = 60_000;

// A hidden tab never starts a status request. A missed interval becomes one
// immediate check on return. Keep server-requested backoff and clean up on exit.
export function waitForVisiblePoll(delayMs: number, signal: AbortSignal): Promise<boolean> {
  return new Promise(resolve => {
    if (signal.aborted) return resolve(false);
    const due = Date.now() + delayMs;
    let timer: number | undefined;
    function finish(ready: boolean) {
      window.clearTimeout(timer);
      document.removeEventListener("visibilitychange", schedule);
      signal.removeEventListener("abort", cancel);
      resolve(ready);
    }
    function cancel() { finish(false); }
    function schedule() {
      window.clearTimeout(timer);
      if (document.hidden) return;
      const remaining = due - Date.now();
      if (remaining <= 0) finish(true);
      else timer = window.setTimeout(schedule, remaining);
    }
    signal.addEventListener("abort", cancel, { once: true });
    document.addEventListener("visibilitychange", schedule);
    schedule();
  });
}
