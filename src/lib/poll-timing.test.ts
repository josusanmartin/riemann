import { afterEach, beforeEach, expect, it, vi } from "vitest";
import { STATUS_POLL_MS, waitForVisiblePoll } from "./poll-timing";

const page = Object.assign(new EventTarget(), { hidden: false });
function hide(hidden:boolean) {
  page.hidden = hidden;
  page.dispatchEvent(new Event("visibilitychange"));
}
beforeEach(() => {
  vi.useFakeTimers();
  page.hidden = false;
  vi.stubGlobal("document",page);
  vi.stubGlobal("window",globalThis);
});
afterEach(() => {vi.useRealTimers();vi.unstubAllGlobals();});

it("checks at most once a minute during a long run",async()=>{
  const controller = new AbortController();
  const result = vi.fn();
  const done = waitForVisiblePoll(STATUS_POLL_MS,controller.signal).then(result);
  await vi.advanceTimersByTimeAsync(59999);
  expect(result).not.toHaveBeenCalled();
  await vi.advanceTimersByTimeAsync(1);
  await done;
  expect(result).toHaveBeenCalledExactlyOnceWith(true);
});

it("suspends while hidden and coalesces missed checks on return",async()=>{
  const result = vi.fn();
  const done = waitForVisiblePoll(STATUS_POLL_MS,new AbortController().signal).then(result);
  hide(true);
  await vi.advanceTimersByTimeAsync(3600000);
  expect(result).not.toHaveBeenCalled();
  expect(vi.getTimerCount()).toBe(0);
  hide(false);
  await done;
  hide(true);hide(false);
  expect(result).toHaveBeenCalledExactlyOnceWith(true);
});

it("protects the retry deadline and cancels work on unmount",async()=>{
  const controller = new AbortController();
  hide(true);
  const done=waitForVisiblePoll(90000,controller.signal);
  await vi.advanceTimersByTimeAsync(50000);
  hide(false);
  expect(vi.getTimerCount()).toBe(1);
  controller.abort();
  expect(await done).toBe(false);
  expect(vi.getTimerCount()).toBe(0);
});
