// Fixed categories only. No path, record slug, user input, or referring host
// is copied into the aggregate counter URL.
const sections = {
  "/": "home",
  "/challenges": "challenges",
  "/challenge": "rules",
  "/challenges/simple-zeros": "simple-zeros",
  "/challenges/simple-or-double": "simple-or-double",
  "/challenges/simple-on-line": "simple-on-line",
  "/challenges/second-moment": "second-moment",
  "/challenges/simple-zeros/xu": "xu",
  "/submissions": "archive",
  "/proof-library": "library",
  "/methodology": "methodology",
  "/changelog": "changelog",
  "/submit/agent": "cli",
} as const;

export const readSections = [...Object.values(sections), "proof"];
export const readSources = ["direct", "search", "social", "referral", "internal"];

export function publicSection(path: string) {
  if (Object.hasOwn(sections, path)) return sections[path as keyof typeof sections];
  return /^\/submissions\/[a-z0-9-]{1,80}$/.test(path) ? "proof" : null;
}

export function sourceGroup(referrer: string, origin: string) {
  if (!referrer) return "direct";
  try {
    const {hostname, origin: from, protocol} = new URL(referrer);
    if (!["http:","https:"].includes(protocol)) return "direct";
    if (from === origin) return "internal";
    if (/(^|\.)(google\.[a-z.]+|bing\.com|duckduckgo\.com|search\.yahoo\.com|baidu\.com)$/.test(hostname)) return "search";
    if (/(^|\.)(t\.co|x\.com|twitter\.com|linkedin\.com|reddit\.com|facebook\.com|bsky\.app|news\.ycombinator\.com)$/.test(hostname)) return "social";
    return "referral";
  } catch { return "direct"; }
}
