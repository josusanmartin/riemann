import { readSections, readSources } from "@/lib/public-reads";

// Vercel Observability already counts CDN requests by path. Prebuild every
// allowed path so a read needs no function, database write or external tracker.
export const dynamic = "force-static";
export const dynamicParams = false;
export function generateStaticParams() {
  return readSections.flatMap(section => readSources.map(source => ({section,source})));
}

export function GET() {
  return new Response("ok", { headers: {
    "Content-Type":"text/plain; charset=utf-8",
    "Cache-Control":"public, max-age=0, must-revalidate",
    "Vercel-CDN-Cache-Control":"public, s-maxage=86400",
    "X-Robots-Tag":"noindex, nofollow",
  } });
}
