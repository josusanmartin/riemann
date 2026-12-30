import type { MetadataRoute } from "next";
import { siteUrl } from "@/lib/site";
import { boardIds } from "@/lib/challenge";
import { competitions } from "@/lib/competitions";
import { records } from "@/lib/records";

export default function sitemap(): MetadataRoute.Sitemap {
  const routes = ["", "/changelog", "/privacy", "/proof-library", "/challenges", ...boardIds.map(id => competitions[id].board).filter(path => path.startsWith("/challenges/")), "/challenges/simple-on-line", "/challenges/simple-zeros/xu", "/challenge", "/methodology", "/submit", "/submit/agent", "/submissions", ...records.map((record) => `/submissions/${record.id}`)];
  return routes.map((route) => ({ url: `${siteUrl}${route}`, changeFrequency: route === "" ? "daily" : "weekly", priority: route === "" ? 1 : 0.7 }));
}
