import { SiteDocument } from "../site-document";
import { CloudflareAnalytics } from "@/components/cloudflare-analytics";
export { metadata, viewport } from "../site-document";

// A separate root layout makes leaving the public area a full document
// navigation. The analytics runtime cannot persist into private routes.
export default function PublicLayout({ children }: { children: React.ReactNode }) {
  return <SiteDocument>
    {children}
    {process.env.NODE_ENV === "production" && <CloudflareAnalytics />}
  </SiteDocument>;
}
