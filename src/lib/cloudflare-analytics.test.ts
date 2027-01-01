import { describe, expect, it } from "vitest";
import { allowAnalytics, beaconEndpoint, beaconSrc, siteToken } from "./cloudflare-analytics";
import { contentPolicy } from "./content-policy";

const origin = "https://www.riemannzeta.fun";
describe("Cloudflare Web Analytics", () => {
  it("measures only the production hostname", () => {
    expect(allowAnalytics(origin, {})).toBe(true);
    for (const other of ["http://localhost:3000", "https://staging.riemannzeta.fun", "https://preview.vercel.app",
      "https://www.riemannzeta.fun.example.org", "http://www.riemannzeta.fun"]) {
      expect(allowAnalytics(other, {})).toBe(false);
    }
    expect(siteToken).toMatch(/^[a-f0-9]{32}$/);
  });
  it("respects browser privacy choices and skips automated visits", () => {
    for (const browser of [{doNotTrack:"1"},{globalPrivacyControl:true},{connection:{saveData:true}},{webdriver:true}]) {
      expect(allowAnalytics(origin,browser)).toBe(false);
    }
  });
  it("limits the two Cloudflare destinations to public pages", () => {
    const policy = contentPolicy(undefined, true);
    expect(policy.split(";").find(s=>s.trim().startsWith("script-src "))).toContain(beaconSrc);
    expect(policy.split(";").find(s=>s.trim().startsWith("connect-src "))).toContain(beaconEndpoint);
    expect(contentPolicy()).not.toContain("cloudflareinsights.com");
    expect(contentPolicy("nonce",true)).not.toContain("cloudflareinsights.com");
    expect(contentPolicy("nonce",true)).toContain("'strict-dynamic'");
  });
});
