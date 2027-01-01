// The Web Analytics site token is public and grants no dashboard or API access.
export const beaconSrc = "https://static.cloudflareinsights.com/beacon.min.js";
export const beaconEndpoint = "https://cloudflareinsights.com/cdn-cgi/rum";
export const siteToken = "b354dbb6affc4a42a9cb8abf0a4befcd";

type Preferences = {
  doNotTrack?: string | null;
  globalPrivacyControl?: boolean;
  connection?: { saveData?: boolean };
  webdriver?: boolean;
};

export function allowAnalytics(origin: string, browser: Preferences) {
  return origin === "https://www.riemannzeta.fun" &&
    browser.doNotTrack !== "1" && !browser.globalPrivacyControl &&
    !browser.webdriver && !browser.connection?.saveData;
}
