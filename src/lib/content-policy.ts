import { beaconSrc, beaconEndpoint } from "./cloudflare-analytics";

export function contentPolicy(nonce?: string, analytics = false) {
  const publicBeacon = analytics && !nonce;
  const development = process.env.NODE_ENV === "development";
  const scripts = nonce ? `'nonce-${nonce}' 'strict-dynamic' 'self'` : "'self' 'unsafe-inline'";
  return [
    "default-src 'self'", "object-src 'none'", "base-uri 'none'", "frame-ancestors 'none'",
    "form-action 'self' https://github.com", "img-src 'self' data:", "font-src 'self'",
    "style-src 'self' 'unsafe-inline'",
    // Next extracts its nonce from the first directive prefixed with script-src.
    `script-src ${scripts}${publicBeacon ? " " + beaconSrc : ""}${development ? " 'unsafe-eval'" : ""}`,
    "script-src-attr 'none'",
    `connect-src 'self'${development ? " ws: wss:" : ""}${publicBeacon ? " " + beaconEndpoint : ""}`,
  ].join("; ");
}
