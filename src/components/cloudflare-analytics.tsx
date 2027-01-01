"use client";

import { useEffect } from "react";
import { allowAnalytics, beaconSrc, siteToken } from "@/lib/cloudflare-analytics";

export function CloudflareAnalytics() {
  useEffect(() => {
    if (!allowAnalytics(location.origin, navigator) || document.querySelector("script[data-cf-beacon]")) return;
    const script = document.createElement("script");
    script.type = "module";
    script.src = beaconSrc;
    script.referrerPolicy = "strict-origin";
    script.dataset.cfBeacon = JSON.stringify({ token: siteToken });
    document.body.appendChild(script);
  }, []);
  return null;
}
