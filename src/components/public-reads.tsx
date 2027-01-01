"use client";
import { usePathname } from "next/navigation";
import { useEffect, useRef } from "react";
import { publicSection, sourceGroup } from "@/lib/public-reads";

export function PublicReads() {
  const pathname = usePathname();
  const firstPath = useRef(pathname);
  const navigated = useRef(false);
  useEffect(() => {
    if (pathname !== firstPath.current) navigated.current = true;
    const section = publicSection(pathname);
    const browser = navigator as Navigator & { globalPrivacyControl?:boolean; connection?:{saveData?:boolean} };
    if (!section || browser.doNotTrack === "1" || browser.globalPrivacyControl ||
        browser.webdriver || browser.connection?.saveData) return;
    const source = navigated.current ? "internal" : sourceGroup(document.referrer, location.origin);
    let timer: number | undefined;
    function schedule() {
      window.clearTimeout(timer);
      if (document.visibilityState !== "visible") return;
      timer = window.setTimeout(() => {
        if (document.visibilityState !== "visible" || location.pathname !== pathname) return;
        document.removeEventListener("visibilitychange",schedule);
        void fetch(`/reads/${section}/${source}`,{
          credentials:"omit",referrerPolicy:"no-referrer",redirect:"error",cache:"no-store",
        }).catch(()=>{ /* Aggregate counts are best effort. Never retry. */ });
      },2000);
    }
    document.addEventListener("visibilitychange",schedule);
    schedule();
    return () => {
      window.clearTimeout(timer);
      document.removeEventListener("visibilitychange",schedule);
    };
  },[pathname]);
  return null;
}
