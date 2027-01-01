"use client";

import Link from "next/link";
import { Github, LogOut } from "lucide-react";
import { useState, useEffect } from "react";
import { signOutFromGitHub } from "@/lib/auth-actions";
import { BrandMark } from "@/components/brand-mark";
import { MobileMenu } from "@/components/mobile-menu";

const primaryLinks = [
  { href: "/challenges", label: "Challenges" },
  { href: "/methodology", label: "Verification" },
  { href: "/submit", label: "Submit" },
  { href: "/changelog", label: "Changelog" },
];

export function SiteHeader() {
  const [viewer,setViewer] = useState<{login:string;admin:boolean} | null>(null);
  useEffect(() => {
    const controller = new AbortController();
    async function refresh() {
      try {
        const response = await fetch("/api/viewer", {
          cache: "no-store", signal: controller.signal, redirect: "error",
        });
        if (response.ok) setViewer(await response.json());
      } catch {
        // Public navigation stays available when the private session is offline.
      }
    }
    void refresh();
    const restore = (event: PageTransitionEvent) => { if (event.persisted) void refresh(); };
    window.addEventListener("pageshow", restore);
    return () => {
      controller.abort();
      window.removeEventListener("pageshow", restore);
    };
  }, []);
  const navigation = [...primaryLinks, { href: "/dashboard", label: "Dashboard" }];
  if (viewer?.admin) {
    navigation.push({ href: "/admin", label: "Admin" });
  }

  return (
    <header className="site-header">
      <div className="shell header-inner">
        <Link prefetch={false} className="brand" href="/" aria-label="Riemann zeta function, home">
          <BrandMark className="brand-mark" />
          <span>Riemann <span className="brand-sub">zeta function</span></span>
        </Link>

        <nav className="desktop-nav" aria-label="Primary navigation">
          {navigation.map((item) => (
            <Link prefetch={false} key={item.href} href={item.href}>
              {item.label}
            </Link>
          ))}
        </nav>

        <div className="header-auth">
          {viewer ? (
            <>
              <span className="user-handle">
                @{viewer.login}
              </span>
              <form action={signOutFromGitHub} onSubmit={() => setViewer(null)}>
                <button className="icon-button" type="submit" aria-label="Sign out">
                  <LogOut size={16} />
                </button>
              </form>
            </>
          ) : (
            <Link prefetch={false} className="button button-small button-dark" href="/signin">
              <Github size={16} />
              Sign in
            </Link>
          )}
        </div>

        <MobileMenu items={navigation} />
      </div>
    </header>
  );
}
