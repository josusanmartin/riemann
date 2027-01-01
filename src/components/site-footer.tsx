import Link from "next/link";
import { Github, ExternalLink } from "lucide-react";
import { BrandMark } from "@/components/brand-mark";
import { repositoryUrl } from "@/lib/site";

export function SiteFooter() {
  return (
    <footer className="site-footer">
      <div className="shell footer-grid">
        <div>
          <Link prefetch={false} className="brand footer-brand" href="/">
            <BrandMark className="brand-mark" />
            <span>Riemann <span className="brand-sub">zeta function</span></span>
          </Link>
          <p>Lean-verified bounds on the location and multiplicity of Riemann zeta zeros.</p>
          <p className="footer-note">Independent project, not affiliated with Anthropic or the authors of Zeta23.</p>
        </div>
        <div className="footer-links">
          <div>
            <span className="footer-label">Pages</span>
            <Link prefetch={false} href="/challenges">Challenges and leaderboards</Link>
            <Link prefetch={false} href="/privacy">Privacy and data use</Link>
            <Link prefetch={false} href="/proof-library">Proof library</Link>
            <Link prefetch={false} href="/methodology">Trust & verification</Link>
            <Link prefetch={false} href="/submit">Submit a proof</Link>
            <Link prefetch={false} href="/submissions">All submissions</Link>
            <Link prefetch={false} href="/changelog">Changelog</Link>
          </div>
          <div>
            <span className="footer-label">Source</span>
            <a href={repositoryUrl} target="_blank" rel="noreferrer">
              <Github size={14} /> GitHub
            </a>
            <a href="https://github.com/anthropics/zeta-23-lean" target="_blank" rel="noreferrer">
              Zeta23 <ExternalLink size={13} />
            </a>
            <a href="https://www.anthropic.com/research/riemann-zeta" target="_blank" rel="noreferrer">
              Anthropic article <ExternalLink size={13} />
            </a>
          </div>
        </div>
      </div>
      <div className="shell footer-bottom">
        <span>Records are ordered by exact arithmetic; every published bound has a machine-checked proof.</span>
        <span>MIT site · Apache-2.0 submissions</span>
      </div>
    </footer>
  );
}
