import { contentPolicy } from "./src/lib/content-policy";
import type { NextConfig } from "next";

const securityHeaders = [
  {
    key: "Content-Security-Policy",
    value: contentPolicy(),
  },
  { key: "Cross-Origin-Opener-Policy", value: "same-origin" },
  { key: "Cross-Origin-Resource-Policy", value: "same-origin" },
  { key: "Origin-Agent-Cluster", value: "?1" },
  { key: "X-DNS-Prefetch-Control", value: "off" },
  { key: "X-Content-Type-Options", value: "nosniff" },
  { key: "X-Frame-Options", value: "DENY" },
  { key: "X-Permitted-Cross-Domain-Policies", value: "none" },
  { key: "Referrer-Policy", value: "strict-origin" },
  {
    key: "Permissions-Policy",
    value: "camera=(), microphone=(), geolocation=(), browsing-topics=()",
  },
  {
    key: "Strict-Transport-Security",
    value: "max-age=63072000; includeSubDomains; preload",
  },
];

const trustedPromotionRuntimeFiles = [
  "publication-material.bin",
  "tsconfig.json",
  ".github/workflows/build-e2b-template.yml",
  ".github/workflows/verifier-smoke.yml",
  "challenge/**/*",
  "boat/verify-job.sh",
  "boat/compact/**/*",
  ".github/workflows/build-compact-runtime.yml",
  "data/**/*",
  "e2b/**/*",
  "package.json",
  "package-lock.json",
  "scripts/**/*",
  "src/lib/**/*",
];

const verifierTemplateBuildFiles = [
  ...trustedPromotionRuntimeFiles,
  ".github/**/*",
  "node_modules/glob/**/*",
  "node_modules/tar/**/*",
  "node_modules/undici/**/*",
];

const nextConfig: NextConfig = {
  poweredByHeader: false,
  experimental: { globalNotFound: true },
  turbopack: { root: process.cwd() },
  outputFileTracingIncludes: {
    "/submit": ["challenge/templates/**/*"],
    "/templates/[file]": ["challenge/templates/**/*"],
    "/api/submissions": trustedPromotionRuntimeFiles,
    "/api/submissions/flow-test": trustedPromotionRuntimeFiles,
    "/api/submissions/flow-test/status": trustedPromotionRuntimeFiles,
    "/api/submissions/status": trustedPromotionRuntimeFiles,
    "/api/e2b/webhook": trustedPromotionRuntimeFiles,
    "/api/e2b/sweep": trustedPromotionRuntimeFiles,
    "/api/submissions/boat/complete": trustedPromotionRuntimeFiles,
    "/api/submissions/sweep": trustedPromotionRuntimeFiles,
    "/api/health": trustedPromotionRuntimeFiles,
    "/api/admin/e2b-template": verifierTemplateBuildFiles,
  },
  async redirects() {
    return [
      { source: "/rules", destination: "/challenge", permanent: true },
      { source: "/challenges/unconditional", destination: "/submissions/bakken-ten-hw-one-unit", permanent: true },
    ];
  },
  async headers() {
    const publicRoutes = [
      "/", "/challenge", "/challenges/:path*", "/changelog", "/methodology",
      "/proof-library", "/submissions", "/submissions/:id", "/submit/agent",
    ];
    return [
      { source: "/(.*)", headers: securityHeaders },
      ...publicRoutes.map(source => ({
        source, headers: [{ key: "Content-Security-Policy", value: contentPolicy(undefined, true) }],
      })),
    ];
  },
};

export default nextConfig;
