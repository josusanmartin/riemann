import { afterEach, expect, it, vi } from "vitest";
import { GET } from "./route";

afterEach(() => vi.unstubAllEnvs());

it("reports the active Boat source pin separately from a stale E2B template", async () => {
  const sha = "a".repeat(40);
  vi.stubEnv("RIEMANN_VERIFIER_PROVIDER", "boat");
  vi.stubEnv("VERCEL_GIT_COMMIT_SHA", sha);
  vi.stubEnv("RIEMANN_BASE_COMMIT_SHA", sha);
  vi.stubEnv("E2B_TEMPLATE_DIGEST", "b".repeat(64));
  const health = await (await GET()).json();
  expect(health).toMatchObject({
    verificationSeconds: 21600, workerLifetimeSeconds: 22800,
    verifierIdentity: { provider: "boat", pinType: "git-commit", expectedCommit: sha, configured: true },
    e2bTemplateIdentityConfigured: false, verifierTemplateIdentityConfigured: true,
  });
  vi.stubEnv("RIEMANN_BASE_COMMIT_SHA", "c".repeat(40));
  expect(await (await GET()).json()).toMatchObject({ status: "degraded", directSubmissionsConfigured: false, verifierTemplateIdentityConfigured: false });
});

it("requires a matching digest when E2B is active", async () => {
  vi.stubEnv("RIEMANN_VERIFIER_PROVIDER", "e2b");
  vi.stubEnv("E2B_TEMPLATE_DIGEST", "");
  const missing = await (await GET()).json();
  expect(missing).toMatchObject({ verifierIdentity: { provider: "e2b", pinType: "template-digest", configured: false }, directSubmissionsConfigured: false });
  vi.stubEnv("E2B_TEMPLATE_DIGEST", missing.expectedVerifierTemplateDigest);
  expect(await (await GET()).json()).toMatchObject({ verifierTemplateIdentityConfigured: true, e2bTemplateIdentityConfigured: true });
});

it("reports Cubicle only when selected, and fails closed if credentials are missing",async()=>{
  vi.stubEnv("RIEMANN_VERIFIER_PROVIDER","cubicle");
  vi.stubEnv("RIEMANN_BOAT_API_KEY","legacy");
  vi.stubEnv("RIEMANN_CUBICLE_API_KEY","");
  vi.stubEnv("RIEMANN_CUBICLE_ORG","test-org");
  expect(await (await GET()).json()).toMatchObject({
    verifierProvider:"cubicle", cubicleConfigured:false, directSubmissionsConfigured:false,
    verificationSeconds:21600, workerLifetimeSeconds:22800,
  });
  vi.stubEnv("RIEMANN_CUBICLE_API_KEY","test-credential");
  const body=await (await GET()).json();
  expect(body).toMatchObject({verifierIdentity:{provider:"cubicle"},cubicleConfigured:true});
  expect(JSON.stringify(body)).not.toContain("test-credential");
});
