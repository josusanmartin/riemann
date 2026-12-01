import NextAuth from "next-auth";
import GitHub from "next-auth/providers/github";
import type { DefaultSession, Session } from "next-auth";
import { siteUrl } from "@/lib/site";
import { fetchGitHubIdentity, githubApiIdentity } from "@/lib/github-api-identity";

declare module "next-auth" {
  interface Session {
    user: {
      githubLogin?: string;
      githubId?: string;
    } & DefaultSession["user"];
  }
}

declare module "@auth/core/jwt" {
  interface JWT {
    githubLogin?: string;
    githubId?: string;
  }
}

export const isGitHubAuthConfigured = Boolean(
  process.env.AUTH_GITHUB_ID &&
    process.env.AUTH_GITHUB_SECRET &&
    process.env.AUTH_SECRET,
);

const providers = isGitHubAuthConfigured
  ? [
      GitHub({
        clientId: process.env.AUTH_GITHUB_ID,
        clientSecret: process.env.AUTH_GITHUB_SECRET,
        authorization: { params: { scope: "read:user" } },
        userinfo: {
          url: "https://api.github.com/user",
          async request({ tokens }: { tokens: { access_token?: string } }) {
            if (!tokens.access_token) throw new Error("Missing GitHub profile authorization");
            const identity = await fetchGitHubIdentity(`Bearer ${tokens.access_token}`);
            if (!identity) throw new Error("GitHub identity unavailable");
            return identity;
          },
        },
        profile(profile) {
          return { id: String(profile.id), name: profile.login };
        },
      }),
    ]
  : [];

export const { handlers, auth, signIn, signOut } = NextAuth({
  providers,
  trustHost: true,
  redirectProxyUrl: siteUrl.startsWith("https://")
    ? `${siteUrl}/api/auth`
    : undefined,
  session: { strategy: "jwt" },
  callbacks: {
    jwt({ token, profile, account }) {
      if (profile && "login" in profile && typeof profile.login === "string") {
        token.githubLogin = profile.login;
        if (account?.provider === "github") token.githubId = account.providerAccountId;
      }
      // Remove fields from sessions issued before profile collection was narrowed.
      token.name = token.githubLogin;
      delete token.email;
      delete token.picture;
      return token;
    },
    session({ session, token }) {
      if (token.githubLogin) {
        session.user.githubLogin = token.githubLogin;
        session.user.githubId = token.githubId;
      }
      return session;
    },
  },
  pages: { signIn: "/signin", error: "/signin" },
});

export async function getSession(request?: Request): Promise<Session | null> {
  if (request?.headers.has("authorization")) {
    const identity = await githubApiIdentity(request);
    if (!identity) return null;
    return {
      user: { githubId: String(identity.id), githubLogin: identity.login, name: identity.login },
      expires: new Date(Date.now() + 60_000).toISOString(),
    };
  }
  if (!isGitHubAuthConfigured) return null;
  return auth();
}
