"use server";

import { competitionTrackSchema } from "./challenge";
import { signIn, signOut } from "@/auth";

export async function signInWithGitHub(): Promise<void> {
  await signIn("github", { redirectTo: "/submit" });
}

export async function signInToAccountView(view: string): Promise<void> {
  const track = competitionTrackSchema.safeParse(view);
  const redirectTo = track.success ? `/submit?track=${track.data}` :
    view === "admin" || view === "dashboard" ? `/${view}` : "/submit";
  await signIn("github", { redirectTo });
}

export async function signOutFromGitHub(): Promise<void> {
  await signOut({ redirectTo: "/" });
}
