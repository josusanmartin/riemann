"use server";

import { updateTag } from "next/cache";
import { z } from "zod";
import { getSession } from "@/auth";
import { readOwnedPublication } from "@/lib/submission-archive-store";
import { creditTag, parsePublicName, publishedRecordFor, writeCredit } from "@/lib/record-credits";

type Result = { name?: string; error?: string };

export async function savePublicName(jobId: string, previous: string, form: FormData): Promise<Result> {
  const user = (await getSession())?.user;
  if (!user?.githubLogin || !user.githubId) return { error: "Sign in again with the GitHub account that submitted this proof." };
  const name = parsePublicName(form.get("name"));
  if (!name) return { error: "Enter a name or pseudonym of 1–100 characters without angle brackets or control characters." };
  if (!z.string().uuid().safeParse(jobId).success || typeof previous !== "string") {
    return { error: "Select a published submission from your dashboard." };
  }
  try {
    const receipt = await readOwnedPublication(user.githubLogin, user.githubId, jobId);
    const record = publishedRecordFor(receipt ?? undefined);
    if (!record) return { error: "This account cannot edit that submission." };
    if (await writeCredit(record, name, previous) === "changed") {
      return { error: "The public name changed while you were editing. Refresh to see the latest name." };
    }
    updateTag(creditTag);
    return { name };
  } catch {
    return { error: "Couldn’t confirm the change. Refresh your dashboard to check the current name." };
  }
}
