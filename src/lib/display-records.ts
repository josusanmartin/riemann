import { cache } from "react";
import { unstable_cache } from "next/cache";
import { connection } from "next/server";
import { creditTag, applyCredits, readCredits } from "./record-credits";
import { publicRecords } from "./records";

const lookup = unstable_cache(async () => (await readCredits()).credits,
  [creditTag], { revalidate: 300, tags: [creditTag] });

// Never use the presentation overlay to compute proof identities or publish evidence.
export const displayRecords = cache(async () => {
  if (process.env.NODE_ENV !== "test") await connection();
  if (!process.env.GITHUB_RECORDS_TOKEN || !process.env.SUBMISSION_ARCHIVE_KEY) return publicRecords;
  try {
    return applyCredits(await lookup());
  } catch {
    console.error("Could not retrieve public credits. Serving the release attributions.");
    return publicRecords;
  }
});

export async function displayRecord(id: string) {
  return (await displayRecords()).find(record => record.id === id);
}
