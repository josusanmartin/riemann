import contractJson from "../../challenge/contract.json";
import recordsJson from "../../data/records.json";
import {
  contractSchema,
  recordsSchema,
  type RecordEntry,
  type Track,
} from "@/lib/challenge";

export const contract = contractSchema.parse(contractJson);
export const records = recordsSchema.parse(recordsJson);

// Contributor-requested website credits are scoped to individual records.
export const creditCorrections = new Map([
  ["batchelor-ig-227-simple-v1", "Murray T Batchelor"],
  ["knausgard-rh-hat16-simple-714626", "Kristian Muri Knausgård"],
  ["knausgard-rh-hat16-distinct-857313", "Kristian Muri Knausgård"],
]);

export const publicRecords = records.map(record => {
  const author = creditCorrections.get(record.id);
  return author ? { ...record, author } : record;
});

export function getRecords(track: Track = "critical-line"): RecordEntry[] {
  return publicRecords.filter((record) => record.track === track);
}

export function getCurrentRecord(track: Track = "critical-line"): RecordEntry {
  const trackRecords = getRecords(track);
  const current =
    trackRecords.filter((record) => record.status === "kernel-verified").at(-1) ??
    trackRecords.filter((record) => record.status === "published").at(-1);

  if (!current) {
    throw new Error(`No eligible record for track ${track}`);
  }

  return current;
}

export function getRecord(id: string): RecordEntry | undefined {
  return publicRecords.find((record) => record.id === id);
}
