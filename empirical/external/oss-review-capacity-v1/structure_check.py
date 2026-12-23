#!/usr/bin/env python3
"""Look at the shape of the 16 saved files, never at an outcome.

Prints whether each file matches the earlier study's hash and parses, and then only
submission counts, opening times and exclusions. It prints no waiting time, no closing
time and no count of merged, closed or open items.
"""
from datetime import datetime, timezone
import json

from run_analysis import (EARLIER_STUDY, LANDS_ELSEWHERE, REAL_DIR, YEARS, growth, is_bot,
                          parse_project, sample, sha256, split_by_landing, weekday)

FIELDS = {"number", "createdAt", "closedAt", "mergedAt", "state", "isDraft", "author", "comments", "reviews"}


def main() -> None:
    frozen = json.loads((EARLIER_STUDY / "FREEZE-SPEC.json").read_text())["locked_files_sha256"]
    projects, hashes, fields, total, bots, drafts = [], 0, True, 0, 0, 0
    for path in sorted(REAL_DIR.glob("*.json")):
        hashes += sha256(path) == frozen[f"data/github_raw/{path.name}"]
        raw = json.loads(path.read_text(encoding="utf-8"))
        nodes = [n for y in YEARS for n in raw["data"][f"june_{y}"]["nodes"]]
        fields = fields and all(set(n) == FIELDS for n in nodes)
        projects.append(parse_project(raw))  # stops if a state contradicts its dates
        items = [i for y in YEARS for i in projects[-1]["items"][y]]
        total += len(items)
        bots += sum(map(is_bot, items))
        drafts += sum(i.draft for i in items)
    kept, elsewhere = split_by_landing(projects)
    for y in YEARS:
        items = [i for p in kept for i in p["items"][y]]
        print(f"{y}, {len(kept)} projects: {len(items)} items, bot or missing author {sum(map(is_bot, items))}, "
              f"other drafts {sum(i.draft and not is_bot(i) for i in items)}")
    print(f"files {len(projects)}, hashes matching {hashes}, every item has the expected fields: {fields}")
    print(f"items {total}, bot or missing author {bots}, drafts {drafts}")
    print("left out as the plan names them:", {p["name"] for p in elsewhere} == LANDS_ELSEWHERE)
    last = max(i.created for p in projects for i in p["items"][2026])
    print("latest 2026 item opened", datetime.fromtimestamp(last, timezone.utc).isoformat())
    yearly, june = growth(kept)
    print("project | yearly 2026/2021-22, 2026/2025 | June 2026/2021-22, 2026/2025 "
          "| hours covered 2021 2022 2026 | kept items per year | of these opened Mon-Fri")
    for p in kept:
        n = p["name"]
        hours = [round((max(t) - min(t)) / 3600, 1) for t in ([i.created for i in p["items"][y]] for y in (2021, 2022, 2026))]
        k = [sample(p["items"][y]) for y in YEARS]
        print(f"{n} | {float(yearly[n]):.2f} {p['created'][2026] * 365 / 350 / p['created'][2025]:.2f}"
              f" | {float(june[n]):.2f} {p['june'][2026] / p['june'][2025]:.2f} | {hours}"
              f" | {[len(x) for x in k]} | {[sum(weekday(i.created) for i in x) for x in k]}")


if __name__ == "__main__":
    main()
