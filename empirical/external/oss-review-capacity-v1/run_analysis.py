#!/usr/bin/env python3
"""Time from opening to merging of accepted submissions, June 2026 against June 2021 and 2022.

PROTOCOL.md fixes every rule used here. The time measured is not reviewer time.

    python3 -B run_analysis.py --input DIR --output FILE   invented files
    python3 -B run_analysis.py --real                      the saved GitHub files

Without --real the program refuses the saved files, and copies of them.
With --real it stops unless FREEZE-SPEC.json exists and every frozen file matches,
and it never overwrites an earlier result. Standard library only. Shares, means
and p-values are exact fractions; only the t interval, logarithms and the rank
correlation use floating point.
"""
from __future__ import annotations

import argparse
from bisect import bisect_left, bisect_right
from collections import namedtuple
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import statistics
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
EARLIER_STUDY = REPO / "empirical/human/q5-bearer-return-v1"
REAL_DIR = EARLIER_STUDY / "data/github_raw"
FREEZE_SPEC = HERE / "FREEZE-SPEC.json"
REAL_OUTPUT = HERE / "results/results.json"

DAY = 86400
YEARS = (2021, 2022, 2024, 2025, 2026)
FETCH_START = int(datetime(2026, 12, 17, 16, 26, tzinfo=timezone.utc).timestamp())
FOLLOW_UP_DAYS = 168
MIN_MERGED = 8
MIN_PROJECTS = 11
HALF = Fraction(1, 2)
ALPHA = Fraction(1, 20)
M1_LARGE = 0.60
RATIO_LARGE = 2.0
SHARE_LARGE = 0.10
T90 = {11: 1.812, 12: 1.796, 13: 1.782}
LINK_BAR = {11: 0.618, 12: 0.587, 13: 0.560}
LANDS_ELSEWHERE = {"curl/curl", "golang/go", "pytorch/pytorch"}

SLOWER, FASTER, NOT_MUCH_SLOWER, UNCLEAR = "SLOWER", "FASTER", "NOT MUCH SLOWER", "UNCLEAR"
UP, NOT_UP = "UP", "NOT UP"

# These sentences also stand in PROTOCOL.md; a test compares the two.
MEASURED = (
    "What was measured is the time from opening to merging of accepted items. It includes "
    "the author's own time and automated tests. It is not reviewer time."
)
NARROW = (
    "This counts against one narrow version of 'only the mix changed': that extra weak work was "
    "refused while the accepted work was the same kind of work and was handled as before. It does "
    "not count against a mix change in which the accepted work itself became harder, needed more "
    "rounds, or came from different people. These files cannot separate that from stretched reviewers. "
    "Nor can they separate either from slower authors, longer automated tests, a new way of landing "
    "work, or drafts opened earlier; if one of these is the cause, even the narrow version stands."
)
WITHDRAW = "We withdraw the sentence 'accepted items now take much longer from opening to merging'."
BURDEN_UNKNOWN = (
    "The reviewers' own burden stays unknown, and good work refused quickly by hurried reviewers "
    "would look the same."
)
SHARED_EVENT = (
    "An event that touched all these projects in June 2026 would give the same label, and these "
    "files cannot rule one out."
)
ONLY_KNOWN_PART = "The slowing shows only in the part that was already partly known before this plan was written."
NOT_SINCE_2025 = ("Slower than in 2021–22. Against 2025 no slowing was seen on average, which does not show "
                  "that there was none.")
NOT_DATED = "Slower than in 2021–22; these files do not date when the slowing began."
LINK_YES = "The slowing was larger where submissions grew more."
LINK_NO = "No link to growth was shown."
M2B_BESIDE = {
    UP: "Among items not refused, the undecided share rose.",
    NOT_UP: "Among items not refused, the undecided share did not rise by a large amount either.",
    UNCLEAR: "Among items not refused, it is unclear whether the undecided share rose.",
}
ROWS = {
    "slower_up": "Accepted items took longer from opening to merging, and a larger share of all items "
    "was still undecided after 90 days.",
    "slower_not_up": "Accepted items took longer from opening to merging. The share of all items still "
    "undecided after 90 days did not rise by a large amount, but quick refusals can hold that share down.",
    "slower_unclear": "Accepted items took longer from opening to merging. Whether more was left "
    "undecided is unclear.",
    "not_much_slower_up": "Undecided. Accepted items did not take much longer from opening to merging, "
    "but a larger share of all items was still undecided after 90 days. Weak work may have been "
    "ignored, easy work may have been merged and good work left, or refusals may simply have come later. "
    "These files cannot tell which.",
    "changed_mix": "Fits a changed mix. Accepted items did not take much longer from opening to merging, "
    "more items were closed within 7 days without merging, and no sign of abandoned work was found at "
    "this size.",
    "neither": "These measures support neither story. Accepted items did not take much longer from "
    "opening to merging, and neither quick closing nor abandoned work was shown to have risen.",
    "hidden": "Undecided. Accepted items did not take much longer from opening to merging, but quick "
    "refusals may be hiding abandoned work.",
    "not_much_slower_unclear": "Undecided. Accepted items did not take much longer from opening to "
    "merging. Whether more was left undecided is unclear.",
    "faster_up": "Undecided. Accepted items took less time from opening to merging, but a larger share of "
    "all items was still undecided after 90 days. This fits easy work being merged first, and it also "
    "fits more submissions from insiders.",
    "faster_other": "Accepted items took less time from opening to merging. This says nothing about how "
    "hard reviewers worked.",
    "unclear": "Undecided. Whether the time from opening to merging of accepted items changed is unclear. "
    "M2 to M4b are described and do not decide.",
}

Item = namedtuple("Item", "created closed merged draft author")


class StudyError(RuntimeError):
    """An input or a rule is not as the plan says. The run stops."""


# ---------------------------------------------------------------- reading files

def parse_time(text: str) -> int:
    return int(datetime.strptime(text, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc).timestamp())


def parse_project(raw: dict) -> dict:
    """Turn one saved file into plain records. Stops on any contradiction."""
    if "errors" in raw:
        raise StudyError("the saved file reports a fetch error")
    data = raw["data"]
    name = data["repo"]["nameWithOwner"]
    project = {"name": name, "items": {}, "june": {}}
    for kind in ("created", "merged", "unmerged_closed"):
        project[kind] = {y: data[f"{kind}_{y}"]["issueCount"] for y in YEARS}
    for year in YEARS:
        block = data[f"june_{year}"]
        project["june"][year] = block["issueCount"]
        items = []
        for node in block["nodes"]:
            where = f"{name} {year} #{node['number']}"
            created = parse_time(node["createdAt"])
            closed = parse_time(node["closedAt"]) if node["closedAt"] else None
            merged = parse_time(node["mergedAt"]) if node["mergedAt"] else None
            state = "MERGED" if merged is not None else "OPEN" if closed is None else "CLOSED"
            if node["state"] != state:
                raise StudyError(f"{where}: state contradicts the dates")
            if merged is not None and (closed is None or abs(closed - merged) > 1):
                raise StudyError(f"{where}: merging and closing times disagree")
            if min(t for t in (closed, merged, created) if t is not None) < created:
                raise StudyError(f"{where}: closed before it was opened")
            opened = datetime.fromtimestamp(created, timezone.utc)
            if (opened.year, opened.month) != (year, 6):
                raise StudyError(f"{where}: not opened in June {year}")
            if created + FOLLOW_UP_DAYS * DAY > FETCH_START:
                raise StudyError(f"{where}: fewer than {FOLLOW_UP_DAYS} days of follow-up")
            if not isinstance(node["isDraft"], bool):
                raise StudyError(f"{where}: draft flag missing")
            items.append(Item(created, closed, merged, node["isDraft"],
                              (node["author"] or {}).get("__typename")))
        if len({n["number"] for n in block["nodes"]}) != len(items):
            raise StudyError(f"{name} {year}: an item appears twice")
        if len(items) != min(40, block["issueCount"]):
            raise StudyError(f"{name} {year}: not the first 40 items")
        project["items"][year] = items
    return project


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_freeze(spec_path: Path = FREEZE_SPEC, repo: Path = REPO) -> str:
    if not spec_path.is_file():
        raise StudyError("FREEZE-SPEC.json is missing; the saved files stay closed")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    for relative, expected in {**spec["locked_sha256"], **spec["input_sha256"]}.items():
        if sha256(repo / relative) != expected:
            raise StudyError(f"{relative} differs from FREEZE-SPEC.json")
    return sha256(spec_path)


def load(directory: Path, real: bool) -> list[dict]:
    directory = directory.resolve()
    if not real and (directory == REAL_DIR.resolve() or REAL_DIR.resolve() in directory.parents):
        raise StudyError("these are the saved GitHub files; they open only with --real")
    paths = sorted(directory.glob("*.json"))
    if not paths:
        raise StudyError("no input files")
    if not real:
        saved = set(json.loads((EARLIER_STUDY / "FREEZE-SPEC.json").read_text())["locked_files_sha256"].values())
        if any(sha256(p) in saved for p in paths):
            raise StudyError("a copy of a saved GitHub file; it opens only with --real")
    return [parse_project(json.loads(p.read_text(encoding="utf-8"))) for p in paths]


def split_by_landing(projects: list[dict]) -> tuple[list[dict], list[dict]]:
    """Keep a project if at least 20% of its closed items in 2021-22 show as merged."""
    kept, left_out = [], []
    for p in projects:
        merged = p["merged"][2021] + p["merged"][2022]
        closed = merged + p["unmerged_closed"][2021] + p["unmerged_closed"][2022]
        (kept if closed and 5 * merged >= closed else left_out).append(p)
    return kept, left_out


# ------------------------------------------------------------------ calculation

def weekday(t: int) -> bool:
    return (t // DAY + 3) % 7 < 5  # day 0, 1 January 1970, was a Thursday


def working_clock(t: int) -> int:
    """Seconds of Monday to Friday (UTC) that have passed since a fixed Monday."""
    weeks, rest = divmod(t + 3 * DAY, 7 * DAY)
    return weeks * 5 * DAY + min(rest, 5 * DAY)


def is_bot(item: Item) -> bool:
    return item.author in (None, "Bot")


def sample(items, put_back=False, weekdays_only=False):
    return [i for i in items
            if (put_back or not (is_bot(i) or i.draft)) and (not weekdays_only or weekday(i.created))]


def outcome(item: Item, days: int) -> str:
    """What had happened exactly `days` days after opening; the last second counts."""
    limit = item.created + days * DAY
    if item.merged is not None and item.merged <= limit:
        return "merged"
    if item.merged is None and item.closed is not None and item.closed <= limit:
        return "closed_unmerged"
    return "undecided"


def waits(items, days=FOLLOW_UP_DAYS, working=False):
    clock = working_clock if working else int
    return [clock(i.merged) - clock(i.created) for i in items if outcome(i, days) == "merged"]


def chance_longer(later, earlier) -> Fraction:
    """Chance that a random later wait exceeds a random earlier one; ties count half."""
    earlier = sorted(earlier)
    total = sum(bisect_left(earlier, x) + bisect_right(earlier, x) for x in later)
    return Fraction(total, 2 * len(later) * len(earlier))


def median_log_ratio(later, earlier) -> float:
    """Median of log(later/earlier) over all pairs; a wait of 0 is read as 1 second."""
    a = [math.log(max(x, 1)) for x in later]
    b = [math.log(max(x, 1)) for x in earlier]
    return statistics.median([x - y for x in a for y in b])


def sign_flip_p(changes) -> Fraction:
    """Exact two-sided p: flip the sign of each change in all 2^n ways."""
    changes = [Fraction(c) for c in changes]
    scale = math.lcm(*(c.denominator for c in changes))
    values = [c.numerator * (scale // c.denominator) for c in changes]
    target = abs(sum(values))
    if target == 0:
        return Fraction(1)

    def sums(part):
        out = [0]
        for v in part:
            out = [s + v for s in out] + [s - v for s in out]
        return out

    left, right = sums(values[: len(values) // 2]), sorted(sums(values[len(values) // 2:]))
    # The set of signed sums is symmetric, so one tail is counted and doubled.
    tail = sum(len(right) - bisect_left(right, target - s) for s in left)
    return Fraction(2 * tail, 2 ** len(values))


def interval90(values):
    n = len(values)
    if n not in T90:
        return None
    x = [float(v) for v in values]
    centre, half = statistics.fmean(x), T90[n] * statistics.stdev(x) / math.sqrt(n)
    return centre - half, centre + half


def summarise(by_project: dict, centre=Fraction(0)) -> dict:
    """n, how many moved each way, mean, exact p and 90% interval, equal weights."""
    values = list(by_project.values())
    n = len(values)
    changes = [v - centre for v in values]
    return {
        "projects": n,
        "above": sum(c > 0 for c in changes),
        "below": sum(c < 0 for c in changes),
        "equal": sum(c == 0 for c in changes),
        "mean": sum(values, Fraction(0)) / n if n else None,
        "p": sign_flip_p(changes) if n else None,
        "interval90": interval90(values),
    }


def m1(projects, days=FOLLOW_UP_DAYS, put_back=False, weekdays_only=False, working=False,
       later=2026, earlier=(2021, 2022)):
    """Per project: chance that a later accepted item took longer. Thin projects are set aside."""
    values, ratios, thin = {}, {}, {}
    for p in projects:
        w = {y: waits(sample(p["items"][y], put_back, weekdays_only), days, working)
             for y in (*earlier, later)}
        if any(len(v) < MIN_MERGED for v in w.values()):
            thin[p["name"]] = {y: len(v) for y, v in w.items()}
            continue
        values[p["name"]] = sum((chance_longer(w[later], w[y]) for y in earlier), Fraction(0)) / len(earlier)
        ratios[p["name"]] = median_log_ratio(w[later], [x for y in earlier for x in w[y]])
    return values, ratios, thin


def label_m1(values: dict, ratios: dict, lost_to_2026: bool) -> str:
    s = summarise(values, HALF)
    n = s["projects"]
    if n < MIN_PROJECTS:
        return UNCLEAR
    if s["p"] <= ALPHA and s["mean"] > HALF and 3 * s["above"] >= 2 * n:
        return SLOWER
    if s["p"] <= ALPHA and s["mean"] < HALF and 3 * s["below"] >= 2 * n:
        return FASTER
    ratio_top = math.exp(interval90(list(ratios.values()))[1])
    if s["interval90"][1] < M1_LARGE and ratio_top < RATIO_LARGE and not lost_to_2026:
        return NOT_MUCH_SLOWER
    return UNCLEAR


def share_change(projects, count, base=lambda i: True, minimum=1, put_back=False):
    """Share in 2026 minus the mean of the shares in 2021 and 2022, per project."""
    out, thin = {}, {}
    for p in projects:
        kept = {y: [i for i in sample(p["items"][y], put_back) if base(i)] for y in (2021, 2022, 2026)}
        if any(len(v) < minimum for v in kept.values()):
            thin[p["name"]] = {y: len(v) for y, v in kept.items()}
            continue
        s = {y: Fraction(sum(map(count, v)), len(v)) for y, v in kept.items()}
        out[p["name"]] = s[2026] - (s[2021] + s[2022]) / 2
    return out, thin


def label_share(values: dict) -> str:
    s = summarise(values)
    if s["projects"] < MIN_PROJECTS:
        return UNCLEAR
    if s["p"] <= ALPHA and s["mean"] > 0:
        return UP
    return NOT_UP if s["interval90"][1] < SHARE_LARGE else UNCLEAR


def share_measures(projects, put_back=False) -> dict:
    """M2 to M4b. A NOT UP for M2 or M2b must also survive both guards of section 6."""
    undecided = lambda i: outcome(i, 90) == "undecided"
    spec = {
        "M2": dict(count=undecided),
        "M2b": dict(count=undecided, base=lambda i: outcome(i, 90) != "closed_unmerged", minimum=MIN_MERGED),
        "M3": dict(count=lambda i: outcome(i, 7) == "closed_unmerged"),
        "M4": dict(count=lambda i: outcome(i, 90) == "closed_unmerged" and outcome(i, 30) != "closed_unmerged"),
        "M4b": dict(count=lambda i: outcome(i, 90) == "closed_unmerged",
                    base=lambda i: outcome(i, 7) != "closed_unmerged", minimum=MIN_MERGED),
        "undecided_30_days_already_known": dict(count=lambda i: outcome(i, 30) == "undecided"),
    }
    out = {}
    for name, arguments in spec.items():
        values, thin = share_change(projects, put_back=put_back, **arguments)
        label = label_share(values)
        out[name] = {"values": values, "thin": thin, "label_alone": label, "label": label}
    guard_late_closing(out)
    if not put_back:
        back = share_measures(projects, put_back=True)
        for name in out:
            out[name]["with_bots_and_drafts"] = back[name]
        for name in ("M2", "M2b"):
            if back[name]["label"] != NOT_UP and out[name]["label"] == NOT_UP:
                out[name]["label"] = UNCLEAR
    return out


def guard_late_closing(measures: dict) -> None:
    """Late closing can hide abandoned work, so NOT UP also needs M4 and M4b to be NOT UP."""
    late = [measures[k]["label"] for k in ("M4", "M4b")]
    for name in ("M2", "M2b"):
        if measures[name]["label"] == NOT_UP and late != [NOT_UP, NOT_UP]:
            measures[name]["label"] = UNCLEAR


def keeps_label(label: str, main_mean, values: dict) -> bool:
    """Does a check support the main label? Too few projects means no."""
    if len(values) < MIN_PROJECTS:
        return False
    s = summarise(values, HALF)
    if label == NOT_MUCH_SLOWER:
        return s["interval90"][1] < M1_LARGE
    return keeps_half(main_mean, s["mean"])


def keeps_half(main_mean, mean) -> bool:
    """Same side of one half, and at least half as far from it."""
    main, other = main_mean - HALF, mean - HALF
    return main * other > 0 and 2 * abs(other) >= abs(main)


def leave_one_out(label: str, values: dict) -> list[str]:
    """Projects whose removal breaks the label."""
    total, n = sum(values.values(), Fraction(0)), len(values)
    broken = []
    for name, v in values.items():
        mean = (total - v) / (n - 1)
        if not (float(mean) < M1_LARGE if label == NOT_MUCH_SLOWER else keeps_half(total / n, mean)):
            broken.append(name)
    return broken


def read_row(m1_label: str, m2: str, m2b: str, m3: str) -> str:
    """The reading table: one row for every combination of labels."""
    if m1_label == SLOWER:
        return {UP: "slower_up", NOT_UP: "slower_not_up", UNCLEAR: "slower_unclear"}[m2]
    if m1_label == FASTER:
        return "faster_up" if m2 == UP else "faster_other"
    if m1_label == NOT_MUCH_SLOWER:
        if m2 == UP:
            return "not_much_slower_up"
        if m2 == UNCLEAR:
            return "not_much_slower_unclear"
        if m2b != NOT_UP:
            return "hidden"
        return "changed_mix" if m3 == UP else "neither"
    return "unclear"


def ranks(values):
    order = sorted(values)
    return [(bisect_left(order, v) + bisect_right(order, v) + 1) / 2 for v in values]


def rank_correlation(x: dict, y: dict):
    """Spearman's rank correlation over shared projects; None if one side has no spread."""
    names = [k for k in x if k in y]
    if len(names) < 3:
        return None
    a, b = ranks([x[k] for k in names]), ranks([y[k] for k in names])
    if len(set(a)) == 1 or len(set(b)) == 1:
        return None
    return statistics.correlation(a, b)


def growth(projects) -> tuple[dict, dict]:
    """2026 over the mean of 2021-22: by yearly count (scaled to a full year) and by June count."""
    yearly = {p["name"]: Fraction(2 * 365 * p["created"][2026], 350 * (p["created"][2021] + p["created"][2022]))
              for p in projects}
    june = {p["name"]: Fraction(2 * p["june"][2026], p["june"][2021] + p["june"][2022]) for p in projects}
    return yearly, june


def analyse(all_projects: list[dict]) -> dict:
    projects, elsewhere = split_by_landing(all_projects)
    values, ratios, thin = m1(projects)
    lost_to_2026 = any(c[2026] < MIN_MERGED for c in thin.values())
    first_label = label_m1(values, ratios, lost_to_2026)
    main = summarise(values, HALF)

    checks = {
        "C1 bots and drafts put back": m1(projects, put_back=True),
        "C2 only Monday to Friday counted in the wait": m1(projects, working=True),
        "C3 only items opened Monday to Friday": m1(projects, weekdays_only=True),
        "C5 follow-up of 90 days": m1(projects, days=90),
    }
    failed = []
    if first_label != UNCLEAR:
        failed += [k for k, v in checks.items() if not keeps_label(first_label, main["mean"], v[0])]
        if leave_one_out(first_label, values):
            failed.append("C6 each project left out in turn")

    earlier_shift, _, _ = m1([p for p in projects if p["name"] in values], later=2022, earlier=(2021,))
    shift = summarise(earlier_shift, HALF)
    if first_label in (SLOWER, FASTER):
        side = 1 if first_label == SLOWER else -1
        significant = shift["p"] <= ALPHA and side * (shift["mean"] - HALF) > 0
        if significant or abs(shift["mean"] - HALF) >= abs(main["mean"] - HALF):
            failed.append("control: 2022 against 2021 moved as much")
    final_label = UNCLEAR if failed else first_label

    against_2025, _, thin_2025 = m1(projects, weekdays_only=True, earlier=(2025,))
    early_part, _, thin_early = m1(projects, days=30)
    s2025, s30 = summarise(against_2025, HALF), summarise(early_part, HALF)
    shares = share_measures(projects)
    row = read_row(final_label, *(shares[k]["label"] for k in ("M2", "M2b", "M3")))

    yearly, june = growth(projects)
    link = {
        "yearly growth": rank_correlation(yearly, values),
        "June growth": rank_correlation(june, values),
        "yearly growth, M1 from C2": rank_correlation(yearly, checks["C2 only Monday to Friday counted in the wait"][0]),
        "yearly growth, M1 from C3": rank_correlation(yearly, checks["C3 only items opened Monday to Friday"][0]),
    }
    bar = LINK_BAR.get(len(values))
    linked = (bar is not None and None not in link.values() and link["yearly growth"] >= bar - 1e-9
              and all(r > 0 for r in link.values()))

    say = [ROWS[row], MEASURED]
    if row == "slower_not_up":
        say.append(M2B_BESIDE[shares["M2b"]["label"]])
    if final_label == SLOWER:
        say.append(NARROW)
        if s30["mean"] is None:
            say.append("Too few items for the 30-day version of M1.")
        elif s30["mean"] <= HALF:
            say.append(ONLY_KNOWN_PART)
        say.append(NOT_SINCE_2025 if s2025["projects"] >= MIN_PROJECTS and s2025["mean"] <= HALF else NOT_DATED)
        say.append(LINK_YES if linked else LINK_NO)
    if final_label in (SLOWER, FASTER):
        say.append(SHARED_EVENT)
    if final_label in (NOT_MUCH_SLOWER, FASTER):
        say.append(WITHDRAW)
    if row in ("changed_mix", "neither", "hidden"):
        say.append(BURDEN_UNKNOWN)

    def show_share(v):
        return {"label": v["label"], "label_before_guards": v["label_alone"], "summary": summarise(v["values"]),
                "by_project": v["values"], "too_few": v["thin"]}

    ratio_interval = interval90(list(ratios.values()))
    return {
        "measured": MEASURED,
        "label_before_checks": first_label,
        "failed_checks": failed,
        "label": final_label,
        "reading_row": row,
        "what_we_say": say,
        "M1": {
            "summary": main,
            "by_project": values,
            "typical_ratio_by_project": {k: math.exp(v) for k, v in ratios.items()},
            "typical_ratio": math.exp(statistics.fmean(ratios.values())) if ratios else None,
            "typical_ratio_interval90": [math.exp(x) for x in ratio_interval] if ratio_interval else None,
            "projects_with_too_few_merged_items": thin,
        },
        "M1_checks": {k: {"summary": summarise(v[0], HALF), "by_project": v[0], "too_few": v[2]}
                      for k, v in checks.items()},
        "M1_leave_one_out_means": {k: (sum(values.values(), Fraction(0)) - v) / (len(values) - 1)
                                   for k, v in values.items()} if len(values) > 1 else {},
        "control_2022_against_2021": {"summary": shift, "by_project": earlier_shift},
        "compared_with_2025_working_days": {"summary": s2025, "by_project": against_2025, "too_few": thin_2025},
        "M1_first_30_days_only": {"summary": s30, "by_project": early_part, "too_few": thin_early},
        "shares": {k: {**show_share(v), "with_bots_and_drafts": show_share(v["with_bots_and_drafts"])}
                   for k, v in shares.items()},
        "link_to_growth": {"correlations": link, "bar": bar, "yearly_growth": yearly, "june_growth": june,
                           "bar_met": linked},
        "projects": {p["name"]: describe(p) for p in projects},
        "left_out_because_merges_do_not_show": sorted(p["name"] for p in elsewhere),
    }


def describe(p: dict) -> dict:
    """Counts, exclusions, median waits and the full split, for all five years."""
    out = {}
    for y in YEARS:
        items, kept = p["items"][y], sample(p["items"][y])
        w = waits(kept)
        out[y] = {
            "items": len(items),
            "left_out_bot_or_missing_author": sum(map(is_bot, items)),
            "left_out_draft": sum(i.draft and not is_bot(i) for i in items),
            "kept": len(kept),
            "kept_opened_on_working_days": sum(weekday(i.created) for i in kept),
            "merged_within_168_days": len(w),
            "median_days_from_opening_to_merging": statistics.median(w) / DAY if w else None,
            "split_after_days": {d: {k: sum(outcome(i, d) == k for i in kept)
                                     for k in ("merged", "closed_unmerged", "undecided")}
                                 for d in (7, 30, 90, 168)},
        }
    return out


def plain(x):
    """Fractions become an exact string beside a decimal."""
    if isinstance(x, Fraction):
        return {"exact": str(x), "value": float(x)}
    if isinstance(x, dict):
        return {str(k): plain(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [plain(v) for v in x]
    return x


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--real", action="store_true", help="open the saved GitHub files, once")
    parser.add_argument("--input", type=Path, help="folder of invented files")
    parser.add_argument("--output", type=Path, help="where to write the result for invented files")
    args = parser.parse_args(argv)
    try:
        if args.real:
            if args.input or args.output:
                raise StudyError("--real uses fixed places; give no --input or --output")
            if REAL_OUTPUT.exists():
                raise StudyError("a result already exists; it is never overwritten")
            freeze, output = check_freeze(), REAL_OUTPUT
            projects = load(REAL_DIR, real=True)
            if {p["name"] for p in split_by_landing(projects)[1]} != LANDS_ELSEWHERE or len(projects) != 16:
                raise StudyError("the projects left out are not the three named in the plan")
        else:
            if not args.input or not args.output:
                raise StudyError("give --input and --output for invented files, or --real")
            freeze, output = None, args.output
            projects = load(args.input, real=False)
        result = {"data": "saved GitHub files" if args.real else "INVENTED", "freeze_spec_sha256": freeze,
                  **analyse(projects)}
    except StudyError as error:
        print(f"stopped: {error}", file=sys.stderr)
        return 2
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(plain(result), indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"wrote {output.name}: {result['label']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
