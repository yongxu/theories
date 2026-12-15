"""Summarize the frozen comparisons. Supply the JSON from check_claim_pairs.py.
Only identical non-echo fields certify that there is no discriminating warning.
If any differ, read them individually instead of counting them as successes.
"""
from collections import Counter
from copy import deepcopy
import json
import sys

from check_claim_pairs import PAIRS


def read(row):
    if row['code'] != 0 or row['err']:
        raise ValueError(f"inspect interface error: {row}")
    return json.loads(row["out"])


def non_echo(output):
    out = deepcopy(output)
    submitted = out.pop("claim")
    out["comprehension_budget"].pop("char_count")

    def echo(text):
        return text == submitted or (
            text.endswith("...") and len(text) > 3 and submitted.startswith(text[:-3])
        )

    for claim in out["claims"]:
        if echo(claim["excerpt"]):
            claim["excerpt"] = "<submitted words>"
    cue = "[OPEN_LOCUS:UNVERIFIABLE_ORACLE_WALL] "
    frame = out["wen_frame"]["que"]
    if frame.startswith(cue) and echo(frame[len(cue):]):
        out["wen_frame"]["que"] = cue + "<submitted words>"
    return out


def summarize(raw):
    expected = {k + "_" + lang for k, _, _ in PAIRS for lang in ("en", "zh")}
    if set(raw) != expected | {"controls"}:
        raise ValueError("unexpected comparison set")
    counts = Counter()
    same = 0
    for name in sorted(expected):
        a, b = [read(x) for x in raw[name]]
        for response in (a, b):
            counts[(response["overall_status"], response["proof_status"])] += 1
        left, right = non_echo(a), non_echo(b)
        differences = sorted(k for k in left.keys() | right.keys() if left.get(k) != right.get(k))
        same += not differences
        print(name, a["proof_status"], b["proof_status"], "differing fields", differences)
    print("Pairs with identical diagnostics:", same, "/", len(expected))
    for decision, n in sorted(counts.items()):
        print(*decision, n)
    for name, value in zip(("placeholders", "log"), raw["controls"], strict=True):
        out = read(value)
        print(name, out["overall_status"], out["proof_status"], out["sorry_count"])


if __name__ == "__main__":
    summarize(json.load(sys.stdin))
