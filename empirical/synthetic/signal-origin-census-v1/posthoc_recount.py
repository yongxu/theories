"""Recounts made after the frozen run, prompted by review. Three live bodies, exact.

usage: python3 -B posthoc_recount.py OLD      OLD is a bitmask: bit z set means the old rule does 1 at z
"""
import json
import sys
from collections import Counter

import census as c

M = 3


def main(old):
    good, bad = [], []
    for t in c.tables(M):
        path, _ = c.orbit(t, old, M)
        wins = c.summary(t, M)[1]
        item = (t, path, wins)
        if wins >> old & 1:
            good.append(item)
        elif wins:
            bad.append(item)
    out = Counter()
    for w, pw, ww in good:
        for v, pv, wv in bad:
            both = ww & wv
            out["eligible"] += 1
            if both >> 7 & 1 or both & 1:
                out["one_unvarying_doing"] += 1
            if c.common_course(w, v, M):
                out["common_course"] += 1
                if not both:
                    out["common_course_but_no_present_rule"] += 1
                continue
            out["needs"] += 1
            changes = [r ^ old for r in range(8) if both >> r & 1]
            free = [d for d in changes if not d & pw]
            if any(bin(d).count("1") == 1 for d in free):
                out["free_one"] += 1
            if pv & ~pw:
                out["needs_and_failing_run_leaves_old_path"] += 1
                if not free:
                    out["of_these_no_free_rescue"] += 1
    return {"old_rule": old, **dict(sorted(out.items()))}


if __name__ == "__main__":
    print(json.dumps(main(int(sys.argv[1]))))
