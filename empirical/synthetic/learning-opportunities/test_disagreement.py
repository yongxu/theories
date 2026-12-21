"""Replay REPLY.zh.md §2. Only the reviewer sees the site, reach and spending."""
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import unittest

import numpy as np

from opportunities import account, expand
from outward.experiment import (PAID, SEEDS, STATUS, Request, choose, counts, differences,
                                learn, ranges, review, schedule, trajectory)

HERE = Path(__file__).resolve().parent
P = 23
MANUAL = [[(int(a + b >= P), int(a > b)) for b in range(P)] for a in range(P)]


def pools(seed):
    with np.load(HERE / "fits" / f"{seed}.npz", allow_pickle=False) as fit:
        held = set(fit["order"][400:].tolist())
    return [[(a, (r-a) % P) for a in range(P) if P*a + (r-a) % P in held] for r in range(P)]


def replay(site, requests, pairs):
    money, paid = 30, 0
    rows, rule = [], None
    for stage, times in enumerate(ranges(P)):
        for t in times:
            j = choose(t, pairs[t], rule)
            ask = stage < 2 and rule is None and j >= 0 and pairs[t][j][0] != pairs[t][j][1]
            row, money = review(site, requests[t], P, j, money, ask and paid < 7)
            paid += row.status in PAID  # A lost reply also costs one.
            rows.append(row)
        for t in times:
            row = rows[t]
            if row.status == "arrived":
                rows[t] = row._replace(received=row.bit)
                rule = learn("first", rule, pairs[t][row.choice], row.bit)
    return rows, money


class DisagreementTests(unittest.TestCase):
    def test_seven_lost_replies_can_block_a_useful_eighth(self):
        # Boundary fixture, not another scored run. Both initial options distinguish P from O.
        requests = [Request(r, True, r == 11, ((0, r), (r, 0), (r-1, 1))) for r in range(4, 12)]
        requests += [Request(r, True, True, ()) for r in (0, 1, 2, 3, 12, 13, 14)]
        requests += [Request(r, True, True, ((0, r), (r, 0), (1, r-1))) for r in range(15, 23)]
        pairs = [differences(q.triple, MANUAL) for q in requests]
        capped, _ = replay("O", requests, pairs)
        first = trajectory("first", "O", 0, requests, pairs)
        self.assertEqual([r.status for r in capped[:8]], ["lost_reply"] * 7 + ["local"])
        self.assertEqual((first[7].received, capped[7].received), (1, -1))
        self.assertEqual((first[15].bit, capped[15].bit), (1, 0))

    def test_first_on_archived_requests(self):
        tables = {s: pools(s) for s in range(615101, 615107)}
        pending = {(s, i) for s in tables for i in SEEDS}
        totals = {site: Counter() for site in "PO"}
        bounds = defaultdict(Counter)
        with gzip.open(HERE / "crossed/decisions.jsonl.gz") as source:
            for line in source:
                seed, view, i, arms = json.loads(line)
                if view != "aux":
                    continue
                pending.remove((seed, i))
                requests = schedule(i, P, tables[seed])
                pairs = [differences(q.triple, MANUAL) for q in requests]
                tracks = {}
                for site in "PO":
                    tracks[site], money = replay(site, requests, pairs)
                    first = trajectory("first", site, i, requests, pairs)
                    saved = expand(arms["first"][site])
                    for t, (old, new, log) in enumerate(zip(first, tracks[site], saved, strict=True)):
                        where = (seed, i, site, t)
                        self.assertEqual((old.choice, STATUS.index(old.status), old.bit, old.received),
                                         log, where)
                        self.assertEqual(new.choice, old.choice, where)
                        if old.bit != -1:
                            self.assertEqual(new.bit, old.bit, where)
                        self.assertEqual(new.bit != -1, bool(requests[t].triple and requests[t].outgoing),
                                         where)
                        diff = old.choice >= 0 and len(set(pairs[t][old.choice])) == 2
                        self.assertEqual(new.status in PAID, diff and old.status in PAID, where)
                        self.assertEqual(new.received, old.received if diff else -1, where)
                    a, b = counts(first), counts(tracks[site])
                    self.assertLessEqual(b["postage"], 7, where)
                    self.assertEqual(money, 30 - b["measured"] - b["postage"], where)
                    self.assertGreaterEqual(money, 30 - a["measured"] - a["postage"], where)
                    totals[site].update(before=a["postage"], after=b["postage"],
                                        restored=b["measured"] - a["measured"],
                                        extra=b["found"] - a["found"], found=b["found"])
                # Only the retrospective bound sees both sites and unselected outcomes.
                account(requests, tracks, bounds)
        self.assertFalse(pending)
        for site, extra, found in (("P", 21, 6487), ("O", 24, 10016)):
            self.assertEqual(totals[site], Counter(before=4576, after=2355, restored=39,
                                                   extra=extra, found=found))
        self.assertEqual(bounds["end"], Counter(base=5982, room=464, missed=0, unused=0, actual=6446))


if __name__ == "__main__":
    unittest.main()
