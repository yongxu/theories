"""Cross-check the two handoffs against direct threshold questions."""
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import unittest

if __package__:
    from .retain_originals import EndpointArchive, PairArchive
else:
    from retain_originals import EndpointArchive, PairArchive


def disputed(rows):
    return {(j, t) for j, column in enumerate(zip(*rows))
            for t in range(1, max(column) + 1)
            if {v >= t for v in column} == {True, False}}


class RetainOriginals(unittest.TestCase):
    def test_one_packet_four_indispensable_originals(self):
        replay = Path(__file__).with_name("replay_pause.mjs")
        raw = subprocess.run(["node", "--no-maglev", str(replay)],
                             capture_output=True, text=True, check=True, timeout=30)
        data = json.loads(raw.stdout)
        originals = [row["atRelease"] for row in data["originals"]]
        self.assertEqual(len(originals), 4)
        pairs = [disputed(pair) for pair in combinations(originals, 2)]
        self.assertTrue(all(len(p) == 2 for p in pairs))
        self.assertEqual([sum((j, 1) in p for p in pairs) for j in range(4)], [3] * 4)

        timeline = data["timeline"]
        self.assertEqual(len(timeline), 16)
        self.assertEqual(len({item["order"] for item in timeline}), 16)
        # Index in local segment counts for setting up the experiment. Only
        # opaque handles and the actual cumulative export counts go in.
        rows = [item["counts"] for item in timeline]
        handle = {(a, b - 3): i for i, (a, b) in enumerate(rows)}
        self.assertEqual(set(handle), set(product(range(4), repeat=2)))
        first = [handle[x] for x in [(1, 1), (2, 2), (1, 2), (2, 1)]]
        state = PairArchive()
        for i in first:
            state = state.add(i, rows[i])
        self.assertEqual({i for i, _ in state.originals}, set(first))
        self.assertEqual(set(state.handoff()), set(first[:2]))

        # Any qualifying pair still loses the disagreement on equality.
        def equal(i):
            return rows[i][0] == rows[i][1] - 3

        self.assertEqual({equal(i) for i in first}, {True, False})
        for pair in combinations(first, 2):
            if disputed([rows[i] for i in pair]) == disputed([rows[i] for i in first]):
                self.assertEqual(len({equal(i) for i in pair}), 1)

        for x in product((1, 2), repeat=2):
            y = tuple(3 if v == 1 else 0 for v in x)
            last = handle[y]
            offered = state.add(last, rows[last]).handoff()
            batch = first + [last]
            wanted = disputed([rows[i] for i in batch])
            feasible = [pair for pair in combinations(batch, 2)
                        if disputed([rows[i] for i in pair]) == wanted]
            self.assertEqual(feasible, [(handle[x], last)])
            self.assertEqual(set(offered), set(feasible[0]))

    def test_all_subsets_of_the_three_by_three_grid(self):
        grid = list(product(range(3), repeat=2))
        for size in range(len(grid) + 1):
            for rows in combinations(grid, size):
                pair, endpoints = PairArchive(), EndpointArchive()
                for i, row in enumerate(rows):
                    pair = pair.add(i, row)
                    endpoints = endpoints.add(i, row)
                offered, fallback = pair.handoff(), endpoints.handoff()
                self.assertLessEqual(len(pair.originals), 4)
                self.assertLessEqual(len(fallback), 4)
                wanted = disputed(rows)
                self.assertEqual(disputed([rows[i] for i in fallback]), wanted)
                possible = not wanted or any(disputed(p) == wanted for p in combinations(rows, 2))
                self.assertEqual(offered is not None, possible, rows)
                if possible:
                    self.assertLessEqual(len(offered), 2)
                    self.assertEqual(disputed([rows[i] for i in offered]), wanted)

    def test_constants_duplicates_and_later_disagreement(self):
        for cls in (PairArchive, EndpointArchive):
            state = cls().add("a", [0, 7]).add("b", [0, 7])
            self.assertEqual(state.handoff(), ())
            self.assertEqual(state.add("c", [3, 7]).handoff(), ("a", "c"))
            for bad in ([], [2], [1, -1], [False, 1], [1, 0.5]):
                with self.assertRaises(ValueError):
                    state.add("c", bad)

    def test_no_corners_and_later_recovery(self):
        pair, endpoints = PairArchive(), EndpointArchive()
        for i, row in enumerate([(0, 1), (2, 1), (1, 0), (1, 2)]):
            pair = pair.add(i, row)
            endpoints = endpoints.add(i, row)
        self.assertEqual(pair.originals, ())
        self.assertIsNone(pair.handoff())
        self.assertEqual(set(endpoints.handoff()), set(range(4)))
        pair = pair.add(4, (0, 0))
        self.assertIsNone(pair.handoff())
        self.assertEqual(pair.add(5, (2, 2)).handoff(), (4, 5))

    def test_only_corners_retained(self):
        pair = PairArchive()
        for i, row in enumerate(product(range(3), repeat=4)):
            pair = pair.add(i, row)
        self.assertEqual({row for _, row in pair.originals}, set(product((0, 2), repeat=4)))
