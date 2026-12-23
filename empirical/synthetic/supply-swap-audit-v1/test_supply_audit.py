"""Tests for supply-swap-audit-v1.

    python3 -B -m unittest discover -s empirical/synthetic/supply-swap-audit-v1 -p "test_*.py"

Worlds used here: WM3's own published seeds 20001-20020 and throwaway seeds
90001-90100. No planned seed (630001-630120, 640001-640040) is touched.
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import supply_audit as S  # noqa: E402
import wm3_original as W  # noqa: E402

TWO_SLOTS = "Arm2_FactorizedBottleneck"


def pieces(source: str) -> dict[str, str]:
    out = {}
    for node in ast.parse(source).body:
        name = getattr(node, "name", None)
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
        if name:
            out[name] = ast.get_source_segment(source, node)
    return out


def grid(objs, s_a, s_b):
    """Objects as plain vectors: part A on five axes, part B on five others."""
    out = []
    for a, b in objs:
        v = [0.0] * 10
        v[a], v[5 + b] = s_a, s_b
        out.append(v)
    return out


def set_partitions(n, k):
    """Every grouping of n things into exactly k groups."""
    def go(i, groups):
        if i == n:
            if len(groups) == k:
                yield frozenset(frozenset(g) for g in groups)
            return
        for g in range(len(groups)):
            yield from go(i + 1, groups[:g] + [groups[g] + [i]] + groups[g + 1:])
        if len(groups) < k:
            yield from go(i + 1, groups + [[i]])
    yield from go(0, [])


class FaithfulCopy(unittest.TestCase):
    def test_copied_source_is_the_tagged_source(self):
        got = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "show", f"{W.SOURCE_TAG}:{W.SOURCE_PATH}"],
            cwd=HERE, capture_output=True,
        )
        if got.returncode:
            self.skipTest("archive tag not in this clone")
        self.assertEqual(hashlib.sha256(got.stdout).hexdigest(), W.SOURCE_SHA256)
        old, new = pieces(got.stdout.decode()), pieces((HERE / "wm3_original.py").read_text())
        self.assertEqual(len(W.COPIED), 8)
        for name in W.COPIED:
            self.assertEqual(new[name], old[name], name)

    def test_published_figure_and_rebuilt_episode(self):
        rows = [W.run_episode(s, TWO_SLOTS) for s in range(20001, 20021)]
        unseen = [r["test_acc"] for r in rows]
        self.assertEqual(f"{sum(unseen) / 20:.4f}", "0.9889")  # RESULTS.md of WM3
        self.assertEqual((f"{min(unseen):.4f}", max(unseen)), ("0.8889", 1.0))
        self.assertEqual({r["train_acc"] for r in rows}, {1.0})
        for r in rows:  # the audit's own pieces give the same score on every seed
            self.assertEqual(S.threaded_episode(r["seed"]), {k: r[k] for k in ("train_acc", "test_acc")})

    def test_one_restart_at_a_time_is_the_same_search(self):
        x, _, train, _ = W.make_world(90001)
        vecs = [x[p] for p in train]
        r1, r2 = random.Random(5), random.Random(5)
        whole = W.kmeans_fit(vecs, 5, r1, restarts=6, iters=18)
        log = S.restart_log(vecs, 5, r2, 6)
        self.assertEqual(min(log, key=lambda e: e[0])[1], whole)
        self.assertEqual(r1.random(), r2.random())

    def test_changing_the_task_cannot_change_the_split(self):
        """1a: other targets for the listener, the same codebooks bit for bit."""
        world, fit = W.make_world, W.kmeans_fit

        def split(renamed):
            seen = []

            def spy(*args, **kw):
                seen.append(fit(*args, **kw))
                return seen[-1]

            def make(seed, train_extra=7):
                x, y, train, test = world(seed, train_extra)
                if renamed:  # the useful second part becomes (a + b) mod 5
                    y = {(a, b): y[(a, (a + b) % 5)] for a, b in y}
                return x, y, train, test

            with mock.patch.object(W, "kmeans_fit", spy), mock.patch.object(W, "make_world", make):
                W.run_episode(90001, TWO_SLOTS)
            return seen

        first = split(False)
        self.assertEqual(len(first), 2)
        self.assertEqual(first, split(True))


class BestGroupings(unittest.TestCase):
    def test_square_by_hand(self):
        square = [(0, 0), (0, 1), (1, 0), (1, 1)]
        got = S.equal_size_best(square, 2)  # by row or by column, nothing else
        want = {S.by_value(square, lambda o: o[0]), S.by_value(square, lambda o: o[1])}
        self.assertEqual((len(got), set(got)), (2, want))

    def test_corner_by_hand(self):
        # Row 0 holds 0, 1, 2 and column 0 holds 0, 3, 4. Three groups:
        # {1,2} and {3,4} together leaves 0 alone (1 way); {1,2} together and 3, 4
        # apart lets 0 join any of the three (3 ways); the mirror case gives 3 more.
        corner = [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]
        got = S.equal_size_best(corner, 3)
        self.assertEqual(len(got), 7)
        self.assertEqual(len(set(got)), 7)

    def test_against_full_enumeration(self):
        rng = random.Random(90002)
        cells = [(a, b) for a in range(3) for b in range(3)]
        for _ in range(6):
            objs = rng.sample(cells, 7)
            vecs = grid(objs, 0.7, 0.7)
            losses = {p: S.loss_of_groups(vecs, p) for p in set_partitions(7, 3)}
            best = {p for p, l in losses.items() if S.close(l, (7 - 3) * 0.49)}
            self.assertGreaterEqual(min(losses.values()), (7 - 3) * 0.49 * (1 - 1e-9))
            self.assertEqual(best, set(S.equal_size_best(objs, 3)))

    def test_any_gap_makes_the_louder_part_the_only_best(self):
        objs = [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0), (0, 2)]
        vecs = grid(objs, 0.71, 0.7)
        low = [p for p in set_partitions(7, 3) if S.close(S.loss_of_groups(vecs, p), 4 * 0.49)]
        self.assertEqual(low, [S.by_value(objs, lambda o: o[0])])

    def test_tied_flag_against_covering_lines(self):
        """A mixed best grouping exists exactly when five rows and columns, not all alike, cover the set."""
        lines = [(axis, i) for axis in (0, 1) for i in range(5)]
        for seed in range(90001, 90061):
            train = W.make_world(seed)[2]
            covers = any(
                len({axis for axis, _ in five}) == 2 and all((0, a) in five or (1, b) in five for a, b in train)
                for five in itertools.combinations(lines, 5)
            )
            self.assertEqual(len(S.equal_size_best(train, 5)) > 2, covers, seed)

    def test_search_reports_both_tied_groupings(self):
        vecs = grid([(0, 0), (0, 1), (1, 0), (1, 1)], 0.7, 0.7)
        got = S.best_groupings(vecs, S.restart_log(vecs, 2, random.Random(3), 40))
        self.assertEqual({g["partition"] for g in got}, set(S.equal_size_best([(0, 0), (0, 1), (1, 0), (1, 1)], 2)))
        self.assertTrue(all(S.close(g["loss"], 0.98) for g in got))

    def test_size_of_a_drops_out_once_grouped_by_a(self):
        rests = []
        for s_a in (1.6, 0.7):
            with S.sizes(s_a, 0.7):
                x, _, train, _ = W.make_world(90001)
            vecs = [x[p] for p in train]
            centres = S.group_means(vecs, S.by_value(train, lambda o: o[0]))
            rests.append([v for vec in vecs for v in S.leftover(vec, centres)])
        self.assertLess(max(abs(p - q) for p, q in zip(*rests)), 1e-12)


class Ties(unittest.TestCase):
    def test_tied_messages_share_the_weight(self):
        c1 = [[0.0, 0.0], [2.0, 0.0], [9.0, 9.0]]
        c2 = [[1.0, 0.0], [-1.0, 0.0], [0.0, 5.0]]
        self.assertEqual(S.messages([1.0, 0.0], c1, c2), [(0.5, 0, 0), (0.5, 1, 1)])
        self.assertEqual(S.messages([0.0, 0.0], c1, c2), [(0.5, 0, 0), (0.5, 0, 1)])
        self.assertEqual(S.messages([1.2, 0.0], c1, c2), [(1.0, 1, 1)])

    def test_rounding_does_not_break_a_tie(self):
        self.assertEqual(S.all_nearest([0.1 + 0.2], [[0.0], [0.6]]), [0, 1])
        self.assertEqual(S.all_nearest([0.3001], [[0.0], [0.6]]), [1])

    def test_a_loss_reached_twice_may_still_be_unsettled(self):
        """Counting hits passes a search whose two halves disagree. The settled flag does not."""
        late = [(5.0, None)] * 150 + [(4.0, None)] * 2 + [(5.0, None)] * 148
        both = [(4.0, None)] + [(5.0, None)] * 298 + [(4.0 + 1e-12, None)]
        self.assertFalse(S.settled(late))
        self.assertTrue(S.settled(both))

    def test_the_second_step_gets_300_restarts_and_carries_the_flag(self):
        world = W.make_world(90001)
        vecs = [world[0][p] for p in world[2]]
        c1 = S.group_means(vecs, S.by_value(world[2], lambda o: o[0]))
        fit, asked = S.restart_log, []

        def six_are_enough_here(v, k, rng, restarts):
            asked.append(restarts)
            log = fit(v, k, rng, 6)
            low = min(log, key=lambda e: e[0])
            worse = (low[0] + 1.0, low[1])
            return [worse] * 3 + [low] * 3  # the lowest loss turns up in the second half only

        with mock.patch.object(S, "restart_log", six_are_enough_here):
            self.assertIs(S.score_grouping(90001, world, c1)["second_step_settled"], False)
        self.assertEqual(asked, [300])


class PartB(unittest.TestCase):
    def test_world_by_hand(self):
        x, train = S.part_b_world(90001, "b_louder")
        y, same = S.part_b_world(90001, "c_louder")
        self.assertEqual(train, same)
        self.assertEqual(len(train), 16)
        b2, c2 = 0.49 * 1.25, 0.49 / 1.25
        self.assertAlmostEqual(W.sqdist(x[(0, 0)], x[(0, 1)]), 2 * (b2 + c2))  # share a
        self.assertAlmostEqual(W.sqdist(x[(0, 1)], x[(2, 1)]), 2 * (2.56 + c2))  # share b
        self.assertAlmostEqual(W.sqdist(x[(0, 1)], x[(1, 0)]), 2 * (2.56 + b2))  # share c
        self.assertAlmostEqual(W.sqdist(y[(0, 1)], y[(1, 0)]), 2 * (2.56 + c2))

    def test_label_by_hand(self):
        def code(f):
            return [{f(o): 1.0} for o in S.OBJECTS]
        self.assertEqual(S.label(code(lambda o: o[1])), ("b", {"b": 25.0, "c": 5.0}))
        self.assertEqual(S.label(code(lambda o: (2 * sum(o) + 1) % 5)), ("c", {"b": 5.0, "c": 25.0}))
        self.assertEqual(S.label(code(lambda o: o[0]))[0], "neither")
        five_wrong, six_wrong = code(lambda o: o[1]), code(lambda o: o[1])
        for i in range(6):
            wrong = {(S.OBJECTS[i][1] + 1) % 5: 1.0}
            six_wrong[i] = wrong
            if i < 5:
                five_wrong[i] = wrong
        # Row a = 0 has all five symbols shifted by one: 20 of 25 still follow b.
        self.assertEqual((S.label(five_wrong)[0], S.label(five_wrong)[1]["b"]), ("b", 20.0))
        self.assertEqual((S.label(six_wrong)[0], S.label(six_wrong)[1]["b"]), ("neither", 19.0))
        self.assertEqual(S.label([{0: 0.5, 1: 0.5}] * 25)[0], "neither")

    def test_true_loss_by_hand(self):
        vecs = [[0.0], [2.0], [5.0]]
        self.assertEqual(S.true_loss(vecs, [(0, 0), (1, 0), (2, 1)], lambda o: o[1]), 2.0)


def split(labels, loss=1.0, first=True, b=1.0, c=1.0):
    return {"labels": labels, "loss2": loss, "first_symbol_is_a": first, "loss2_if_grouped_by_b": b, "loss2_if_grouped_by_c": c}


def a_row(seed, groupings, first=7):
    """One made-up Part A world: [(kind, score, whether its second step settled), ...]."""
    found = [{"kind": k, "at_floor": True, "hits": 2, "unseen": u} for k, u, _ in groupings]
    score = sum(u for _, u, _ in groupings) / len(groupings)
    e = {"at_floor": True, "unseen": score, "unseen_weighted_by_hits": score, "groupings": found}
    return {"seed": seed, "tied": any(k == "mixed" for k, _, _ in groupings), "effort": {"6": e, "300": e},
            "restarts_at_floor": 3, "first_restart_at_floor": first, "archived_episode_unseen": 1.0, "shuffled_unseen": 0.0,
            "every_best_grouping": [{"kind": k, "unseen": u, "second_step_settled": s} for k, u, s in groupings]}


class Reading(unittest.TestCase):
    def test_part_a_table(self):
        self.assertEqual([S.side(c) for c in ([0.85, 1], [0.2, 0.849], [0.84, 0.86], [0.8, 0.85])],
                         ["above", "below", "straddles", "straddles"])
        self.assertEqual(S.agreed(["below"] * 4), "below")
        self.assertEqual(S.agreed(["below", "below", "below", "straddles"]), "straddles")
        self.assertEqual(S.read_a("above", "above", 0, 0), "not_needed")
        self.assertEqual(S.read_a("above", "below", 9, 9), "tie_breaker")
        self.assertEqual(S.read_a("above", "straddles", 0, 0), "tied_undecided")
        self.assertEqual(S.read_a("below", "above", 10, 6), "search")
        self.assertEqual(S.read_a("below", "above", 10, 5), "later_step")
        self.assertEqual(S.read_a("straddles", "below", 10, 9), "undecided")

    def test_louder_part(self):
        self.assertEqual([S.read_follow(n) for n in (32, 31, 9, 8)], ["follows", "mixed", "mixed", "does not follow"])
        self.assertIsNone(S.loud_failure(split(["b"]), "b"))
        self.assertEqual(S.loud_failure(split(["b"], first=False), "b"), "first symbol not a")
        self.assertEqual(S.loud_failure(split(["neither"], loss=1.1), "b"), "search")
        self.assertEqual(S.loud_failure(split(["neither"], loss=1.0), "b"), "another grouping fits as well or better")
        self.assertEqual(S.loud_failure(split(["b", "neither"], loss=0.9), "b"), "another grouping fits as well or better")

    def test_dice(self):
        self.assertEqual(S.dice_kind(split(["b"]), split(["b"], loss=1.2)), "settled")
        self.assertEqual(S.dice_kind(split(["b"]), split(["c"], loss=1.2)), "search")
        self.assertEqual(S.dice_kind(split(["b"]), split(["c"])), "open")
        self.assertEqual(S.dice_kind(split(["b", "c"]), split(["b", "c"])), "open")
        self.assertEqual(S.dice_kind(split(["b"]), split(["c"], first=False)), "search")
        self.assertEqual(S.read_dice(["settled"] * 33 + ["search"] * 7), "settled")
        self.assertEqual(S.read_dice(["settled"] * 32 + ["search"] * 5 + ["open"] * 3), "search")
        self.assertEqual(S.read_dice(["settled"] * 32 + ["search"] * 4 + ["open"] * 4), "open")

    def test_interval(self):
        self.assertEqual(S.interval([0.5] * 12), [0.5, 0.5])
        lo, hi = S.interval([0.0, 1.0] * 50)  # standard error 0.05
        self.assertAlmostEqual(lo, 0.40, delta=0.011)
        self.assertAlmostEqual(hi, 0.60, delta=0.011)

    def test_tied_worlds_do_not_dilute_untied_ones(self):
        rows = [a_row(i, [("mixed", 0.65, True)] if i % 3 == 0 else [("A", 0.98, True)]) for i in range(120)]
        out = S.summarize_a(rows, rows[:60], rows[:60])
        self.assertGreater(out["overall_mean_decides_nothing"], S.BAR)  # the mean alone would mislead
        self.assertEqual(out["reading"]["key"], "tie_breaker")
        self.assertEqual(out["tied"]["four_readings"], ["below"] * 4)
        self.assertEqual(out["search"]["original"]["found_within_6"], 0)
        self.assertEqual(out["search"]["original"]["found_within_60"], 60)

    def test_a_weak_second_search_is_not_read_as_the_effect_of_a_tie(self):
        """Every tied world: A scores 0.98, two mixed groupings score 0.30. Mean 0.527, below the bar."""
        for calm, key in ((True, "tie_breaker"), (False, "tied_undecided")):
            tied = [("A", 0.98, True), ("mixed", 0.30, calm), ("mixed", 0.30, calm)]
            rows = [a_row(i, tied if i % 3 == 0 else [("A", 0.98, True)]) for i in range(120)]
            out = S.summarize_a(rows, rows[:60], rows[:60])
            self.assertEqual(out["tied"]["four_readings"], ["below"] * 3 + ["below" if calm else "above"])
            self.assertEqual(out["reading"]["key"], key)
            self.assertEqual(out["tied"]["mixed_groupings_not_settled"], 0 if calm else 80)
            self.assertEqual(out["tied"]["mixed_mean_settled_only"] is None, not calm)

    def test_nothing_settled_decides_nothing(self):
        rows = [a_row(i, [("mixed", 0.3, False)] if i % 3 == 0 else [("A", 0.98, True)]) for i in range(120)]
        self.assertEqual(S.summarize_a(rows, rows[:60], rows[:60])["reading"]["key"], "tied_undecided")

    def test_easier_search_is_said_only_when_the_counts_show_it(self):
        def say(lead):
            equal = [a_row(i, [("mixed" if i % 3 == 0 else "A", 1.0, True)], first=7) for i in range(120)]
            gap = [a_row(i, [("A", 1.0, True)], first=6 if i < lead else 7) for i in range(60)]
            out = S.summarize_a(equal, gap, gap)
            self.assertEqual(out["reading"]["key"], "not_needed")
            return out["reading"]["say"], out["gap_made_search_easier"]
        for lead in (0, 1, 11):
            self.assertEqual(say(lead), ("The size gap was not needed.", False))
        self.assertEqual(say(12), ("The size gap was not needed. It made the search easier.", True))

    def test_part_b_summary(self):
        good = {"6": split(["b"]), "300": split(["b"], b=1.0, c=2.0)}
        other = {"6": split(["c"]), "300": split(["c"], b=2.0, c=1.0)}
        rows = [{"seed": i, "equal": {"dice1": good, "dice2": good}, "b_louder": good, "c_louder": other} for i in range(40)]
        out = S.summarize_b(rows)["300"]
        self.assertEqual(out["louder_part"]["worlds_following_both_ways"], 40)
        self.assertEqual(out["louder_part"]["largest_kinds"], [])
        self.assertEqual(out["equal_loudness"]["settled_on_the_cheaper_true_part"], 40)
        self.assertEqual(out["equal_loudness"]["key"], "settled")
        blank = {"6": split(["neither"]), "300": split(["neither"])}
        for row in rows[:21]:
            row["equal"] = {"dice1": blank, "dice2": blank}
        self.assertEqual(S.summarize_b(rows)["300"]["equal_loudness"]["key"], "settled_neither")
        rows[0]["b_louder"] = rows[0]["c_louder"] = {"6": blank["6"], "300": split(["neither"], loss=9.0)}
        loud = S.summarize_b(rows)["300"]["louder_part"]  # one world, two failed directions
        self.assertEqual((loud["worlds_following_both_ways"], loud["failures_by_kind"]), (39, {"search": 2}))

    def test_every_sentence_the_code_can_print_is_in_the_plan(self):
        plan = " ".join((HERE / "PROTOCOL.md").read_text().split())
        for table in (S.READ_A, S.READ_LOUD, S.READ_DICE):
            for say in table.values():
                self.assertIn(say, plan)
        self.assertIn(S.EASIER, plan)


class Freeze(unittest.TestCase):
    def test_planned_seeds(self):
        def seeds(part, ratio):
            return [s for p, r, block in S.BLOCKS.values() if (p, r) == (part, ratio) for s in block]
        self.assertEqual(seeds("A", "equal"), list(range(630001, 630121)))
        self.assertEqual(seeds("A", "original"), list(range(630001, 630061)))
        self.assertEqual(seeds("A", "1.25"), list(range(630001, 630061)))
        self.assertEqual(seeds("B", None), list(range(640001, 640041)))
        self.assertEqual(list(S.BLOCKS), [f"A{i}" for i in range(1, 33)] + [f"B{i}" for i in range(1, 6)])

    def test_a_changed_file_stops_the_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            here = Path(tmp)
            for name in S.LOCKED:
                shutil.copy(HERE / name, here / name)
            with mock.patch.object(S, "HERE", here), mock.patch.object(S, "RAW", here / "raw"):
                S.write_freeze()
                S.verify_freeze()
                with (here / "PROTOCOL.md").open("a") as f:
                    f.write("one more word\n")
                with self.assertRaisesRegex(RuntimeError, "changed after the freeze"):
                    S.run_block("A1")
                with self.assertRaisesRegex(RuntimeError, "changed after the freeze"):
                    S.summarize()
                S.write_freeze()
                with self.assertRaisesRegex(RuntimeError, "blocks missing"):
                    S.summarize()
                (here / "raw").mkdir()
                with self.assertRaisesRegex(RuntimeError, "already exist"):
                    S.write_freeze()
                (here / "raw" / "A1.json").write_text("{}")
                with self.assertRaisesRegex(RuntimeError, "one pass only"):
                    S.run_block("A1")

    def test_committed_freeze_matches(self):
        if not (HERE / "FREEZE-SPEC.json").exists():
            self.skipTest("not frozen yet")
        S.verify_freeze()
        self.assertEqual(json.loads((HERE / "FREEZE-SPEC.json").read_text())["source"]["sha256"], W.SOURCE_SHA256)


if __name__ == "__main__":
    unittest.main()
