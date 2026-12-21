"""Reconstruct what the same public transcript leaves open at each handoff."""

import unittest
from itertools import product

from mirror.calibration import example
from mirror.renewal import evaluate


def observe(nodes, *replies):
    here = nodes[0]
    for action, reply in replies:
        here = nodes[here["probes"][action][reply]]
    return here


def choices(node):
    return {value for _, value in node["possible"]}


class CalibrationTests(unittest.TestCase):
    def test_raw_pairs_with_one_possible_error_per_reading(self):
        # Enumerate hidden wiring and actual flips, rather than assuming a
        # majority rule. Zero means no flip. The persistent faulty source
        # is allowed to give a truthful report on either or both readings.
        for n in range(1, 6):
            faults = [0, *(1 << i for i in range(n))]
            words = range(1 << n)
            for moving in (False, True):
                pairs = set()
                for wire, ref_error, item_error in product(words, faults, faults):
                    if not moving and ref_error and item_error and ref_error != item_error:
                        continue
                    pairs.add((wire ^ ref_error, wire ^ item_error))
                opposite = {(c, r ^ ((1 << n) - 1)) for c, r in pairs}
                self.assertEqual(pairs.isdisjoint(opposite), n >= (5 if moving else 3))
                if n == (5 if moving else 3):
                    # At the threshold every reference word requires a
                    # different decoder for the next raw reading.
                    self.assertEqual(len(pairs | opposite), len(words) ** 2)
                    decoders = {tuple((c, r) in pairs for r in words) for c in words}
                    self.assertEqual(len(decoders), len(words))

    def test_eight_calibrations_must_remain_distinct_even_after_the_same_verdict(self):
        nodes = evaluate(example())["nodes"]
        words = ["".join(w) for w in product("01", repeat=3)]
        # Every first answer below is false. Recover the second answer from
        # the reachable information state, independently of the chosen policy.
        decoders = set()
        for c in words:
            first = observe(nodes, ("calibrate", c), ("read", c))
            self.assertEqual(choices(first), {False})
            second = nodes[first["handoff"]["next"]]
            decoder = []
            for r in words:
                actual = choices(nodes[second["probes"]["read"][r]])
                value = sum(a != b for a, b in zip(c, r)) >= 2
                self.assertEqual(actual, {value})
                decoder.append(value)
            decoders.add(tuple(decoder))
        self.assertEqual(len(decoders), 8)

    def test_retain_a_reading_without_knowing_which_group_can_fail(self):
        result = evaluate(example())
        self.assertEqual((result["kind"], result["once"], result["depth"]), ("renewable", 1, 2))
        self.assertEqual(result["first"], {"open": 1, "calibrate": None, "read": None})
        nodes = result["nodes"]
        for reply in nodes[0]["probes"]["read"]:
            self.assertEqual(choices(observe(nodes, ("read", reply))), {False, True})
        first = observe(nodes, ("calibrate", "000"), ("read", "000"))
        self.assertEqual(len(first["possible"]), 3)  # Any group might have agreed by chance.
        self.assertFalse(first["answer"])
        second = nodes[first["handoff"]["next"]]
        self.assertEqual(choices(second), {False, True})
        self.assertEqual((second["ask"], second["level"]), ("read", 1))
        self.assertTrue(nodes[second["probes"]["read"]["101"]]["answer"])
        opened = observe(nodes, ("open", "1"))
        self.assertTrue(opened["answer"])
        self.assertEqual(nodes[opened["handoff"]["next"]]["rounds"], 0)

    def test_copies_do_not_replace_a_third_source(self):
        packet = example(groups=2)
        for copy in (False, True):
            if copy:
                for menu in packet["states"].values():
                    for action in ("calibrate", "read"):
                        for branch in menu[action]:
                            if branch[0].isdigit():
                                branch[0] += branch[0][0]
            result = evaluate(packet)
            self.assertEqual(result["rounds"], 1)
            suffix = "0" if copy else ""
            node = observe(result["nodes"], ("calibrate", "00" + suffix), ("read", "01" + suffix))
            self.assertEqual(choices(node), {False, True})

    def test_one_bad_group_per_use_differs_from_one_for_the_pair(self):
        trace = (("calibrate", "000"), ("read", "001"))
        fixed = evaluate(example(refill=2))
        moving = evaluate(example(moving=True, refill=2))
        self.assertIsNone(fixed["rounds"])
        self.assertEqual(choices(observe(fixed["nodes"], *trace)), {False})
        self.assertEqual(choices(observe(moving["nodes"], *trace)), {False, True})
        self.assertEqual(moving["rounds"], 1)

    def test_effect_of_rewiring_at_the_handoff(self):
        # With fresh wiring each time, each ordinary answer costs two.
        # The last item can still be opened without charge.
        for capacity, refill, count in ((1, 2, 1), (2, 1, 2), (3, 1, 3), (2, 2, None)):
            with self.subTest(capacity=capacity, refill=refill):
                result = evaluate(example(stable=False, capacity=capacity, refill=refill))
                self.assertEqual(result["rounds"], count)
                self.assertEqual(result["once"], 1)
                self.assertEqual(result["depth"], 2 if count is None else None)

    def test_opening_is_the_only_fallback(self):
        packet = example(stable=False)
        for actions in packet["states"].values():
            del actions["open"]
        self.assertEqual(evaluate(packet)["rounds"], 1)
        for actions in packet["states"].values():
            del actions["calibrate"]
        self.assertEqual(evaluate(packet)["rounds"], 0)
