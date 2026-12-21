"""Can we answer this case and leave someone able to answer the next one?"""

from itertools import product
from math import inf
import unittest

from mirror.renewal import evaluate


def packet(initial, states, handoff):
    return {"schema": "dao-renewal-v1", "question": "Is this reading positive?",
            "initial": initial, "states": states, "handoff": handoff}


def instruments(routes, visible=True):
    # Both readings give the current bit. Slow needs one extra setup step.
    # Each route names possible instruments at handoff. d can never read.
    def fresh(options):
        return [[s if visible else "next", s + bit if s != "d" else "d", bit == "y"]
                for s in options for bit in "ny"]

    states = {"d": {q: [["?", "d"]] for q in ("fast", "slow")}}
    handoff = {"d": fresh("d")}
    for s in "ab":
        for bit in "ny":
            name = s + bit
            states[name] = {"fast": [[bit, s + "fast"]], "slow": [["ready", name + "prep"]]}
            states[name + "prep"] = {q: [[bit, s + "slow"]] for q in ("fast", "slow")}
            handoff[name] = handoff[name + "prep"] = fresh("d")
        for mode in ("fast", "slow"):
            used = s + mode
            states[used] = {q: [["spent", used]] for q in ("fast", "slow")}
            handoff[used] = fresh(routes[used])
    return packet({"an": False, "ay": True}, states, handoff)


class RenewalTests(unittest.TestCase):
    def check(self, task, rounds, once, depth):
        result = evaluate(task)
        self.assertEqual(result["kind"], "renewable" if rounds is None else "limited")
        self.assertEqual((result["rounds"], result["once"], result["depth"]), (rounds, once, depth))
        nodes = result["nodes"]
        beliefs = [{tuple(pair) for pair in n["possible"]} for n in nodes]
        self.assertEqual(beliefs[0], set(task["initial"].items()))
        self.assertEqual(nodes[0]["rounds"], rounds)
        budget = [inf if n["rounds"] is None else n["rounds"] for n in nodes]

        def check_edges(edges, transitions):
            expected = {}
            for reply, state, truth in transitions:
                expected.setdefault(reply, set()).add((state, truth))
            self.assertEqual(edges.keys(), expected.keys())
            for reply, index in edges.items():
                self.assertTrue(0 <= index < len(nodes))
                self.assertEqual(beliefs[index], expected[reply])

        for i, node in enumerate(nodes):
            b = beliefs[i]
            values = {v for _, v in b}
            self.assertTrue(b)
            self.assertGreaterEqual(budget[i], 0)
            self.assertEqual(node["probes"].keys(), next(iter(task["states"].values())).keys())
            for q, edges in node["probes"].items():
                check_edges(edges, ((r, t, v) for s, v in b for r, t in task["states"][s][q]))
                # To witness a finite upper bound, one reply per probe stays
                # at or below the bound. One handoff must strictly lower it.
                if budget[i] < inf:
                    self.assertTrue(any(budget[j] <= budget[i] for j in edges.values()))
            handoff = node["handoff"]
            check_edges(handoff, (e for s, _ in b for e in task["handoff"][s]) if len(values) == 1 else ())
            if handoff and budget[i] < inf:
                self.assertTrue(any(budget[j] < budget[i] for j in handoff.values()))
            # The selected plan certifies the lower bound under every reply.
            # In particular a cycle of probes alone cannot count as renewal.
            if budget[i] == 0:
                continue
            self.assertNotEqual("answer" in node, "ask" in node)
            if "answer" in node:
                self.assertEqual(values, {node["answer"]})
                self.assertEqual(node["level"], 0)
                self.assertTrue(all(budget[j] >= budget[i] - 1 for j in handoff.values()))
            else:
                self.assertGreater(node["level"], 0)
                for j in node["probes"][node["ask"]].values():
                    self.assertGreaterEqual(budget[j], budget[i])
                    if budget[j] == budget[i]:
                        self.assertLess(nodes[j]["level"], node["level"])
        return nodes[0]

    def test_all_256_visible_route_tables(self):
        # Enumerate the four pairs of choices directly. If d can be forced,
        # the shortest route to it is a -> d or a -> b -> d. Otherwise the
        # same choices can be repeated, using the type shown at handoff.
        for options in product(("a", "b", "ab", "ad"), repeat=4):
            routes = dict(zip(("afast", "aslow", "bfast", "bslow"), options))
            plans = []
            for cost, a in enumerate(options[:2], start=1):
                for b in options[2:]:
                    length = 1 if "d" in a else 2 if "b" in a and "d" in b else inf
                    plans.append((length, cost))
            best = max(length for length, _ in plans)
            with self.subTest(routes=routes):
                if best == inf:
                    depth = min(cost for length, cost in plans if length == inf)
                    self.check(instruments(routes), None, 1, depth)
                else:
                    self.check(instruments(routes), best, 1, None)

    def test_hiding_the_next_instrument_costs_the_third_answer(self):
        routes = {"afast": "ab", "aslow": "d", "bfast": "d", "bslow": "ab"}
        self.check(instruments(routes), None, 1, 1)
        self.check(instruments(routes, visible=False), 2, 1, None)

    def test_known_answer_can_need_protection_before_submission(self):
        lost = [["?", "dead", False], ["?", "dead", True]]
        task = packet({"a": True}, {
            "a": {"protect": [["ok", "safe"]]},
            "safe": {"protect": [["ok", "safe"]]},
            "dead": {"protect": [["?", "dead"]]},
        }, {"a": lost, "safe": [["yes", "a", True], ["no", "a", False]], "dead": lost})
        self.assertEqual(self.check(task, None, 0, 1)["ask"], "protect")
        self.assertEqual(evaluate(task, limit=1)["kind"], "unknown")
        task["states"]["a"]["protect"].append(["delay", "a"])
        self.check(task, 1, 0, None)

    def test_finite_supply_is_used_once_per_submission(self):
        for n in (0, 1, 7):
            states = {f"s{i}": {"wait": [["tick", f"s{i}"]]} for i in range(n + 1)}
            handoff = {f"s{i}": [["next", f"s{i-1}", True]] for i in range(1, n + 1)}
            handoff["s0"] = [["?", "s0", False], ["?", "s0", True]]
            self.check(packet({f"s{n}": True}, states, handoff), n + 1, 0, None)
            if n:
                # Waiting forever can preserve both hypotheses without ever
                # allowing the first submission.
                self.check(packet({"s0": False, f"s{n}": True}, states, handoff), 0, None, None)

    def test_invalid_handoff_cannot_create_a_guarantee(self):
        for invalid in ({}, {"a": []}, {"a": [["?", "a"]]}, {"a": [["?", "b", True]]},
                        {"a": [["?", "a", 1]]}, {"a": [["", "a", True]]}):
            with self.subTest(handoff=invalid), self.assertRaises(ValueError):
                evaluate(packet({"a": True}, {"a": {"ask": [["no", "a"]]}}, invalid))
