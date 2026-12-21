"""Knowing the remaining options and knowing whether they can still be checked."""
from itertools import product
import unittest

from mirror.inquiry import evaluate

if __package__:
    from .revise import actions, answers
    from .take_replay import assignments
else:
    from revise import actions, answers
    from take_replay import assignments


PILE = ("A", "B", "C", "AC")


def archive(index=False):
    # The reader is remote, with no view of the remaining ticket. A's receipt
    # either survives under its ticket number or has disappeared completely.
    facts, probes = {}, {}
    for route, left in assignments(PILE, "ABC"):
        for saved in (False, True):
            label = "r" + "".join(str(i + 1) for i in route) + ("s" if saved else "x")
            facts[label] = any("C" in PILE[i] for i in left)
            probes[label] = {"one": saved and route[0] == 0, "four": saved and route[0] == 3}
            if index:
                probes[label]["any"] = any(probes[label].values())
    return facts, probes


def opportunity(facts, probes, budget):
    """A certificate on some actual path. Never give the reader the hidden path."""
    result = dict.fromkeys(facts, False)
    for plan in product(next(iter(probes.values())), repeat=budget):
        groups = {}
        for state, row in probes.items():
            groups.setdefault(tuple(row[q] for q in plan), []).append(state)
        for group in groups.values():
            if len({facts[s] for s in group}) == 1:
                for s in group:
                    result[s] = True
    return result


def inquiry(labels, probes, budget):
    """Keep the label from before any lookup. All lookups spend one chance."""
    states = {}
    for s, row in probes.items():
        for k in range(budget + 1):
            states[f"{s}_{k}"] = {
                action: [[str(bit), f"{s}_{k-1}"]] if k else [["closed", f"{s}_0"]]
                for action, bit in row.items()}
    return evaluate({"schema": "dao-inquiry-v1", "question": "核对查阅前的事实",
                     "initial": {f"{s}_{budget}": y for s, y in labels.items()}, "states": states})


class MovingBoundary(unittest.TestCase):
    def test_one_path_is_not_the_actual_path(self):
        paths = {tuple(i+1 for i in route): any("C" in PILE[i] for i in left)
                 for route, left in assignments(PILE, "ABC")}
        self.assertEqual(paths, {(1, 2, 3): True, (1, 2, 4): True, (4, 2, 3): False})
        self.assertEqual(answers(*actions("取取取取", ((1, 2, 4, 5),))), (True,))

    def test_identical_opportunities_different_ability_to_recognize_them(self):
        facts, probes = archive()
        possible = opportunity(facts, probes, 1)
        self.assertEqual(possible, {s: s.endswith("s") for s in facts})
        self.assertEqual(opportunity(facts, probes, 2), possible)
        for k in (1, 2):
            result = inquiry(facts, probes, k)
            self.assertEqual(result["kind"], "blocked")
            self.assertEqual(set(result["evidence"]), {"yes", "no"})
        self.assertEqual(inquiry(possible, probes, 1)["kind"], "blocked")
        self.assertEqual(inquiry(possible, probes, 2)["depth"], 2)
        # After the last query nobody still undecided can find out. That
        # does not reveal whether there was a way to do so *before* asking.
        self.assertFalse(any(opportunity(facts, probes, 0).values()))

    def test_checking_the_boundary_can_spend_the_last_chance(self):
        facts, probes = archive(index=True)
        possible = opportunity(facts, probes, 1)
        self.assertEqual(possible, opportunity(*archive(), 1))
        self.assertEqual(inquiry(possible, probes, 1)["first"],
                         {"any": 1, "one": None, "four": None})
        for saved in (True, False):
            group = {s: y for s, y in facts.items() if probes[s]["any"] == saved}
            self.assertEqual(set(group.values()), {False, True})
            self.assertFalse(inquiry(group, probes, 0)["evidence"])
            result = inquiry(group, probes, 1)
            if saved:
                self.assertEqual(result["depth"], 1)
            else:
                self.assertEqual(result["kind"], "blocked")
                self.assertFalse(result["evidence"])

    def test_one_policy_for_all_opportunities(self):
        facts, probes = archive(index=True)
        could = opportunity(facts, probes, 1)
        # A verdict is about the opening of the archive, even after it closes.
        goal = {s: y if could[s] else None for s, y in facts.items()}
        self.assertEqual(set(goal.values()), {True, False, None})
        # No first lookup separates all three verdicts. The index separates
        # presence from absence but leaves both truth values together.
        for action in ("any", "one", "four"):
            self.assertTrue(any(len({goal[s] for s, p in probes.items() if p[action] == a}) > 1
                                for a in (False, True)))
        # With two lookups both policies work. Each branches on the reply alone.
        for s, p in probes.items():
            via_index = p["one"] if p["any"] else None
            direct = True if p["one"] else (False if p["four"] else None)
            self.assertIs(via_index, goal[s])
            self.assertIs(direct, goal[s])
