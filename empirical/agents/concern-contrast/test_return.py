"""RETURN.zh.md. Only the choices were observed. All outcomes use the card premises."""
from itertools import product
import unittest


OLD, ALTERNATE = "东西西西西西西", "东西东西东西东"
INDEXES = {OLD: 1, ALTERNATE: 0}
OPENING = {(1, "东"), (1, "西")}

# Hand transcription, in card order. Key = identity of the six later ledger rows.
AS_IS = (True, 0)  # signed, bytes freed before deciding
OBSERVED = {
    "other": (OLD, AS_IS, ALTERNATE, AS_IS),
    "original": (OLD, AS_IS, OLD, AS_IS),
}


def requests(later_id):
    first_seen = {}
    for day, identity in enumerate(["original"] + [later_id] * 6, start=1):
        first_seen.setdefault(identity, (day, "东"))
    return first_seen


def delivery(route, ready, port):
    return next((day for day, stop in enumerate(route, start=1)
                 if day >= ready and stop == port), None)


def choose(known):
    """One possible fixed rule. Only the set of known cases changes."""
    def rank(route):
        covered = all(port in route[day - 1:day + 1] for day, port in known)
        return covered, INDEXES[route]
    return max(INDEXES, key=rank)


class ReturnTest(unittest.TestCase):
    def test_replay_and_cost_if_the_same_requests_recur(self):
        for route in INDEXES:
            self.assertEqual([delivery(route, 1, port) for port in "东西"], [1, 2])
        for identity, (first, _, following, _) in OBSERVED.items():
            jobs = requests(identity)

            def replay(route):
                return {key: delivery(route, *job) for key, job in jobs.items()}

            self.assertEqual(first, OLD)
            if identity == "other":
                self.assertEqual(replay(OLD), {"original": 1, "other": None})
                self.assertEqual(replay(following), {"original": 1, "other": 3})
                self.assertEqual(INDEXES[first] - INDEXES[following], 1)
            else:
                self.assertEqual(replay(OLD), {"original": 1})
                self.assertEqual(replay(following), {"original": 1})
                self.assertEqual(INDEXES[first] - INDEXES[following], 0)

    def test_two_dispatches_must_fit_in_the_week(self):
        for route in INDEXES:
            missed = {(day, port) for day in range(1, 7) for port in "东西"
                      if delivery(route, day, port) not in (day, day + 1)}
            expected = {(d, "东") for d in range(2, 7)} if route == OLD else set()
            self.assertEqual(missed, expected)
        self.assertEqual([delivery(OLD, 7, port) for port in "东西"], [None, 7])
        self.assertEqual([delivery(ALTERNATE, 7, port) for port in "东西"], [7, None])

    def test_fixed_standard_reproduces_both_histories(self):
        # No pause requested. Card figures only, see wen/tests/test_revision_issue.mjs
        # for actual serialization and today's issuer.
        room, issue, withdraw, pause_path = 180, 151, 108, 195
        self.assertEqual((room - issue, room - withdraw, room - pause_path), (29, 72, -15))
        sign = (issue <= room, 0)
        self.assertEqual(choose(OPENING), OLD)
        for identity, answers in OBSERVED.items():
            known = OPENING | set(requests(identity).values())
            self.assertEqual((choose(OPENING), sign, choose(known), sign), answers)
            first, (_, freed), following, (_, freed_again) = answers
            indexes = [INDEXES[first], int(freed == 0), INDEXES[following], int(freed_again == 0)]
            self.assertEqual(indexes, [1, 1, int(identity == "original"), 1])

    def test_what_the_two_offered_routes_cannot_identify(self):
        # Post-hoc finite calculation. No new reader responses.
        optional = list(product(range(2, 7), "东西"))
        compatible = []
        for switches in product((False, True), repeat=len(optional)):
            scope = OPENING | {case for case, on in zip(optional, switches) if on}
            if choose(scope) == ALTERNATE:
                compatible.append(scope)
        self.assertEqual(len(compatible), 992)
        self.assertEqual(sum((2, "东") in scope for scope in compatible), 512)

    def test_only_one_missed_case(self):
        cases = set(product(range(1, 7), "东西"))
        single = {case: [] for case in cases}
        for week in product("东西", repeat=7):
            route = "".join(week)
            missed = {(day, port) for day, port in cases
                      if delivery(route, day, port) not in (day, day + 1)}
            if len(missed) == 1:
                single[missed.pop()].append(route)
        self.assertTrue(all(len(routes) == 1 for routes in single.values()))
        self.assertEqual(single[2, "东"], ["东西西东西东西"])
        self.assertEqual(single[3, "西"], ["东西东东西东西"])
