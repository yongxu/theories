"""Check the census against a direct simulation that shares none of its shortcuts (two live bodies)."""
import itertools
import unittest

import census as c

M, GONE = 2, 2
LONG = 9  # more steps than there are pairs of bodies


def go(table, body, doing):
    return GONE if body == GONE else table[2 * body + doing]


def lasts(table, rule):
    body = 0
    for _ in range(LONG):
        if body == GONE:
            return False
        body = go(table, body, rule[body])
    return body != GONE


def course_exists(w, v):
    front = {(0, 0)}
    for _ in range(LONG):
        front = {(go(w, x, a), go(v, y, a)) for x, y in front for a in (0, 1)}
        front = {p for p in front if GONE not in p}
    return bool(front)


def history_exists(w, v, x=0, y=0, n=6):
    if GONE in (x, y):
        return False
    if n == 0:
        return True
    if x == y:
        return any(history_exists(w, v, go(w, x, a), go(v, y, a), n - 1) for a in (0, 1))
    return alone(w, x, n) and alone(v, y, n)


def alone(t, x, n):
    if x == GONE:
        return False
    return n == 0 or any(alone(t, go(t, x, a), n - 1) for a in (0, 1))


class Census(unittest.TestCase):
    def test_against_direct_simulation(self):
        rules = list(itertools.product((0, 1), repeat=M))
        want = {}
        for w in c.tables(M):
            if not lasts(w, (0, 0)):
                continue
            path, body = set(), 0
            for _ in range(LONG):
                path.add(body)
                body = go(w, body, 0)
            for v in c.tables(M):
                if lasts(v, (0, 0)) or not any(lasts(v, r) for r in rules):
                    continue
                if course_exists(w, v):
                    want["common_course"] = want.get("common_course", 0) + 1
                    continue
                both = [r for r in rules if lasts(w, r) and lasts(v, r)]
                free = [r for r in both if all(r[z] == 0 for z in path)]
                if any(sum(r) == 1 for r in free):
                    kind = "free_one"
                elif free:
                    kind = "free_many"
                elif any(sum(r) == 1 for r in both):
                    kind = "touch_one"
                elif both:
                    kind = "touch_many"
                else:
                    kind = "none_history" if history_exists(w, v) else "none_outside"
                for key in ("needs", kind):
                    want[key] = want.get(key, 0) + 1
                if any(lasts(v, r) for r in rules if sum(r) == 1):
                    want["mark_one"] = want.get("mark_one", 0) + 1
        self.assertEqual(c.needing_exact(M), want)

    def test_lean_witnesses(self):
        # blindThenReading: well, worn, gone
        easy, hard = (0, 2, 2, 0), (1, 2, 2, 0)
        sw, sv = c.summary(easy, 2), c.summary(hard, 2)
        self.assertFalse(c.common_course(easy, hard, 2))
        self.assertEqual(c.classify(sw[0], sw[1], sv[1], 2), "free_one")
        # writtenThenLost: start, red, blue, meet, gone
        red = (1, 1, 3, 3, 3, 3, 0, 4)
        blue = (2, 2, 3, 3, 3, 3, 4, 0)
        sw, sv = c.summary(red, 4), c.summary(blue, 4)
        self.assertEqual(c.classify(sw[0], sw[1], sv[1], 4), "none")
        self.assertTrue(c.own_history(red, blue, 4, c.savable(red, 4), c.savable(blue, 4)))


if __name__ == "__main__":
    unittest.main()
