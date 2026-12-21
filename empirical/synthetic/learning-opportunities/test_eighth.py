"""Constructed 23-request histories, independent of the six archived samples."""
import unittest

from outward.experiment import (PAID, Request, choose, counts, differences, learn, ranges,
                                review, trajectory)

P = 23
MANUAL = [[(int(a + b >= P), int(a > b)) for b in range(P)] for a in range(P)]


def triple(r):
    if r in (15, 16):  # The two sites need opposite choices.
        return ((0, r), (r, 0), (r + 1, 22))
    if 4 <= r <= 11 or r >= 18:  # Either comparison gives (P=0, O=1).
        return ((0, r), (r, 0), (r - 1, 1))
    return ((0, r), (22, r + 1), (21, r + 2))  # Both give (1, 1).


def cases():
    order = [*range(4, 11), 12, 11, *range(4), 13, 14, 15, 16, 22, 18, 19, 20, 21, 17]
    for name in ("tight", "loose", "loose_lost"):
        yield name, [Request(r, t != 7 or name == "tight", t == 8 and name != "loose_lost",
                             triple(r)) for t, r in enumerate(order)]


def scarce(open_at):
    """Swap slots 7 and 8. All requests arrive, only open_at can return a reply."""
    order = [*range(4, 12), 12, *range(4), 13, 14, 15, 16, 22, 18, 19, 20, 21, 17]
    return [Request(r, True, t == open_at, triple(r)) for t, r in enumerate(order)]


def reserve(t, money, paid):
    # Before this measurement, reserve one for it and one for every remaining slot.
    return money > P - t


def replay(site, requests, authorize):
    """Keep first's choices and phase boundaries. Only the payer sees the balance."""
    money, paid, rule = 30, 0, None
    rows, pairs = [], []
    for stage, times in enumerate(ranges(P)):
        for t in times:
            pair = differences(requests[t].triple, MANUAL)
            pairs.append(pair)
            j = choose(t, pair, rule)
            ask = stage < 2 and rule is None and j >= 0 and pair[j][0] != pair[j][1]
            send = ask and authorize(t, money, paid)
            row, money = review(site, requests[t], P, j, money, send)
            paid += row.status in PAID
            rows.append(row)
        for t in times:
            row = rows[t]
            if row.status == "arrived":
                rows[t] = row._replace(received=row.bit)
                rule = learn("first", rule, pairs[t][row.choice], row.bit)
    return rows, money


class EighthTests(unittest.TestCase):
    def test_menus(self):
        for requests in [*(qs for _, qs in cases()), scarce(None)]:
            self.assertEqual(sorted(q.r for q in requests), list(range(P)))
            for q in requests:
                self.assertEqual(len(set(q.triple)), 3)
                for a, b in q.triple:
                    self.assertTrue(0 <= a < P and 0 <= b < P)
                    self.assertEqual((a + b) % P, q.r)
            for q in requests[15:17]:
                self.assertEqual(differences(q.triple, MANUAL), ((0, 1), (1, 0)))
            self.assertEqual(differences(requests[22].triple, MANUAL), ((1, 1), (1, 1)))

    def test_costs_and_actual_discoveries(self):
        # Measured, postage, balance, P found, O found. Each site pays separately.
        expected = {
            "tight":      [(15, 15, 0, 7, 15), (23, 7, 0, 9, 22), (22, 8, 0, 9, 22), (23, 7, 0, 9, 22)],
            "loose":      [(16, 14, 0, 8, 16), (22, 7, 1, 8, 21), (22, 8, 0, 9, 22), (22, 8, 0, 9, 22)],
            "loose_lost": [(16, 14, 0, 7, 15), (22, 7, 1, 8, 21), (22, 8, 0, 8, 21), (22, 8, 0, 8, 21)],
        }
        for name, requests in cases():
            pairs = [differences(q.triple, MANUAL) for q in requests]
            for i, site in enumerate("PO"):
                first = trajectory("first", site, 0, requests, pairs)
                capped = replay(site, requests, lambda t, money, paid: paid < 7)
                uncapped = replay(site, requests, lambda t, money, paid: True)
                reopened = replay(site, requests, reserve)
                for (rows, money), want in zip([(first, 0), capped, uncapped, reopened], expected[name]):
                    stats = counts(rows)
                    self.assertEqual(money, 30 - stats["measured"] - stats["postage"])
                    self.assertEqual((stats["measured"], stats["postage"], money, stats["found"]),
                                     (*want[:3], want[3 + i]), (name, site))
                rows, _ = reopened
                self.assertEqual(rows[8].status, {"tight": "local", "loose": "arrived",
                                                  "loose_lost": "lost_reply"}[name])
                self.assertEqual(rows[8].received, i if name == "loose" else -1)
                self.assertEqual([r.choice for r in rows[:15]], [t % 2 for t in range(15)])
                self.assertEqual([r.bit for r in rows[15:17]],
                                 [1, 1] if name == "loose" else [1 - i, i])
                self.assertEqual(rows[22].bit, 1)
                if name == "tight":
                    # Equal totals conceal the loss of an actual discovery at the last slot.
                    self.assertEqual([r.bit for r in uncapped[0][15:17]], [1, 1])
                    self.assertEqual(uncapped[0][22].status, "empty")

    def test_saving_an_earlier_stamp_can_miss_the_only_reply(self):
        for q in scarce(None)[:8]:
            self.assertEqual(differences(q.triple, MANUAL), ((0, 1), (0, 1)))
        for skip in range(8):
            def pay(t, money, paid):
                return t != skip and reserve(t, money, paid)

            for site in "PO":
                silent, _ = replay(site, scarce(None), pay)
                for open_at in range(8):
                    rows, _ = replay(site, scarce(open_at), pay)
                    self.assertEqual(counts(rows)["measured"], 23)
                    self.assertEqual([t for t, row in enumerate(rows) if row.received != -1],
                                     [] if open_at == skip else [open_at])
                    if open_at == skip:
                        self.assertEqual(rows, silent)
                    self.assertEqual(sum(r.bit for r in rows[15:17]), 1 if open_at == skip else 2)


if __name__ == "__main__":
    unittest.main()
