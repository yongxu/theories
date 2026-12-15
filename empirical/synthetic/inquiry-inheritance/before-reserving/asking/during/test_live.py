"""Hand examples only. No project, hidden intervention, or held-out data."""
import unittest
from listener import Listener, Gate, S, heard, np, perform, propose, learn, select
from workday import job, successor, post


W = learn.pack((4, S//2))


def xi(i):
    row = np.zeros(40)
    row[11] = -1 if i%2 else 1
    return row


def sample(i):
    return xi(i), .5, 1 if i%2 else -1


def income(a, y):
    return 2*S*a*y-a*a


class Hand(unittest.TestCase):
    def test_nothing_for_zero(self):
        self.assertIsNone(heard(0, 0))
        for a in (-1024, -1, 1, 23, 1024):
            for y in (1, -1):
                self.assertEqual(heard(a, income(a, y)), y)
        with self.assertRaises(ValueError):
            heard(0, 1)
        with self.assertRaises(ValueError):
            heard(1, 0)

    def test_proposal(self):
        rows = [sample(i) for i in range(48)]
        g = propose(rows)
        self.assertEqual(g, Gate(11, 0, 1))
        self.assertEqual(select(rows, g), "gate")
        self.assertEqual(select(rows), "zero")
        self.assertEqual(propose(rows, True), Gate(11, 0, -1))
        word = learn.unpack(g.wire(W))[-1]
        self.assertEqual(list(learn.reader(np.array([xi(0), xi(1)]))(word)), [-.5, .5])

    def test_one_pass(self):
        for rule, expected in (("try", "gate"), ("normal", "gate"), ("keep", "keep"),
                               ("global", "zero"), ("past", "gate"), ("quiet", "zero"),
                               ("masked", "keep"), ("shuffled", "zero"), ("clock", "gate")):
            seen, posted = [], []
            def take(i):
                self.assertEqual(len(seen), len(posted))
                self.assertEqual(len(posted), i)
                seen.append(i)
                return sample(i)[:2]
            def book(i, a):
                self.assertEqual(len(seen), i+1)
                self.assertEqual(len(posted), i)
                posted.append(a)
                return income(a, sample(i)[2])
            h, earned = perform(W, rule, 100*S, take, book)
            self.assertEqual(h.action, expected)
            self.assertEqual(earned, sum(income(a, sample(i)[2]) for i, a in enumerate(posted)))
            self.assertEqual(len(posted), 256)
            if rule == "try":
                self.assertEqual([h.trigger, h.paid, h.accept], [32, 80, 96])
                self.assertEqual([posted[k] for k in (31, 32, 95, 96)], [512, 32, 32, -512])
            if rule == "normal":
                self.assertEqual(posted[32], 512)
            if rule == "clock":
                self.assertEqual(h.trigger, 64)

    def test_no_funds(self):
        def cost(_, amount):
            self.assertEqual(amount, 0)
            return 0
        h, earned = perform(W, "try", 7*S, lambda i: sample(i)[:2], cost)
        self.assertIsNone(h.trigger)
        self.assertEqual(earned, 0)
        z = Listener(W, "try", False)
        z.enter(32)
        self.assertEqual(z.action, "zero")
        self.assertFalse(z.probing)

    def test_accounts(self):
        x, f, y = map(np.asarray, zip(*(sample(i) for i in range(256))))
        rec, word = job(W, [300*S, 301*S], (x, y, y), f, "try")
        self.assertEqual(rec["last"], .75)
        self.assertEqual(rec["end"][0], 300*S-95*S//2+round(rec["num"]/(2*S)))
        cash, letter = post(rec["end"], -12)
        self.assertEqual(letter, -12)
        i = successor(cash, word, (x[:16], y[:16], y[:16]), (x, y, y), learn.reader(x))
        self.assertEqual(i["action"], "keep")
        self.assertEqual(i["split"], 128)
        self.assertEqual(i["end"][0], cash[0]-48*S+i["earned"])
        self.assertIsNone(successor([48*S-1, 100*S], word, (), (), None))

    def test_masking(self):
        z = Listener(W, "masked", True)
        z.enter(32)
        for j in range(64):
            z.observe(j+33, xi(j), .5, 32, object())
        self.assertFalse(z.probing)
        self.assertFalse(z.bought)
        self.assertIsNone(z.gate)
        self.assertIsNone(z.paid)
        self.assertEqual(z.action, "keep")


if __name__ == "__main__":
    unittest.main()
