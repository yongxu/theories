"""Small fixtures for the public interface and conditions rare in the two ledgers."""
import unittest

from experiment import Request, Review, choose, evaluate, learn, review


class TestOutward(unittest.TestCase):
    def test_mask_retains_unfilled_requests(self):
        p = 23
        values = [[[(a + b) % p] for b in range(p)] for a in range(p)]
        # Two eligible items in all residues except r=9, which has exactly three.
        mask = [[a < 2 or (a, b) == (6, 3) for b in range(p)] for a in range(p)]
        score = evaluate(values, p, mask)
        for arm in ("live", "shuffle", "late", "rotate", "first"):
            result = score[arm]["Z"]
            self.assertEqual(result["end"]["requests"], 1024)
            self.assertEqual(result["all"]["requests"], 128 * p)
            self.assertEqual(result["all"]["short"], 128 * (p - 1))
            self.assertEqual(result["all"]["dispatch"], 128)
            self.assertEqual(result["all"]["found"], 0)

    def test_charge_and_contact(self):
        # The unused item is deliberately unreadable.
        req = Request(9, True, True, ((2, 7), (15, 17), None))
        self.assertEqual(review("P", req, 23, 0, 0, True), (Review(0, "empty", -1, -1), 0))
        self.assertEqual(review("P", req, 23, 0, 1, True), (Review(0, "broke", 1, -1), 0))
        self.assertEqual(review("O", req, 23, 0, 1, False), (Review(0, "local", 0, -1), 0))
        self.assertEqual(review("O", req._replace(incoming=False), 23, 0, 2, True),
                         (Review(0, "lost_reply", 0, -1), 0))
        self.assertEqual(review("P", req._replace(outgoing=False), 23, 0, 2, True),
                         (Review(0, "lost", -1, -1), 2))

    def test_negative_reply_is_information(self):
        pair = ((1, 0), (0, 1))
        self.assertEqual(choose(0, pair, None), 0)
        self.assertEqual(choose(0, pair, learn("live", None, pair[0], 0)), 1)
        self.assertEqual(choose(0, pair, learn("first", None, pair[0], 0)), 1)
        self.assertEqual(choose(0, pair, learn("first", None, (1, 1), 1)), 0)


if __name__ == "__main__":
    unittest.main()
