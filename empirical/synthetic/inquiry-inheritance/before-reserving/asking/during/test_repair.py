"""A reader may inherit evidence only from work it actually did."""
import unittest
from repair import policy


def run(tag, name, funds=100000, sign=1, mix=False):
    actions = []

    def show(i):
        if i != len(actions):
            raise ValueError("future record")
        return 512, -512 if mix and i % 2 else 512

    def post(i, amount):
        if i != len(actions):
            raise ValueError("not paid")
        actions.append(amount)
        return amount * (2048 * sign - amount)

    first = policy(tag, name, funds, show, post)
    return first, actions


class TestRepair(unittest.TestCase):
    def test_no_transfer_between_groups(self):
        for k in ("reader", "reader1"):
            first, actions = run("blank", k, mix=True)
            self.assertEqual(first, [None, 2])
            self.assertEqual(set(actions[0::2]), {0})
            self.assertEqual(actions[1], 1)
            self.assertGreater(actions[3], 1)

    def test_pay_before_learning(self):
        for k in ("reader", "reader1"):
            for v in (-1, 1):
                first, actions = run("contact", k, sign=v)
                self.assertEqual(first, [1, None])
                self.assertEqual(actions[0], 1)
                self.assertGreater(actions[1]*v, 1)
            first, actions = run("contact", k, funds=0)
            self.assertEqual(first, [None, None])
            self.assertEqual(set(actions), {0})

    def test_which_history(self):
        base = run("resume", "probe", sign=-1)[1]
        for k in ("fit", "fit95", "reader", "reader1", "cheap", "retract"):
            first, actions = run("resume", k, sign=-1)
            self.assertEqual(first, [1, None])
            self.assertEqual(actions[:134], base[:134])
            if k.startswith("reader"):
                self.assertLess(actions[134], 0)
                self.assertGreater(base[134], 0)


if __name__ == "__main__":
    unittest.main()
