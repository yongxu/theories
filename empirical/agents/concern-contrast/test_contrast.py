import unittest

from contrast import O, P, experience, learn, trials


class ContrastTest(unittest.TestCase):
    def test_private_experience(self):
        history = list(experience())
        self.assertEqual([(f, r, v[:2]) for f, r, v in history], [
            (P, None, (0, 1)), (P, 0, (1, 1)), (P, 1, (0, 0)),
            (O, None, (1, 0)), (O, 0, (0, 0)), (O, 1, (1, 1)),
        ])
        self.assertTrue(all(v[2:] == (1,) * 18 for _, _, v in history))

    def test_same_menu_before_and_after(self):
        empty = list(trials(learn([])))
        rows = list(trials(learn(experience())))
        self.assertEqual(len(rows), 2 * 2 * 20 * 2)
        for before, row in zip(empty, rows, strict=True):
            self.assertFalse(before["whole"] or before["remaining"])
            for key in ("letter", "final", "lost", "cost", "delta", "keep", "post"):
                self.assertEqual(before[key], row[key])
            self.assertEqual((row["keep"], row["post"]), (21, 20))
            self.assertFalse(row["self_only"])
            key_slot = 39 if row["letter"] == 0 else 40
            sign = 1 if row["letter"] == row["final"] else -1
            self.assertEqual(row["delta"], 0 if row["lost"] == key_slot else sign)
            self.assertEqual(row["remaining"], row["benchmark"], row)
            self.assertEqual(row["whole"], sign == 1 and row["cost"] == 1)
        self.assertEqual(sum(r["remaining"] for r in rows), 38)
        self.assertEqual(sum(r["whole"] and not r["remaining"] for r in rows), 2)
