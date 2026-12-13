"""No generated panel. Hand examples for the stopping and audit boundaries."""
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

import preview
import score


class Boundaries(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = TemporaryDirectory()
        cls.addClassCleanup(d.cleanup)
        cls.pc = preview.load(Path(d.name))

    def test_paid_only(self):
        pc = self.pc
        panel = preview.variant(pc)
        # No observation can be accessed if even channel admission fails.
        obj = panel.__new__(panel)
        obj.lib, obj.cap, obj.blocks = None, None, {(0,2,0): object()}
        obj.record = {"legs": []}
        end = obj.execute(0, 2, 0, "choose", 792000-1, (), ())
        row = obj.record["legs"][end.index]
        self.assertEqual((row["stop"], row["fees"]), ("channel", ["build", "check"]))
        self.assertNotIn("observed", row)

    def test_stop_before_suffix(self):
        pc = self.pc
        policy = SimpleNamespace(effect=lambda _lib,q,_x: q)
        noisy = SimpleNamespace(preview=lambda _lib,_block,k: [(None,0)] if k == 1 else
                                self.fail("unpaid suffix"), policy=policy)
        replacement = preview.variant(noisy_pc(pc, noisy))
        take = replacement.execute.__globals__["take_rows"]
        self.assertEqual(take(None, None, 1, 2, None), (1, [[0,1,2]]))

    def test_window(self):
        for card in ([[0,0,1]] * 8, [[1,2,2]] * 8, [[0, None, 1]] * 8,
                     [[0,1,0]] + [[0,0,0]] * 7, [[0,1,2]] * 8):
            k = next(n for n in range(1,9) if preview.stop(card[:n]))
            self.assertEqual(k, score.answers(card)[1][0])
        self.assertEqual(score.answers([[1,2,2]] * 8)[1], [8,0])
        self.assertEqual(score.answers([[0,None,1]] * 8)[1], [8,1])

    def test_cannot_consult_after_erasure(self):
        def end(bit):
            # Two futures need opposite actions at k=1 and fail from k=2.
            books = [[{"steps": 90 if k == 1 and m == bit else 60} for m in (0,1)]
                     for k in range(9)]
            return {"observed": [[0,0,1],[bit,0,1]], "books": books}
        ends = [end(0), end(1)]
        self.assertEqual(score.ceiling(ends), (False, False, False))
        ends[1]["observed"][0][0] = 1
        self.assertEqual(score.ceiling(ends), (True, False, False))
        ends[0]["books"][0][0] = ends[1]["books"][0][1] = {"steps":90}
        ends[1]["observed"][0][0] = 0
        self.assertEqual(score.ceiling(ends), (False, False, True))


def noisy_pc(pc, noisy):
    return SimpleNamespace(**(vars(pc) | vars(noisy)))


if __name__ == "__main__":
    unittest.main()
