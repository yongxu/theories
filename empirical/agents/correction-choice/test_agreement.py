"""Constructed after NOTICE, outside its batches. Only the decision at 7 is at issue."""
import unittest
from unittest.mock import patch

from notice import Reader, remaining, replay
from outward import experiment


def gap(p):
    return p[0] - p[1]


def schedule():
    special = {
        5: ((2, 3), (5, 0), (1, 4)),
        7: ((6, 1), (4, 3), (5, 2)),
        9: ((5, 4), (4, 5), (7, 2)),
    }
    prefix = [5, 7, 8, 10, 12, 14, 16, 9]
    order = prefix + [r for r in range(23) if r not in prefix]
    return [experiment.Request(r, True, True, special.get(r, ((0, r), (1, (r-1) % 23), (2, (r-2) % 23))))
            for r in order]


def read(site, p, modulus):
    # O has threshold 0. On the third site a different rule applies only to sum 7.
    cutoff = int(site == 'strict' or (site == 'local' and sum(p) == 7))
    return int(gap(p) > cutoff)


def infer(triple, inbox):
    """Assume equal gaps always give the same binary reading. No threshold supplied."""
    old, a, b = map(gap, triple)
    edges = {(gap(p), gap(q)): bit for _, p, q, bit in inbox}
    if edges.get((a, b)) == 1 and (b, old) in edges:
        return edges[b, old]  # b differs from old iff a agrees with old
    return None


class CheckAgreement(Reader):
    def __init__(self):
        super().__init__('ask')
        self.receipts = ()

    def choose(self, t, triple, inbox):
        j, ask = super().choose(t, triple, inbox)
        if t == 1:
            return j, True
        if t == 7:
            self.receipts = inbox  # for inspection only
            choice = infer(triple, inbox)
            if choice is not None:
                return choice, False
        return j, ask


class AgreementTest(unittest.TestCase):
    def test_same_disagreements_can_hide_a_wrong_class(self):
        qs = schedule()
        self.assertEqual(sorted(q.r for q in qs), list(range(23)))
        for q in qs:
            self.assertEqual(len(set(q.triple)), 3)
            self.assertEqual({sum(p) % 23 for p in q.triple}, {q.r})
        with patch.object(experiment, 'read', read):
            for site, reply, old_hit, hit in [('O', 0, 1, 1), ('strict', 1, 0, 1), ('local', 1, 1, 0)]:
                base = replay.play(qs, site, Reader('ask'))
                probe = CheckAgreement()
                extra = replay.play(qs, site, probe)
                self.assertEqual([row.choice for row in base[:8]], [0] * 8)
                self.assertEqual([row.received for row in base[:7]], [1] + [-1] * 6)
                self.assertEqual(probe.receipts, ((0, (2, 3), (5, 0), 1), (1, (6, 1), (4, 3), reply)))
                self.assertEqual(remaining(probe.receipts), '' if reply else 'OL')
                self.assertEqual((base[7].bit, extra[7].bit), (old_hit, hit))
                self.assertEqual(extra[7].choice, reply)
                muted = [qs[0], qs[1]._replace(incoming=False), *qs[2:]]
                lost = replay.play(muted, site, CheckAgreement())
                self.assertEqual(lost[1].status, 'lost_reply')
                self.assertEqual(lost[7].choice, base[7].choice)


if __name__ == '__main__':
    unittest.main()
