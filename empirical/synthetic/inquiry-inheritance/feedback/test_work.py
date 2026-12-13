"""Small constructed cases only. No fresh settings or archived trajectories."""
import itertools
from fractions import Fraction
from unittest import TestCase
import unittest

import work
import judge
import lives
from run import np


class Work(TestCase):
    def test_integer_maximal(self):
        for r,t in itertools.product((0,1,4094,8192,16500,200000,8000000,2**26),
                                     (-1024,-3,0,1,55,1024)):
            a = work.decide(t,r)
            feasible = [b for b in range(abs(t)+1) if 8*b*(2048+b)<=r]
            self.assertEqual(a,(-1 if t<0 else 1)*max(feasible))

    def test_prefix(self):
        rows = []
        def notify(i,a):
            self.assertEqual(len(rows),i)
            rows.append(a)
            return -a*(2048+a)
        r = 1800000
        ticks = [1024]*12
        got = work.actions(ticks,r,notify)
        self.assertEqual(rows,got)
        self.assertEqual(work.actions(ticks,r),got)
        self.assertEqual(got[0],work.actions(ticks,r,lambda i,a:a*(2048-a))[0])
        with self.assertRaises(ValueError):
            work.actions(ticks,r,lambda i,a:2**25)

    def test_settle_once(self):
        for arm in ("close","live","late","shift","older","price"):
            cash = [512*190,512*211]
            cost = 512*work.FEES[arm]
            for y in (-1,1):
                def fake():
                    return np.zeros((256,40)),np.full(256,y),None
                after,t = lives.job(arm,cash,(4,512),fake)
                net = round(Fraction(t["num"],2048))-cost
                self.assertEqual(after,[x+net for x in cash])
                self.assertGreaterEqual(min(after),512*96)
                if arm in ("close","late"):
                    self.assertLess(net,0)
                if y==1 and arm=="live":
                    self.assertGreater(net,0)

    def test_stop(self):
        total = 512*145
        cash = [total,total+1]
        self.assertIsNone(work.stop("live",cash,total+1,False,5,[]))
        self.assertEqual(work.stop("price",cash,total+1,False,5,[]),"cost")
        self.assertEqual(work.stop("live",cash,total,False,5,[]),"target")
        self.assertEqual(work.stop("live",cash,total+1,False,5,
                                   [{"income":x} for x in (4,5,-2,-1,-2)]),"return")

    def test_both_tails(self):
        d = dict(start=[10,12])
        u = dict(oldSplit=0,newSplit=1,quality=.09,ceiling=.03)
        gs = [dict(stop=None,end=[10,12],action=a,use=u) for a in ("keep","reverse")]
        self.assertTrue(judge.has_earned(d,gs))
        gs[1]["end"][0] -= 1
        self.assertFalse(judge.has_earned(d,gs))
        gs[1]["end"][0] += 1
        gs[0]["action"] = "reverse"
        self.assertFalse(judge.has_earned(d,gs))

    def test_repeatable(self):
        stats = dict(table={a:dict(ready=15) for a in judge.ARMS})
        self.assertFalse(judge.repeatable(stats))
        stats["table"]["live"]["ready"] = 16
        self.assertTrue(judge.repeatable(stats))
        stats["table"]["older"]["ready"] = 16
        self.assertFalse(judge.repeatable(stats))


if __name__=="__main__":
    unittest.main()
