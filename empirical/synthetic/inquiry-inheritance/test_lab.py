"""Deterministic unit fixtures. Never load any preregistered panel."""
import unittest

import lab
from lab import learn, heir, np
import verdict


class Checks(unittest.TestCase):
    def test_residual(self):
        u = np.array([1, 1, -1, -1.])
        v = np.array([1,-1, 1,-1.])
        x = np.zeros((4,40))
        x[:,0] = u
        x[:,1] = v
        left, right = (1,0), (1,1)
        mul = (2, left, right)
        old, proposal, pivot, stats = learn.extend(x, u*v, [left, right, left],
                                                    [left, (2,left,left), mul])
        self.assertEqual(pivot, mul)
        self.assertAlmostEqual(stats["gain"],4.)
        self.assertEqual(learn.best({"old":old, "new":proposal},x,-u*v)[0],"old")
        p = heir.compile_word(learn.pack(proposal))
        self.assertEqual(list(map(p, x.tolist())), (u*v).tolist())
        no_change = learn.extend(x, u, [left], [left, right])
        self.assertIsNone(no_change[2])

    def test_gate_and_limit(self):
        left = (0,0,1024,1024,*([0]*15))
        right = (0,16,1024,1024,*([0]*15))
        old = (4,0, ((2,left,right),1024))
        rule = (4,0, ((3,old,(1,37),0),1024))
        x = np.ones((2,40))
        x[1,32:] *= -1
        s = lab.score(learn.pack(rule), learn.pack(old),x,np.array([-1,1]),np.array([-.4,.4]))
        self.assertEqual((s["oldSplit"],s["newSplit"],s["ceiling"]),(0,1,0))
        self.assertGreater(s["quality"],0)
        with self.assertRaises(ValueError):
            lab.score(learn.pack(rule),learn.pack(old),np.ones((2,40)),np.ones(2),np.ones(2))

    def test_purse(self):
        b = lab.Purse([50*1024,60*1024],"F")
        b.charge("select",32)
        b.charge("work",48)
        b.log.update(letter=0,use=dict(total=-30.0,replay=0.,quality=0.,rows=256))
        with self.assertRaises(lab.End):
            b.change("income",-15*1024)
        data = b.close()
        self.assertFalse(verdict.audit(data,"F",data["start"],[0]))
        data["end"][0] += 1
        with self.assertRaises(ValueError):
            verdict.audit(data,"F",data["start"],[0])

    def test_no_credit_no_observation(self):
        b = lab.Purse([80*1024,800*1024],"D")
        block = lambda *args: self.fail("read without payment")
        self.assertEqual(lab.investigate(b"unused",1,"seek",b,block,block),("pass",b"unused"))
        self.assertEqual(b.log["reads"],0)

    def test_purchases(self):
        word = learn.pack((4,512))
        valid = (np.zeros((48,40)),np.ones(48))
        for policy in lab.NEXT:
            seen = []
            def offer(name,n,picks=None):
                if picks is None:
                    self.assertEqual(b.log["bills"][-1][0],name)
                    seen.append(name)
                    return np.ones((n,8,40))
                return np.ones((n,40)),np.ones(n)
            b = lab.Purse([512*1024,512*1024],"D")
            action, letter = lab.investigate(word,1,policy,b,offer,lambda:valid)
            self.assertIn(action, ("keep","pass","refit","new"))
            if policy == "repeat":
                self.assertFalse(seen)
            elif policy.startswith("long"):
                self.assertEqual(seen,["first","second","find","refine"])
            else:
                self.assertEqual(seen,["first"])
            heir.compile_word(letter)

    def test_gating_not_in_old_features(self):
        x = np.zeros((32,40))
        x[:,36] = np.arange(-16,16)+.5
        y = np.where(x[:,36] <= 0, 1, -1)
        wire = learn.pack((4,512))
        _, proposal, cut, _ = learn.propose(wire,x,y,"seek")
        self.assertEqual(cut[2],(1,36))
        self.assertEqual(cut[3],0)
        self.assertEqual(list(map(heir.compile_word(learn.pack(proposal)), x.tolist())), y.tolist())
        self.assertIsNone(learn.propose(wire,x,y,"old")[2])


if __name__ == "__main__":
    unittest.main()
