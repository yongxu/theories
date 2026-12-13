"""Small algebra checks without sampling any history."""
import unittest
from fractions import Fraction
from itertools import product

import run
from run import choice, learn, np, Purse, Allowance
import grade


class Checks(unittest.TestCase):
    def test_value(self):
        """Enumerate the two possible posterior means separately."""
        p = np.array([[.05,.1,-.8],[-.33,.4,.65],[.6,-.7,0.]])
        w = np.array([.22, .44, .34])
        ref = w @ p
        expected = []
        for column in p.T:
            saving = 0.
            for y in (-1,1):
                posterior = w*(1+y*column)/2
                weight = posterior.sum()
                answer = posterior @ p / weight
                saving += weight*np.mean((answer-ref)**2)
            expected.append(256*saving)
        np.testing.assert_allclose(expected,choice.worth(p,w),rtol=1e-13)

    def test_half_even(self):
        for size in (1,2,8,1024):
            for r in range(12):
                bound = 2*size*r + size - r%2
                for z in range(bound-4,bound+5):
                    self.assertEqual(round(Fraction(-z,2*size)) >= -r,z<=bound)

    def test_largest(self):
        p = np.tile(np.array([0.,-1.,.5,-.8]),64)
        for room in (0,1,15,1000,10240,209717,2000000):
            a,info = run.effective(p,room,"cover")
            worst = -np.where(a>0,1,-1)
            self.assertGreaterEqual(room+run.earnings(a,worst),0)
            c = info["c"]+1
            if c<=1024:
                t = np.rint(1024*p).astype(int)
                above = np.sign(t)*(np.abs(t)*c//1024)/1024
                self.assertLess(room+run.earnings(above,-np.where(above>0,1,-1)),0)

    def test_two_qubits(self):
        for x,y in product((-.25,.25,.75),repeat=2):
            a,b = Fraction(x), Fraction(y)
            hit = ((1+a)*(1+b) + (1-a)*(1-b))/4
            self.assertEqual(2*hit-1,a*b)

    def test_legacy_receipts(self):
        class Fixture:
            seed = 2
            cue = 32
            threshold = 0.
            axes = np.zeros((2,16))
            sign = 1
            def deck(self, name):
                n = {"E.select":64,"F.select":32,"E.act":256,"F.act":256}[name]
                return np.zeros((n,1,40)),np.zeros((n,1,2))

        lab = run.Project.__new__(run.Project)
        lab.field = run.field.Field(Fixture())
        lab.calculated = {}
        lab.words = {}
        for s,n in [("E",64),("F",32)]:
            self.assertEqual(len(lab.field.read(s,"hold")[1]),n)
            root = learn.pack(learn.ZERO)
            entry,_ = lab.advance([300*1024]*2,root,s,"hold",root,"repeat",1,0)
            self.assertTrue(grade.audit_step(entry,entry["start"],0,s,"repeat",1,0,[0]))

    def test_no_value(self):
        def only_menu(part,i,index=None):
            self.assertIsNone(index)
            return np.ones((8,40))
        purse = Purse([400*1024]*2,"D")
        allowance = Allowance(purse,1,304)
        zero = learn.pack(learn.ZERO)
        decision, letter, history = choice.investigate(zero,allowance,"cover",only_menu)
        self.assertEqual((decision,letter,history["diagnose"]["stop"]),("keep",zero,"price"))
        self.assertEqual(purse.log["bills"],[["diagnose.menu",-512]])

    def test_cannot_spend_reserve(self):
        word = learn.pack((4,800))
        allowance = Allowance(Purse([152*1024, 800*1024],"D"),1,304)
        decision, letter, history = choice.investigate(word,allowance,"cover",
            lambda *args: self.fail("no funds to ask"))
        self.assertEqual((decision,letter,history["diagnose"]["stop"]),("keep",word,"budget"))

    def test_graded_sale(self):
        word = learn.pack((4,800))
        b = Purse([200*1024, 400*1024],"D")
        def menu(part,i,index=None):
            if part=="study":
                if index is None:
                    return np.ones((i,8,40))
                return np.ones((i,40)),np.ones(i,dtype=int)
            return np.ones((8,40)) if index is None else 1
        _, _, record = choice.investigate(word,Allowance(b,1,304),"cover",menu)
        b.log.update(inquiry=record,received=0)
        b.charge("work",48)
        a,info = run.effective(np.full(256,.5),min(b.cash)-128*1024,"cover")
        total = float(np.sum(2*a-a*a))
        b.log["use"] = dict(quality=.1,rows=256,replay=0.,total=total,
                            numerator=int(total*1024**2),**info)
        b.change("income",run.earnings(a,np.ones(256,dtype=int)))
        b.charge("transmit",32)
        t = b.close()
        self.assertTrue(grade.audit_step(t,t["start"],0,"D","cover",1,0,[0]))
        t["use"]["r"] += 1
        with self.assertRaises(ValueError):
            grade.audit_step(t,t["start"],0,"D","cover",1,0,[0])


if __name__=="__main__":
    unittest.main()
