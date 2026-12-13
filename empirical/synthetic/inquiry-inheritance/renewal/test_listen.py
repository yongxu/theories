"""Arithmetic and protocol checks. Only deterministic hand-written data."""
from fractions import Fraction
from itertools import product
import unittest
import panel
from panel import old, listen
from run import learn, np
import assess

WIRE = learn.pack((4,1024))


class Fixture:
    def __init__(self, cash=200, signal=0):
        self.bank = old.Purse([(304+cash)*512]*2,"D")
        self.funds = old.Allowance(self.bank,1,304)
        self.signal = signal

    def observe(self, part, i, j=None):
        bills = [k for k,_ in self.bank.log["bills"]]
        if part=="study":
            assert bills.count("study")==i//8
            x = np.zeros((i,8,40))
            x[:,:,33] = np.resize([1.,-1.],i)[:,None]
            return x if j is None else (x[np.arange(i),j],x[:,0,33].astype(int))
        assert bills.count(part+".menu")==i//8+1
        if j is not None:
            assert bills.count(part+".read")==i+1
            return self.signal if self.signal else (-1)**i
        x = np.zeros((8,40))
        x[:,33] = (-1)**i
        return x

    def run(self,wire=WIRE):
        return listen.investigate(wire,self.funds,"test",self.observe)


class Protocol(unittest.TestCase):
    def test_prior_determination(self):
        for k in (-1024,-275,0,99,1024):
            a = [Fraction(1,4),Fraction(1,4),Fraction(1,2)]
            b = a.copy()
            listen.update(a,[k,-k,0],1)
            listen.update(b,[k,-k,0],-1)
            self.assertEqual((sum(a)+sum(b))/2,1)
            self.assertEqual(a[-1],Fraction(1,2))

    def test_using_a_label_twice_fails(self):
        for signs in product((-1,1),repeat=6):
            cap = [Fraction(1,4),Fraction(1,4),Fraction(1,2)]
            for y in signs:
                listen.update(cap,[0,0,y*1024],y)
            self.assertEqual(listen.winner(cap),"new")
            self.assertEqual(cap[2],Fraction(9,5)**6/2)

    def test_evidence_does_not_buy_observations(self):
        for room in (0,1,2):
            source = Fixture(cash=room)
            act,word,h = source.run()
            self.assertEqual((act,word),("retire",learn.pack(learn.ZERO)))
            self.assertFalse(source.bank.log["bills"])
        self.assertEqual(Fixture().run(learn.pack(learn.ZERO))[2],{"empty":True})

    def test_seven_signs_pay_for_live_orientation(self):
        for signal,expected in ((1,"keep"),(-1,"reverse")):
            source = Fixture(signal=signal)
            action,word,h = source.run()
            self.assertEqual(action,expected)
            self.assertEqual(old.heir.compile_word(word)([0]*40),signal)
            self.assertEqual(len(h["diagnose"]["steps"]),7)
            self.assertNotIn("study",h)
            self.assertEqual(sum(delta for _,delta in source.bank.log["bills"]),-8*512)

    def test_proposal_gets_only_independent_signs(self):
        source = Fixture()
        action,word,h = source.run()
        self.assertEqual(action,"new")
        self.assertEqual(h["target"],64)
        self.assertEqual(h["atStudy"]["ratios"][2],[1,2])
        self.assertEqual(len(h["confirm"]["steps"]),6)
        self.assertEqual(sum(delta for _,delta in source.bank.log["bills"]),-(14+72+14+7)*512)
        self.assertEqual(old.heir.compile_word(word)([0]*33+[1]+[0]*6),1)

    def test_two_sided_account_and_one_step_threshold(self):
        c = [dict(start=[(500+x)*512 for x in (0,6)],bills=[["work",-405*512],["income",512]],
                  end=[(96+x)*512 for x in (0,6)])]
        self.assertTrue(assess.balances(c)["narrowly"])
        c[0]["bills"][0][1] += 512
        c[0]["end"] = [q+512 for q in c[0]["end"]]
        self.assertFalse(assess.balances(c)["opened"])


if __name__=="__main__":
    unittest.main()
