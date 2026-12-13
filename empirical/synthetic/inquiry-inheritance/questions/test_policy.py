"""Deterministic arithmetic and adversarial fixtures. No generated histories."""
from itertools import product
import unittest

from testbed import old, policy
from run import np, learn

TERM = (4,0,((1,0),1024))
WIRE = learn.pack(TERM)


class Desk:
    def __init__(self, available):
        self.bank = old.Purse([(304+available)*512]*2,"D")
        self.budget = old.Allowance(self.bank,1,304)
        self.access = []

    def see(self, part, i, j=None):
        self.access.append((part,i,j))
        if part=="study":
            x = np.zeros((i,8,40))
            x[:,:,0] = np.tile([1.,-1.]*4,(i,1))
            y = np.resize([1,-1],i)
            return x if j is None else (x[np.arange(i),j],y)
        bills = [row[0] for row in self.bank.log["bills"]]
        if j is not None:
            assert bills.count(part+".read")==i+1
            return 1 if i%2==0 else -1
        assert bills.count(part+".menu")==1+i//8
        x = np.ones((8,40))
        x[:7,0] = 0.5
        return x


class Quotes(unittest.TestCase):
    def test_lean_cases(self):
        w = np.ones(3)/3
        a = np.array([[1.],[-1.],[0.]])
        m = .8*a
        u = policy.value_table(m,a)
        self.assertAlmostEqual(policy.bids(w,u,m,None,1)[0],0.)
        self.assertAlmostEqual(policy.bids(w,u,m,m,1)[0],256*7/50-1)
        self.assertAlmostEqual(policy.bids(w,u,m,m,50)[0],0.)
        richer = policy.value_table(m,np.vstack([a,a[:2]/2]))
        for x in (-1.,-75/128,0,.5,.93,1.):
            self.assertAlmostEqual(policy.bids(w,richer,x*m,None,1)[0],
                                   256*max(0,32*abs(x)/75-.25))

    def test_adaptation_by_exhausting_every_leaf_choice(self):
        w = np.array([.15,.55,.3])
        m = np.array([[.2,-.5],[-.71,.5],[.74,.65]])
        n = np.array([[.7,-.6,.1],[-.52,.27,.4],[.4,.51,.15]])
        u = np.array([[14.,12.,1.],[6.,2.,13.],[17.,15.,2.]])
        def answer(mass):
            return max(sum(t*b for t,b in zip(mass,col,strict=True)) for col in u.T)
        def follow(mass):
            result = answer(mass)
            for r in n.T:
                for a,b in product(u.T, repeat=2):
                    value = sum(mass*(1+r)/2*a)+sum(mass*(1-r)/2*b)-sum(mass)*.25
                    result = max(result,value)
            return result
        expected = [follow(w*(1+t)/2)+follow(w*(1-t)/2)-answer(w) for t in m.T]
        np.testing.assert_allclose(policy.bids(w,u,m,n,.25),expected,atol=1e-12)

    def test_decline_is_paid_and_does_not_reveal(self):
        desk = Desk(150)
        a,b,z = policy.investigate(WIRE,desk.budget,"single",desk.see)
        self.assertEqual((a,b),("retire",learn.pack(learn.ZERO)))
        self.assertEqual(desk.access,[("diagnose",0,None)])
        self.assertEqual(desk.bank.log["bills"],[["diagnose.menu",-512]])
        self.assertEqual(z["diagnose"]["stop"],"price")

    def test_unaffordable_next_label(self):
        desk = Desk(3)
        a,b,z = policy.investigate(WIRE,desk.budget,"pair",desk.see)
        self.assertEqual(desk.access,[("diagnose",0,None)])
        self.assertEqual(z["diagnose"]["stop"],"price")
        self.assertEqual(a,"retire")
        desk = Desk(3)
        a,b,z = policy.investigate(WIRE,desk.budget,"half",desk.see)
        self.assertEqual(a,"half")
        self.assertEqual(z["diagnose"]["stop"],"budget")
        self.assertEqual(desk.access[-1],("diagnose",0,7))

    def test_menu_without_label(self):
        for name in ("single","pair","half"):
            desk = Desk(2)
            a,b,z = policy.investigate(WIRE,desk.budget,name,desk.see)
            self.assertEqual((a,b),("retire",learn.pack(learn.ZERO)))
            self.assertEqual(desk.access,[("diagnose",0,None)])
            self.assertEqual(desk.budget.spare,0)
            self.assertTrue(z["diagnose"]["menu_only"])
            self.assertEqual(z["diagnose"]["steps"],[])

    def test_unopened_and_exhausted(self):
        for name in ("single","pair","half","plain","reuse","blocked","copyE","blind"):
            desk = Desk(0)
            a,b,z = policy.investigate(WIRE,desk.budget,name,desk.see)
            self.assertEqual((a,b,desk.access),("keep",WIRE,[]))
            desk = Desk(300)
            a,b,z = policy.investigate(WIRE,desk.budget,name,desk.see)
            self.assertTrue(desk.budget.spare>=0)
            old.heir.compile_word(b)
            if name=="pair":
                self.assertEqual([t[2] for t in z["diagnose"]["steps"][:2]],[1,-1])

    def test_shorter_terms_and_board_choice(self):
        inner = (4,0,((1,1),1024))
        w = learn.pack((4,0,((2,TERM,inner),1024)))
        parts = policy.shorter(w)
        self.assertEqual(parts,(TERM,inner))
        x = np.zeros((4,8,40))
        x[:,1,:2] = [.9,.9]
        x[:,2,:2] = [1.,0.]
        picks = policy.select(w,x,"reuse",parts)
        self.assertEqual(picks.tolist(),[1,2,1,2])
        q = x[np.arange(4),picks]
        term,stats = policy.part_fit(parts,q,-q[:,0])
        self.assertEqual((stats["index"],stats["coef"]),(0,-1024))
        np.testing.assert_array_equal(learn.reader(q)(term),-q[:,0])


if __name__ == "__main__":
    unittest.main()
