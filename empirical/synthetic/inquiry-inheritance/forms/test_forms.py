"""Deterministic, constructed records. No trial seeds or private laws."""
import itertools
import unittest
import numpy as np
import structure
from noisy import projector, wire
import reopen


def example():
    angles = np.asarray(list(itertools.product(range(5),repeat=3)))*(2*np.pi/5)
    return np.stack([np.cos(angles),np.sin(angles)],axis=-1).reshape(-1,6)


class Boundaries(unittest.TestCase):
    def test_three(self):
        o = np.eye(6)-np.ones((6,6))/3
        data = example()@o
        for strict in (False,True):
            frame=structure.find(data,strict)
            self.assertEqual(frame.count,3)
            for z in frame.modes.T:
                p = o@projector(z)@o.T
                self.assertLess(min(np.linalg.norm(p-np.diag(np.roll([1,1,0,0,0,0],k)))
                                    for k in (0,2,4)),1e-9)

    def test_two(self):
        x=example()
        x[:,4:]*=(1+np.arange(len(x))[:,None]/len(x))
        self.assertEqual(structure.find(x,True).count,2)

    def test_no_rank(self):
        for data in [np.zeros((32,6)), example()[:9]]:
            self.assertEqual(structure.find(data,False).count,0)
            self.assertEqual(structure.find(data,True).count,0)

    def test_pairing(self):
        x=example()
        y=np.roll(x,7,axis=0)
        a,b=structure.find(x,True),structure.find(y,True)
        t=.5j*(x[:,0]-1j*x[:,1])*(y[:,4]+1j*y[:,5])
        (p,q),info=structure.propose(x,y,t,a,b,"soft")
        np.testing.assert_allclose((x@p)*(y@q),t,atol=1e-9)
        self.assertEqual(info["count"],36)

    def test_strict_fallback(self):
        x,y=example(),np.roll(example(),1,axis=0)
        t=np.full(len(x),1j)
        constant=structure.find(np.zeros_like(x),False)
        fit=x,y,t
        out=[reopen.refresh(wire.EMPTY,m,fit,fit,(constant,constant)) for m in ("free","soft")]
        self.assertEqual(*out)

    def test_ceiling(self):
        self.assertGreater(.405/(1+.08**2)**2,.2525)
        self.assertLess(.405/(1+.65**2)**2,.2025)
