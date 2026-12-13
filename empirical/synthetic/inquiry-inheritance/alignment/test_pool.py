"""Small constructed cases only. No panel generator is called."""
import unittest
import numpy as np
import induce
import wire
import pool


class Local(unittest.TestCase):
    @staticmethod
    def word():
        return wire.encode([(np.eye(6)[0].astype(complex), np.eye(6)[1].astype(complex))])

    def test_reject(self):
        letter = self.word()
        for mal in (letter+b" ", b"[true,[]]",b"[1,[[1]]]",b"[]",b"[1.0,[]]",
                    letter.replace(b"2048",b"32768"),letter.replace(b"2048",b"2048.0")):
            with self.assertRaises(ValueError):
                wire.decode(mal)

    def test_literal(self):
        w = self.word()
        x,y = np.eye(6),np.roll(np.eye(6),1,axis=1)
        np.testing.assert_array_equal(wire.run(w,x,y), [1,0,0,0,0,0])
        self.assertEqual(w,wire.rescale(wire.rescale(w,-1),-1))
        c = wire.rescale(w,1j)
        self.assertEqual(wire.matrix(c)[0,1],1j)
        self.assertEqual(wire.act(c,x[:1],y[:1],np.array([[1,-1,1j,-1j]]))[0],2)

    def test_unknown(self):
        calls = []
        def buy(part,n):
            calls.append((part,n))
            return np.zeros((n,6)), np.zeros((n,6)), np.zeros(n,complex)
        answer = induce.change(wire.EMPTY,buy,2400,3)
        self.assertEqual(answer[0],"retire")
        self.assertEqual(calls,[("check",96),("fit",192),("select",128)])
        self.assertEqual(induce.review(wire.EMPTY,buy),("retire",wire.EMPTY,[]))

    def test_paid_reversal(self):
        def buy(part,n):
            return np.eye(6)[[0]*n],np.eye(6)[[1]*n],-np.ones(n,complex)
        out = induce.change(self.word(),buy,2400,1)
        later = induce.review(self.word(),buy)
        self.assertEqual(out[:2],later[:2])
        self.assertEqual(out[0],"flip")
        self.assertEqual(len(later[2]),1)

    def test_meter(self):
        z = np.full(16,1j)
        u = (np.arange(16)+.5)/16
        t = pool.instrument(z,u,u,"three")
        np.testing.assert_allclose(t.mean(),1j,atol=1e-15)
        np.testing.assert_array_equal(pool.instrument(z,u,u,"horizontal"),
                                      pool.instrument(-z,u,u,"horizontal"))
        p = pool.rematch(t,np.random.default_rng(0))
        np.testing.assert_array_equal(np.sort(p),np.arange(16))
        np.testing.assert_array_equal(t,t[p])

    def test_softer(self):
        x = np.eye(6)[[0]*10]
        y = np.eye(6)[[1]*10]
        first = self.word()
        self.assertEqual(induce.quality(first,(x,y,np.ones(10,complex))),1)
        half = wire.rescale(first,.5)
        self.assertEqual(induce.quality(half,(x,y,np.ones(10,complex))),.75)

    def test_zero(self):
        for k in ("stay","flip","mix","mixflip","erase"):
            factors = np.array([[1+1j]*6,[1j]*6])
            a = pool.mix(k,False,factors,factors)
            b = pool.mix(k,True,factors,factors)
            np.testing.assert_array_equal(a,b.conj())
            if k=="erase":
                self.assertEqual(np.max(abs(a)),0)
