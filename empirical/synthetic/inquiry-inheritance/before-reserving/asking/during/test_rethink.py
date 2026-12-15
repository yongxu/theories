"""Small, synthetic signs and review boundaries. Never use a project."""
import unittest
from listening_again import S, Memory, METHODS, ask
from revision import np, run_one


class TestRethink(unittest.TestCase):
    def test_equal(self):
        history = Memory()
        history.add(512,512,-1)
        self.assertEqual(history.c,0)
        self.assertEqual(history.d,0)
        self.assertEqual(history.w,.5)
        self.assertEqual(ask("fit",history,512,512),512)
        self.assertLess(ask("reader",history,512,512),0)

    def test_algebra(self):
        memory = Memory()
        sequence = [(512,-512,1),(700,100,-1),(-800,92,1)]
        for a,b,y in sequence:
            memory.add(a,b,y)
        for t in (-1.,-.3,0.,.25,1.):
            def q(z,y):
                return 2*z*y-z*z
            actual = sum(q(((a+b)+(a-b)*t)/2048,y)-q((a+b)/2048,y)
                         for a,b,y in sequence)
            self.assertAlmostEqual(actual,(2*t*memory.c-t*t*memory.d)/2048**2)

    def test_mixed(self):
        # Confidence can grow while both full commitments lose to the midpoint.
        y = np.asarray(([1]*5+[-1]*3)*32)
        ix = [(S,-S)]*256
        results = {k:run_one(k,300*S,ix,y,y/4) for k in METHODS}
        self.assertEqual(results["cheap"]["seen"],0)
        self.assertEqual(results["clock"]["change"][0],134)
        tag = results["warn"]["change"]
        self.assertIsNotNone(tag)
        self.assertEqual(results["warnHalf"]["change"],tag)
        self.assertLess(2*abs(tag[2]),tag[3])
        self.assertGreater(tag[1],.9)
        self.assertGreaterEqual(tag[0],results["confidence"]["change"][0])
        self.assertGreater(results["fit"]["quality"],results["probe"]["quality"])
        self.assertGreater(results["warn"]["quality"],results["probe"]["quality"])

    def test_negative(self):
        memory = Memory()
        for _ in range(4):
            memory.add(512,-512,-1)
        for k in ("probe","fit","reader","fit95","reader1","retract"):
            self.assertLess(ask(k,memory,512,-512),0)


if __name__=="__main__":
    unittest.main()
