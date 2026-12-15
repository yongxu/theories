import unittest
from effect import gain_loss
import numpy as np
from reader import Rule, choose
from run import solve, numbers, CASES
from collections import Counter


class ReopeningTests(unittest.TestCase):
    def test_rotation_and_freeze(self):
        # An unmeasured candidate never competes. Same smoothed rate keeps the first.
        y = np.array([0,1,1,0],dtype=bool)
        result = choose(((2,5),(3,4)),np.zeros(4,dtype=int),~y,y)
        self.assertEqual(result,(Rule((2,5),0),0,4))
        self.assertEqual(choose((),None,None,y)[0], Rule(None,0))
        with self.assertRaises(ValueError):
            result[0].act(None)

    def test_original(self):
        q = np.array([(0,20),(2,12),(18,6),(20,22),(1,22),(16,19),(10,0),(22,4),(0,16)])
        row,tape = solve(615101,217,q,(-4,-128),[0,0,0],[0,1,0])
        self.assertEqual(len(tape),row["trained"]*2)
        self.assertEqual(row["kind"],"cross")
        self.assertEqual([row[k] for k in ("n","U","D","P")],[1475,1248,1400,1323])
        self.assertEqual(row["questions"],[(2,5),(5,6),(5,7)])
        self.assertEqual(row["site"],[1,1,1])
        self.assertEqual(row["outcomes"]["always"]["wasted"],227)
        self.assertEqual(row["outcomes"]["fixed"]["missed"],0)
        self.assertEqual(row["outcomes"]["fixed"]["wasted"],0)

    def test_gain_and_loss_have_opposite_baselines(self):
        # P and D in the four columns are 00, 01, 10, 11.
        self.assertEqual(gain_loss(15,0,0b1100,0b1010),(0b1000,0))
        self.assertEqual(gain_loss(15,1,0b1100,0b1010),(0,0b0100))
        for prior in (0,1):
            for move in (0,1):
                for other in (0,1):
                    future = other if move else prior
                    self.assertEqual(gain_loss(1,prior,move,other),
                                     (int(future>prior),int(future<prior)))
        with self.assertRaises(ValueError):
            gain_loss(1,0,2,1)

    def test_no_credit_for_constants(self):
        self.assertEqual(numbers(Counter(dict(zip(CASES,[100,9,2,0],strict=True)))),11)


if __name__=="__main__":
    unittest.main()
