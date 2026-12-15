"""Focused controls and counterexamples independent of the six scored seeds."""
import copy
import unittest

import numpy as np
import torch

import bridge
import experiment
from network import Model, optimizer, setup, step
from score import ridge, verdict


class ProtocolTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        setup()

    def test_retraining_reader_is_blind_to_other_labels(self):
        x = np.array([[1., 0.], [2., 1.], [3., 1.], [100., 0.]])
        y = np.array([0, 1])
        a = ridge(x, [0, 1], y)
        np.testing.assert_allclose(a, ridge(x + 18., [0, 1], y))
        x[3] *= -1200.
        np.testing.assert_allclose(a[:3], ridge(x, [0, 1], y)[:3])
        # A constant feature with equal counts ties, so "strictly positive" matters.
        self.assertTrue(np.all(ridge(np.zeros((4, 3)), [0, 1], y) == 0.))

    def test_different_heads_same_backbone(self):
        torch.manual_seed(19)
        model = Model(p=7, width=12)
        opt = optimizer(model)
        bat = (torch.randint(0, 7, (14, 3)), torch.randint(0, 7, (14,)), torch.randint(0, 2, (14,)))
        step(model, opt, bat, "teach")
        at_split = model.aux_head.weight.detach().clone()
        arms = ["stop", "stop_penalty", "never", "teach", "teach_penalty"]
        states = {k: copy.deepcopy((model, opt)) for k in arms}
        for _ in range(6):
            for arm, (m, o) in states.items():
                step(m, o, bat, arm)
            for name, t in states["stop"][0].state_dict().items():
                if name != "aux_head.weight":
                    for arm in ["stop_penalty", "never"]:
                        self.assertTrue(torch.equal(t, states[arm][0].state_dict()[name]))
        w = {arm: m.aux_head.weight for arm, (m, _) in states.items()}
        self.assertTrue(torch.equal(w["never"], at_split))
        self.assertFalse(torch.equal(w["stop"], at_split))
        self.assertFalse(torch.equal(w["stop_penalty"], w["stop"]))
        self.assertFalse(torch.equal(states["teach"][0].tok_emb.weight,
                                     states["teach_penalty"][0].tok_emb.weight))

    def test_intervention_does_not_leak_main_signal(self):
        r = np.random.default_rng(233)
        h = r.normal(size=(36, 9))
        M = np.r_[np.eye(2, 9), np.eye(2, 9)]
        W = r.normal(size=(2, 9))
        alt, report = bridge.intervene(dict(h=h, M=M, W=W))
        self.assertTrue(report["valid"])
        for k in ("erase", "sham"):
            np.testing.assert_allclose(alt[k] @ M.T, h @ M.T, atol=1e-12)
        w = W[1] - W[0]
        np.testing.assert_allclose(alt["erase"] @ w, 0., atol=1e-12)
        np.testing.assert_allclose(alt["sham"] @ w, h @ w, atol=1e-12)
        np.testing.assert_allclose(np.linalg.norm(alt["erase"]-h, axis=1),
                                   np.linalg.norm(alt["sham"]-h, axis=1), atol=1e-12)
        self.assertFalse(bridge.intervene(dict(h=h, M=M, W=M[:2]))[1]["available"])

    def test_spec_thresholds_and_denominators(self):
        rows = {k: {"main": 117, "aux": 117, "ridge": {"128": {"h": 90}}}
                for k in ("fork", "teach", "teach_penalty", "stop", "stop_penalty", "never", "initial")}
        rows["stop"]["ridge"]["128"]["h"] = 97
        rows["stop_penalty"]["aux"] = 77
        rows["stop"]["aux"] = 90
        self.assertTrue(all(verdict(rows)[1].values()))
        rows["stop"]["aux"] = 89
        self.assertFalse(verdict(rows)[1]["I3"])
        rows["fork"]["main"] -= 1
        diagnostic, scores = verdict(rows)
        self.assertTrue(diagnostic["I2"])
        self.assertFalse(any(scores.values()))

    def test_equal_residue_ambiguity_but_not_order(self):
        for p in [13, 23, 59]:
            for r in range(p):
                x = [(a, (r-a) % p) for a in range(p)]
                for a, b in x:
                    self.assertEqual((a+b) % 2, (r % 2) ^ int(a+b >= p))
        for x, signature in [((2, 7), (1, 0)), ((15, 17), (0, 0)), ((6, 3), (1, 1))]:
            self.assertEqual(sum(x) % 23, 9)
            self.assertEqual(tuple(experiment.read(k, x, 23) for k in "PO"), signature)

    def test_missing_and_constant(self):
        p = 13
        table = [[[2.] for _ in range(p)] for _ in range(p)]
        eligible = [[(a+b) % p != 7 for b in range(p)] for a in range(p)]
        result = experiment.evaluate(table, p, eligible)
        for site in "POZ":
            r = result["live"][site]["all"]
            self.assertEqual(r["requests"], p * 128)
            self.assertEqual(r["short"], 128)
            self.assertEqual(result["versus"]["late"][site]["all"]["changed"], 0)
            self.assertEqual(r["found"], result["late"][site]["all"]["found"])
            self.assertLessEqual(r["measured"] + r["postage"], (4*p//3)*128)
        self.assertEqual(result["live"]["Z"]["all"]["found"], 0)


if __name__ == "__main__":
    unittest.main()
