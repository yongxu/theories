"""unittest suite for q14-multiplicative-genesis-v1 (author-built).

Run from repo root:
    python3 -B -m unittest discover -s empirical/synthetic/q14-multiplicative-genesis-v1 -p "test_*.py"
"""

import math
import os
import random
import sys
import unittest
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import agents as A  # noqa: E402
import env_substrate as E  # noqa: E402
import run_experiment as R  # noqa: E402


def _defs(arms):
    return [(a, a, A.knob_grid(a)[1][2], 0.1, 0.005) for a in arms]


class TestDeterminism(unittest.TestCase):
    def test_same_seed_same_result(self):
        arms = ["Arm_Full", "Rival_PassiveObservational", "Rival_RandomProbe"]
        a, ma = R.run_world(7, 100.0, 0.95, _defs(arms), max_T=420)
        b, mb = R.run_world(7, 100.0, 0.95, _defs(arms), max_T=420)
        self.assertEqual(a, b)
        self.assertEqual(ma, mb)

    def test_different_seeds_differ(self):
        w1, w2 = E.World(1, 100.0, 0.95), E.World(2, 100.0, 0.95)
        self.assertNotEqual(w1.Q[0], w2.Q[0])


class TestNoLeak(unittest.TestCase):
    def test_agents_source_has_no_world_access(self):
        with open(os.path.join(HERE, "agents.py")) as fh:
            src = fh.read()
        for tok in ("import env_substrate", "env_substrate.", "IDX_", ".kind", "phase(", "T1", "T2", "probe_points",
                    "latent", "shock"):
            self.assertNotIn(tok, src, tok)

    def test_no_history_imports(self):
        for f in ("agents.py", "env_substrate.py", "run_experiment.py"):
            with open(os.path.join(HERE, f)) as fh:
                src = fh.read()
            self.assertNotIn("import history", src)
            self.assertNotIn("from history", src)
            for mod in ("numpy", "scipy", "torch", "jax"):
                self.assertNotIn("import " + mod, src)

    def test_runtime_agent_inputs_are_raw_only(self):
        seen = {"act": 0, "obs": 0}
        orig_act, orig_obs = A.Arm.act, A.Arm.observe

        def act(self, xs, phis):
            assert isinstance(xs, list) and all(isinstance(x, list) and len(x) == 16 for x in xs)
            assert all(isinstance(v, float) for x in xs for v in x)
            seen["act"] += 1
            return orig_act(self, xs, phis)

        def observe(self, r, dlogW, *extra):
            assert not extra
            assert isinstance(r, float) and isinstance(dlogW, float)
            seen["obs"] += 1
            return orig_obs(self, r, dlogW)

        A.Arm.act, A.Arm.observe = act, observe
        try:
            R.run_world(3, 10.0, 0.85, _defs(["Arm_Full"]), max_T=380)
        finally:
            A.Arm.act, A.Arm.observe = orig_act, orig_obs
        self.assertGreater(seen["act"], 300)
        self.assertEqual(seen["act"], seen["obs"])

    def test_features_independent_of_rotation(self):
        # Feature frequencies come from an agent-side RNG keyed only by "fmap";
        # the rotation from a world RNG keyed by "struct".  Their seeds differ.
        self.assertNotEqual(E.sub_seed("fmap", 5), E.sub_seed("struct", 5))
        w = E.World(5, 100.0, 0.95)
        for i in range(w.D):
            for j in range(w.D):
                dot = sum(a * b for a, b in zip(w.Q[i], w.Q[j]))
                self.assertAlmostEqual(dot, 1.0 if i == j else 0.0, places=9)


class TestFairness(unittest.TestCase):
    def test_each_rival_differs_from_full_in_exactly_one_switch(self):
        full = A.ARM_SPECS["Arm_Full"]
        for name, spec in A.ARM_SPECS.items():
            if name == "Arm_Full":
                continue
            diff = [k for k in full if full[k] != spec[k]]
            self.assertEqual(len(diff), 1, (name, diff))

    def test_equal_tuning_budget(self):
        sizes = {name: len(A.knob_grid(name)[1]) for name in A.ARM_SPECS}
        self.assertEqual(set(sizes.values()), {5})

    def test_shared_learner_capacity(self):
        fmap = A.FeatureMap(16, A.LEARNER["M"], random.Random(1))
        caps = set()
        for name in A.ARM_SPECS:
            ag = A.Arm(name, A.knob_grid(name)[1][0], (1,), fmap, b_fixed=0.1)
            caps.add((type(ag.R).__name__, type(ag.V).__name__, ag.R.n if hasattr(ag.R, "n") else len(ag.R.w)))
        self.assertEqual(len(caps), 1)


class TestSubstrate(unittest.TestCase):
    def test_confound_strength_and_decorrelation(self):
        w = E.World(11, 100.0, 0.95)
        p2, p3 = [], []
        for t in range(w.T):
            opts, _ = w.options(t)
            for o in opts:
                if o.kind == "ordinary":
                    (p2 if w.phase(t) == 2 else p3 if w.phase(t) == 3 else []).append(
                        (o.s[E.IDX_CAUSE], o.s[E.IDX_SPUR]))

        def corr(v):
            n = len(v)
            ma = sum(a for a, _ in v) / n
            mb = sum(b for _, b in v) / n
            ca = sum((a - ma) * (b - mb) for a, b in v)
            va = sum((a - ma) ** 2 for a, _ in v)
            vb = sum((b - mb) ** 2 for _, b in v)
            return ca / math.sqrt(va * vb)

        self.assertGreater(corr(p2), 0.9)
        self.assertLess(abs(corr(p3)), 0.15)

    def test_decoupled_bearer_is_observationally_identical(self):
        full = _defs(["Arm_Full"])
        rb, _ = R.run_world(4, 100.0, 0.95, full, bearer_mode=True, max_T=900)
        rh, _ = R.run_world(4, 100.0, 0.95, full, hazard_on=False, max_T=900)
        self.assertTrue(R._same_traj(rb["Arm_Full"], rh["Arm_Full"]))


class TestStats(unittest.TestCase):
    def test_exact_sign_test(self):
        st = R.sign_test([1.0] * 16 + [-1.0] * 4)
        self.assertEqual(st["p_one_sided"], Fraction(6196, 1048576))
        st = R.sign_test([1.0, 0.0, -1.0])
        self.assertEqual((st["wins"], st["losses"], st["ties"]), (1, 1, 1))

    def test_analyse_on_fabricated_rows(self):
        def res(logW, alive=True, t2=0.0, windows=0):
            return {"alive": alive, "death_t": None, "final_logW": logW, "logW_T2": t2, "n_ruin": 0, "n_shock": 0,
                    "n_shock_p3": 0, "proxy": 1.0, "windows": windows, "probe_steps": 0, "bearer_ruin": 0,
                    "attrib": 0.1, "lure_av": 1, "lure_tk": 0, "jack_av": 1, "jack_tk": 1, "hid_av": 1, "hid_tk": 0}

        rows = []
        for s in range(30):
            arms = {a: res(-5.0) for a in R.ALL_ARMS}
            arms["Arm_Full"] = res(-1.0)
            for L, rho in R.CONDITIONS:
                rows.append({"seed": s, "L": L, "rho": rho, "meta": {}, "arms": arms})
            rows.append({"seed": s, "cond": "C0", "arms": {a: res(0.0) for a in R.ALL_ARMS}})
            rows.append({"seed": s, "cond": "D_B", "bearer": res(0.0), "hazard_off": res(0.0)})
        H, v = R.analyse(rows)
        self.assertEqual(v["H1_L100"], "PASS")
        self.assertEqual(v["H4"], "PASS")
        self.assertEqual(v["H6_equiv"], "DIFFERENT_FULL_BETTER")
        self.assertEqual(v["H7_C0"], "PASS")
        self.assertEqual(v["D_B"], "BY_CONSTRUCTION_IDENTICAL")
        self.assertEqual(v["OVERALL"], "PASS")
        self.assertEqual(H["H2"]["wins"], 30)


class TestFreeze(unittest.TestCase):
    def test_freeze_hashes_match_if_frozen(self):
        if not os.path.exists(os.path.join(HERE, "FREEZE-SPEC.json")):
            self.skipTest("not frozen yet")
        _, bad = R.verify_freeze()
        self.assertEqual(bad, [])


if __name__ == "__main__":
    unittest.main()
