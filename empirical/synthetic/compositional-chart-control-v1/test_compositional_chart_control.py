"""Focused unit tests for compositional-chart-control-v1."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent.parent.parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import arms as ar
import physics as ph
import stats as st


class TestCSTRPhysicsAndSeeds(unittest.TestCase):
    def test_cstr_p0_metrics(self) -> None:
        info = ph.cstr_causal_sanity_check()
        self.assertGreaterEqual(info["sylv_smin_alpha_1"], 0.15)
        self.assertGreaterEqual(info["sylv_smin_alpha_5"], 0.30)
        self.assertLess(info["cond_B"], 5.0)
        self.assertGreater(info["eig_abs_Ad"][-1], 1.2)
        self.assertLess(info["rho_cl_nom"], 0.7)

    def test_disjoint_dev_heldout_seeds_and_counts(self) -> None:
        dev = ph.generate_episode_specs("dev")
        ho = ph.generate_episode_specs("heldout")
        self.assertEqual(len(dev), 36)
        self.assertEqual(len(ho), 135)
        self.assertEqual(len({s.seed for s in dev} & {s.seed for s in ho}), 0)
        for st_name, cnt in ph.DEV_COUNTS.items():
            self.assertEqual(sum(1 for s in dev if s.stratum == st_name), cnt)
        for st_name, cnt in ph.HELDOUT_COUNTS.items():
            self.assertEqual(sum(1 for s in ho if s.stratum == st_name), cnt)

    def test_continuous_gl2_charts_far_from_identity(self) -> None:
        dev = ph.generate_episode_specs("dev")
        seen_angles = set()
        for sp in dev:
            phi = np.array(sp.phi1, dtype=np.float64)
            psi = np.array(sp.psi1, dtype=np.float64)
            self.assertGreater(abs(float(np.linalg.det(phi))), 0.3)
            self.assertGreater(abs(float(np.linalg.det(psi))), 0.3)
            self.assertGreater(float(np.linalg.norm(phi - np.eye(2))), 0.9)
            self.assertGreater(float(np.linalg.norm(psi - np.eye(2))), 0.9)
            seen_angles.add(round(float(phi[0, 0]), 4))
        self.assertGreater(len(seen_angles), 25)


class TestLeakageAndControls(unittest.TestCase):
    def setUp(self) -> None:
        self.specs = ph.generate_episode_specs("dev")
        self.partner_map = ph.build_partner_map(self.specs)
        self.p = ph.CSTRParams()

    def test_ast_zero_leakage_and_no_market_metaphor(self) -> None:
        forbidden_tokens = {
            "sigma_meas",
            "sigma_dist",
            "sigma_dist_stationary",
            "sigma_dist_learn",
            "sigma_dist_tight",
            "stratum",
            "phase_id",
            "phase3_step",
            "onset_step",
            "k0_mult",
            "ua_mult",
            "phi1",
            "psi1",
            "coin",
            "market",
            "price",
            "profit",
        }
        src = (THIS_DIR / "arms.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        found: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Name) and node.id in forbidden_tokens:
                found.add(node.id)
            elif isinstance(node, ast.Attribute) and node.attr in forbidden_tokens:
                found.add(node.attr)
            elif isinstance(node, ast.Constant) and isinstance(node.value, str):
                for tok in forbidden_tokens:
                    if tok == node.value:
                        found.add(tok)
        self.assertEqual(found, set(), msg=f"Forbidden leakage/metaphor tokens in arms.py: {found}")

    def test_bit_exact_replay(self) -> None:
        sp = [s for s in self.specs if s.stratum == "zero_shot_composition"][0]
        for arm_name in ("M_CompLoop", "R7_EquivariantR6+", "R8_FlatMultiModel_IMM", "R4_NominalPI"):
            r1 = ph.run_episode(ar.make_controller(arm_name), sp, self.p, record_trace=True)
            r2 = ph.run_episode(ar.make_controller(arm_name), sp, self.p, record_trace=True)
            self.assertEqual(r1["survived"], r2["survived"])
            self.assertEqual(r1["trip_step"], r2["trip_step"])
            self.assertAlmostEqual(r1["m_viab"], r2["m_viab"], places=15)
            self.assertEqual(r1["actions"], r2["actions"])

    def test_yoked_controls_zero_truncation_and_isolation(self) -> None:
        zsc_specs = [s for s in self.specs if s.stratum == "zero_shot_composition"]
        for sp in zsc_specs:
            partner = self.partner_map[sp.episode_id]
            self.assertNotEqual(sp.seed, partner.seed)
            self.assertNotEqual(sp.episode_id, partner.episode_id)
            p_rec = ph.run_episode(ar.make_controller("M_CompLoop"), partner, self.p, record_trace=True)
            p_trace = p_rec["trace"]

            c1a = ph.run_episode(
                ar.make_controller("C1a_MetaYoked", yoked_trace=p_trace),
                sp,
                self.p,
                record_trace=True,
            )
            c1b = ph.run_episode(
                ar.make_controller("C1b_StructYoked", yoked_trace=p_trace),
                sp,
                self.p,
                record_trace=True,
            )
            self.assertEqual(c1a["truncation_count"], 0)
            self.assertEqual(c1b["truncation_count"], 0)

            # Verify C1a uses cyclic-wrapped partner alarm timing exactly
            for step in c1a["trace"]:
                t = step["t"]
                if t >= 1:
                    expected_alarm = bool(p_trace[t % len(p_trace)]["alarm"])
                    self.assertEqual(bool(step["alarm"]), expected_alarm)

    def test_c2b_non_vacuous_divergence(self) -> None:
        zsc_specs = [s for s in self.specs if s.stratum == "zero_shot_composition"]
        diverged = False
        for sp in zsc_specs:
            m_rec = ph.run_episode(ar.make_controller("M_CompLoop"), sp, self.p, record_trace=True)
            b_rec = ph.run_episode(ar.make_controller("C2b_DelayedRestore"), sp, self.p, record_trace=True)
            if m_rec["actions"] != b_rec["actions"] or m_rec["m_viab"] != b_rec["m_viab"]:
                diverged = True
                break
        self.assertTrue(diverged, msg="C2b_DelayedRestore was vacuous (identical to M_CompLoop on all dev ZSC runs)")

    def test_zero_shot_atlas_hit_without_oracle(self) -> None:
        zsc_specs = [s for s in self.specs if s.stratum == "zero_shot_composition"]
        total_zs = 0
        for sp in zsc_specs:
            rec = ph.run_episode(ar.make_controller("M_CompLoop"), sp, self.p, record_trace=False)
            total_zs += rec["atlas_zero_shot_hits"]
        self.assertGreater(total_zs, 0, msg="Expected at least one zero-shot atlas hit on dev zero_shot_composition")


class TestStatsAndFreezeSpec(unittest.TestCase):
    def test_exact_wilcoxon_and_mcnemar(self) -> None:
        # 8 strictly positive pairs -> exact p = 1 / 256
        w = st.paired_wilcoxon_greater([1, 2, 3, 4, 5, 6, 7, 8], [0] * 8)
        self.assertEqual(w["method"], "exact")
        self.assertAlmostEqual(w["p_value"], 1.0 / 256.0, places=12)

        m = st.mcnemar_exact_greater([True] * 8 + [False] * 2, [False] * 8 + [False] * 2)
        self.assertAlmostEqual(m["p_value"], 1.0 / 256.0, places=12)
        self.assertEqual(m["de17_2x2"], {"both_surv": 0, "a_only": 8, "b_only": 0, "both_fail": 2})

    def test_holm_and_exchangeable_bootstrap(self) -> None:
        adj = st.holm_adjust({"a": 0.01, "b": 0.02, "c": 0.04})
        self.assertAlmostEqual(adj["a"], 0.03, places=12)
        self.assertAlmostEqual(adj["b"], 0.04, places=12)
        self.assertAlmostEqual(adj["c"], 0.04, places=12)

        boot = st.exchangeable_block_bootstrap([1.0] * 30, list(range(30)), n_boot=200)
        self.assertTrue(boot["valid_exchangeable_clusters"])
        self.assertEqual(boot["n_clusters"], 30)
        self.assertAlmostEqual(boot["ci95_lo"], 1.0, places=12)

        boot_bad = st.exchangeable_block_bootstrap([1.0, 2.0, 3.0], [0, 1, 2], n_boot=100)
        self.assertFalse(boot_bad["valid_exchangeable_clusters"])

    def test_verdict_four_way(self) -> None:
        rivals = ("R7", "R8")
        mk = lambda pv, pm, dv, dm: {
            "mcnemar_v_surv": {"p_value": pv, "delta_rate": dv},
            "wilcoxon_m_viab": {"p_value": pm, "mean_diff": dm},
        }
        v_pass = st.evaluate_verdict(1.0, 0, {"R7": mk(0.002, 0.005, 0.5, 0.2), "R8": mk(0.001, 0.001, 0.6, 0.25)}, rivals)
        self.assertEqual(v_pass["verdict"], "PASS")
        v_inc = st.evaluate_verdict(1.0, 0, {"R7": mk(0.02, 0.03, 0.3, 0.1), "R8": mk(0.001, 0.001, 0.6, 0.25)}, rivals)
        self.assertEqual(v_inc["verdict"], "INCONCLUSIVE")
        v_kill = st.evaluate_verdict(0.90, 0, {"R7": mk(0.001, 0.001, 0.5, 0.2), "R8": mk(0.001, 0.001, 0.5, 0.2)}, rivals)
        self.assertEqual(v_kill["verdict"], "KILLED")
        v_trunc = st.evaluate_verdict(1.0, 1, {"R7": mk(0.001, 0.001, 0.5, 0.2), "R8": mk(0.001, 0.001, 0.5, 0.2)}, rivals)
        self.assertEqual(v_trunc["verdict"], "KILLED")

    def test_freeze_spec_valid_if_present(self) -> None:
        spec_path = THIS_DIR / "FREEZE-SPEC.json"
        if not spec_path.is_file():
            self.skipTest("FREEZE-SPEC.json not yet written")
        from mirror.freeze_locks import LIVE_CODE_PREFIXES, verify_freeze_spec

        # Ensure ZERO float JSON literals
        def _no_float(raw: str) -> None:
            raise AssertionError(f"Float literal forbidden in FREEZE-SPEC.json: {raw}")

        data = json.loads(spec_path.read_text(encoding="utf-8"), parse_float=_no_float, parse_constant=_no_float)
        for path_key in data.get("file_sha256", {}):
            for prefix in LIVE_CODE_PREFIXES:
                self.assertFalse(path_key.startswith(prefix), msg=f"Live code lock forbidden: {path_key}")
        report = verify_freeze_spec(spec_path, repo_root=REPO_ROOT)
        self.assertTrue(report.ok, msg=f"FREEZE-SPEC failed: {report.counts}")


if __name__ == "__main__":
    unittest.main()
