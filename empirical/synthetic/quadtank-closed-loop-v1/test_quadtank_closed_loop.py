"""Focused unit tests for the Johansson (2000) Quadruple-Tank closed-loop harness."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import shutil
import sys
import tempfile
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
import runner as rn
import stats as st


class TestQuadTankPhysics(unittest.TestCase):
    def test_steady_state_and_open_loop_bounds(self) -> None:
        info = ph.quadtank_causal_sanity_check()
        self.assertLess(info["steady_state_residual"], 1e-14)
        self.assertTrue(info["hi_overflow"])
        self.assertTrue(info["lo_dryout"])

    def test_disjoint_dev_heldout_seeds(self) -> None:
        dev = ph.generate_episode_specs("dev")
        ho = ph.generate_episode_specs("heldout")
        self.assertEqual(len(dev), 30)
        self.assertEqual(len(ho), 120)
        dev_seeds = {sp.seed for sp in dev}
        ho_seeds = {sp.seed for sp in ho}
        self.assertEqual(len(dev_seeds & ho_seeds), 0)
        self.assertEqual(sum(1 for s in dev if s.stratum == "drift"), 8)
        self.assertEqual(sum(1 for s in dev if s.stratum == "pc1_reversal"), 8)
        self.assertEqual(sum(1 for s in dev if s.stratum == "de19_reencode"), 8)
        self.assertEqual(sum(1 for s in dev if s.stratum == "stationary"), 6)
        for st_name in ph.STRATA:
            self.assertEqual(sum(1 for s in ho if s.stratum == st_name), 30)


class TestReplayAndCausalControls(unittest.TestCase):
    def setUp(self) -> None:
        self.specs = ph.generate_episode_specs("dev")
        self.partner_map = ph.build_partner_map(self.specs)
        self.p = ph.QuadTankParams()

    def test_deterministic_bit_exact_replay(self) -> None:
        sp = self.specs[0]
        for arm_name in ("M_Loop", "R1_SlidingRLS", "R6_VFF_CUSUM_RLS", "R4_PersistenceDiurnal"):
            c1 = ar.make_controller(arm_name)
            c2 = ar.make_controller(arm_name)
            r1 = ph.run_episode(c1, sp, self.p, record_trace=True)
            r2 = ph.run_episode(c2, sp, self.p, record_trace=True)
            self.assertEqual(r1["survived"], r2["survived"])
            self.assertEqual(r1["trip_step"], r2["trip_step"])
            self.assertEqual(r1["m_viab"], r2["m_viab"])
            self.assertEqual(r1["actions"], r2["actions"])

    def test_c1a_meta_yoked_timing_parity_and_disjoint_partner(self) -> None:
        sp = self.specs[0]
        partner = self.partner_map[sp.episode_id]
        self.assertNotEqual(sp.seed, partner.seed)
        self.assertNotEqual(sp.episode_id, partner.episode_id)

        m_partner = ph.run_episode(ar.make_controller("M_Loop"), partner, self.p, record_trace=True)
        c1a = ph.run_episode(
            ar.make_controller("C1a_MetaYoked", yoked_trace=m_partner["trace"]),
            sp,
            self.p,
            record_trace=True,
        )
        # Check exact cadence/trigger parity over shared active prefix
        n = min(len(m_partner["trace"]), len(c1a["trace"]))
        self.assertGreater(n, 5)
        for t in range(1, n):
            self.assertEqual(
                bool(m_partner["trace"][t]["struct_reset"]),
                bool(c1a["trace"][t]["struct_reset"]),
                msg=f"struct_reset mismatch at t={t}",
            )
            self.assertEqual(
                bool(m_partner["trace"][t]["rollback"]),
                bool(c1a["trace"][t]["rollback"]),
                msg=f"rollback mismatch at t={t}",
            )
            # rho matches exactly whenever no local override
            if not c1a["trace"][t]["struct_reset"]:
                self.assertAlmostEqual(
                    float(m_partner["trace"][t]["rho"]),
                    float(c1a["trace"][t]["rho"]),
                    places=12,
                )

    def test_c2a_c2b_identical_pre_tstar_and_post_tstar_divergence(self) -> None:
        # Pick a nonstationary episode with a clear meta activation t*
        found = False
        for sp in self.specs:
            if sp.stratum not in ph.NONSTATIONARY_STRATA:
                continue
            m_rec = ph.run_episode(ar.make_controller("M_Loop"), sp, self.p, record_trace=True)
            t_star = m_rec["first_meta_step"]
            if t_star is None:
                continue
            rec_a = ph.run_episode(
                ar.make_controller("C2a_MetaWriteBlock", write_block_at=t_star),
                sp,
                self.p,
                record_trace=True,
            )
            rec_b = ph.run_episode(
                ar.make_controller("C2b_MetaRestore", write_block_at=t_star),
                sp,
                self.p,
                record_trace=True,
            )
            # Strictly identical actions for all t < t*
            for t in range(t_star):
                self.assertEqual(rec_a["actions"][t], rec_b["actions"][t])
            t_div = rn._first_divergent_step(rec_a["actions"], rec_b["actions"])
            if t_div is not None:
                self.assertGreaterEqual(t_div, t_star)
                found = True
                break
        self.assertTrue(found, "Expected at least one nonstationary episode with C2a/C2b divergence")


class TestStaticZeroLeakage(unittest.TestCase):
    def test_arms_ast_no_oracle_leakage_or_physics_import(self) -> None:
        arms_path = THIS_DIR / "arms.py"
        src = arms_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(arms_path))

        # 1. Must not import physics or runner
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn(alias.name, ("physics", "runner"))
            elif isinstance(node, ast.ImportFrom):
                self.assertNotIn(node.module or "", ("physics", "runner"))

        # 2. Must not reference oracle attributes or forbidden identifiers (DE-37)
        forbidden_tokens = {
            "stratum",
            "t_onset",
            "flip_mode",
            "g1_target",
            "g2_target",
            "leak1",
            "leak2",
            "swap_idx",
            "h_true",
            "true_h",
            "oracle",
            "fault_flag",
            "inflow_dist",
            "sensor_mode",
            "sensor_angle_lo",
            "sensor_angle_hi",
            "coin",
            "token",
            "budget_tokens",
            "price",
            "market",
        }
        names_seen: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Name):
                names_seen.add(node.id.lower())
            elif isinstance(node, ast.Attribute):
                names_seen.add(node.attr.lower())
        hits = sorted(names_seen & forbidden_tokens)
        self.assertEqual(hits, [], msg=f"Forbidden leakage/metaphor tokens in arms.py AST: {hits}")


class TestStatsHelpers(unittest.TestCase):
    def test_exact_wilcoxon_known_values(self) -> None:
        # All 6 positive diffs => W+ = 21, exact p = 1 / 2^6 = 0.015625
        res = st.paired_wilcoxon_greater([1, 2, 3, 4, 5, 6], [0, 0, 0, 0, 0, 0])
        self.assertEqual(res["method"], "exact")
        self.assertAlmostEqual(res["w_plus"], 21.0)
        self.assertAlmostEqual(res["p_value"], 1.0 / 64.0, places=12)

        # Normal approx path (n = 30 all positive) should be very small
        res_big = st.paired_wilcoxon_greater(list(range(1, 31)), [0] * 30)
        self.assertEqual(res_big["method"], "normal_approx_tie_corrected")
        self.assertLess(res_big["p_value"], 1e-5)

    def test_exact_mcnemar_and_de17_2x2(self) -> None:
        a = [True, True, True, True, True, True, False, False, True, True]
        b = [False, False, False, False, False, False, True, False, True, True]
        res = st.mcnemar_exact_greater(a, b)
        self.assertEqual(res["de17_2x2"], {"both_surv": 2, "a_only": 6, "b_only": 1, "both_fail": 1})
        # P(X >= 6 | n=7, p=0.5) = (7 + 1) / 128 = 0.0625
        self.assertAlmostEqual(res["p_value"], 8.0 / 128.0, places=12)

    def test_cluster_bootstrap_and_verdict_grey_zone(self) -> None:
        diffs = [0.2, 0.25, 0.22, 0.19, 0.30, 0.28, 0.15, 0.18, 0.16]
        cids = ["a", "a", "a", "b", "b", "b", "c", "c", "c"]
        cb = st.cluster_block_bootstrap(diffs, cids, n_boot=500, seed=7)
        self.assertEqual(cb["n_clusters"], 3)
        self.assertGreater(cb["n_eff"], 0.0)
        self.assertLessEqual(cb["n_eff"], float(len(diffs)))
        self.assertGreater(cb["ci_low"], 0.0)

        # Grey zone 0.01 <= p < 0.05 must yield INCONCLUSIVE (never PASS)
        pw = {
            "R1_SlidingRLS": {
                "wilcoxon_m_viab": {"p_value": 0.02, "mean_diff": 0.1},
                "mcnemar_v_surv": {"p_value": 0.005, "delta_rate": 0.2},
            }
        }
        v = st.classify_verdict(
            pw,
            stationary_g5_ok=True,
            ood_ok=True,
            freeze_ok=True,
            strong_rivals=("R1_SlidingRLS",),
            causal_controls=(),
        )
        self.assertEqual(v["verdict"], "INCONCLUSIVE")


class TestFreezeSpecVerification(unittest.TestCase):
    def test_freeze_spec_valid_and_no_float_literals(self) -> None:
        spec_path = THIS_DIR / "FREEZE-SPEC.json"
        if not spec_path.is_file():
            self.skipTest("FREEZE-SPEC.json not yet written")
        from mirror.freeze_locks import audit_freeze_specs_no_live_code, verify_freeze_spec

        # Must parse cleanly with parse_float rejecting any float literal
        def _forbid_float(s: str) -> None:
            raise ValueError(f"float JSON literal forbidden: {s}")

        raw = spec_path.read_text(encoding="utf-8")
        json.loads(raw, parse_float=_forbid_float, parse_constant=_forbid_float)

        rep = verify_freeze_spec(spec_path, repo_root=REPO_ROOT)
        self.assertTrue(rep.ok, msg=f"verify_freeze_spec failed: {rep}")
        self.assertGreaterEqual(rep.total_verified, 5)
        violations = audit_freeze_specs_no_live_code(repo_root=REPO_ROOT)
        self.assertEqual(violations, [], msg=f"Live code lock violations: {violations}")

    def test_fail_closed_on_tampered_freeze_spec(self) -> None:
        spec_path = THIS_DIR / "FREEZE-SPEC.json"
        if not spec_path.is_file():
            self.skipTest("FREEZE-SPEC.json not yet written")
        with tempfile.TemporaryDirectory() as td:
            tampered = Path(td) / "FREEZE-SPEC.json"
            data = json.loads(spec_path.read_text(encoding="utf-8"))
            k0 = next(iter(data["locked_sha256"].keys()))
            data["locked_sha256"][k0] = "0" * 64
            tampered.write_text(json.dumps(data, indent=2), encoding="utf-8")
            check = rn.verify_freeze_fail_closed(spec_path=tampered, repo_root=REPO_ROOT)
            self.assertFalse(check["ok"])


if __name__ == "__main__":
    unittest.main()
