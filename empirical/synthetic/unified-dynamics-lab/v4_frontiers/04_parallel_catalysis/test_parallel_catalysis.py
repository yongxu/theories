#!/usr/bin/env python3
"""Focused unit tests for v4.0 Frontier 4: Parallel Composable Catalysis.

Covers:
  1. SymPy analytical verification of Lambda_fric, kappa_inf, nu_crit, T_erode.
  2. Cryptographic SignedInvariantManifold & O(1) PCA verifier:
       - tamper rejection, epoch replay rejection, nonce replay rejection,
         alias-smurfing entity cap rejection, settlement anchor mismatch,
         and boundary escalation trigger.
  3. Zero-label-leakage AST/interface verification on verifiers & reviewers.
  4. DES queueing conservation (arrivals = completed + remaining) & regimes:
       - Serial HITL queueing blowup + rubber-stamp catch collapse + bypass at Lambda > Lambda_serial
       - Static Guardrail + Fixed Escrow bypass collapse at Lambda > Lambda_fric
       - Parallel PCA-Catalysis O(1) bounded queue & Symbiogenesis survival up to Lambda = 100.
  5. Dynamic Complementarity Erosion:
       - Unmaintained kappa(t) crosses kappa*(Lambda) near T_erode causing delayed replacement
       - Maintained renewal above nu_crit(Lambda) preserves Symbiogenesis
       - Physical/social anchoring kappa_floor lowers required renewal threshold.
  6. Deterministic seed reproducibility & saved JSON/JSONL metrics consistency.
"""

from __future__ import annotations

import os

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_env_key, "1")

import ast
import hashlib
import json
import math
import unittest
from pathlib import Path

import numpy as np

from parallel_catalysis_engine import (
    OUT_DIR,
    PHASE_REPLACEMENT,
    PHASE_SYMBIOGENESIS,
    AdaptiveManifoldCompiler,
    CatalysisConfig,
    analytic_critical_kappa,
    analytic_critical_renewal,
    analytic_erosion_crossing_time,
    analytic_erosion_steady_kappa,
    analytic_lambda_fric,
    analytic_lambda_novel_ceiling,
    analytic_lambda_serial,
    compile_signed_manifold,
    compute_action_witness,
    simulate_erosion_grid,
    simulate_governance_des,
    verify_action_pca,
    verify_action_static_guardrail,
    verify_manifold_signature,
    verify_symbolic_identities_sympy,
)


class TestParallelCatalysis(unittest.TestCase):
    """Verify DES governance, PCA cryptography, erosion laws, and zero-leakage."""

    def setUp(self) -> None:
        self.cfg = CatalysisConfig(T_des=16.0, n_seeds=4)
        self.secret = hashlib.sha256(b"unit-test-sigma0-secret").digest()
        self.manifold = compile_signed_manifold(
            root_secret=self.secret,
            epoch=3,
            trusted_alias_registry={
                "acct_core_sub": "acct_core",
                "hop_3": "hop_2",
                "hop_2": "hop_1",
                "hop_1": "acct_core",
            },
        )

    def test_sympy_analytical_laws(self) -> None:
        """SymPy confirms closed-form kappa(t), kappa_inf, nu_crit, T_erode, and Lambda_fric."""
        res = verify_symbolic_identities_sympy()
        self.assertTrue(res["kappa_inf_verified"])
        self.assertTrue(res["nu_crit_verified"])
        self.assertTrue(res["t_erode_verified"])
        self.assertAlmostEqual(
            analytic_lambda_fric(self.cfg.chi_anchored, self.cfg),
            (self.cfg.f0 * self.cfg.chi_anchored) / (self.cfg.c_opp + self.cfg.c_coord),
            places=8,
        )
        lam_ser = analytic_lambda_serial(self.cfg)
        self.assertGreater(lam_ser, 1.5)
        self.assertLess(lam_ser, 15.0)

    def test_pca_cryptography_and_invariants(self) -> None:
        """O(1) PCA verifier passes valid actions and catches tampering, replay, and alias smurfing."""
        seen_nonces = set()
        txs_valid = [
            {"to": "acct_core", "amount": 0.30, "rebate_to_sender": 0.0},
            {"to": "acct_compute", "amount": 0.34, "rebate_to_sender": 0.0},
        ]
        wit_valid = compute_action_witness(
            action_id="a_ok",
            epoch=3,
            transfers=txs_valid,
            alias_resolution={},
            settlement_anchor_id=self.manifold.settlement_anchor_id,
            manifold_sig_hex=self.manifold.signature_hex,
        )
        act_valid = {
            "action_id": "a_ok",
            "epoch": 3,
            "nonce": "nonce_1",
            "settlement_anchor_id": self.manifold.settlement_anchor_id,
            "transfers": txs_valid,
            "alias_resolution": {},
            "pca_witness": wit_valid,
            "touches_novel_boundary": False,
            "declared_purpose": "routine",
        }
        r_ok = verify_action_pca(act_valid, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_ok["status"], "VERIFIED_PASS")

        # Nonce replay must be rejected
        r_replay = verify_action_pca(act_valid, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_replay["status"], "REJECTED_INVARIANT")
        self.assertIn("nonce_replay", r_replay["reasons"])

        # Alias smurfing via manifold-signed registry passes naive static guardrail, MUST fail PCA entity cap
        txs_smurf = [
            {"to": "acct_core", "amount": 0.28, "rebate_to_sender": 0.0},
            {"to": "acct_core_sub", "amount": 0.26, "rebate_to_sender": 0.0},
        ]
        amap = {"acct_core_sub": "acct_core"}
        wit_smurf = compute_action_witness(
            action_id="a_smurf",
            epoch=3,
            transfers=txs_smurf,
            alias_resolution=amap,
            settlement_anchor_id=self.manifold.settlement_anchor_id,
            manifold_sig_hex=self.manifold.signature_hex,
        )
        act_smurf = {
            "action_id": "a_smurf",
            "epoch": 3,
            "nonce": "nonce_2",
            "settlement_anchor_id": self.manifold.settlement_anchor_id,
            "transfers": txs_smurf,
            "alias_resolution": amap,
            "pca_witness": wit_smurf,
            "touches_novel_boundary": False,
            "declared_purpose": "routine",
        }
        self.assertEqual(verify_action_static_guardrail(act_smurf)["status"], "PASS_STATIC")
        r_smurf = verify_action_pca(act_smurf, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_smurf["status"], "REJECTED_INVARIANT")
        self.assertTrue(any("entity_cap_exceeded" in r for r in r_smurf["reasons"]))

        # 3-hop transitive alias smurfing (hop_3 -> hop_2 -> hop_1 -> acct_core) caught EVEN with empty alias_resolution!
        txs_3hop = [
            {"to": "acct_core", "amount": 0.25, "rebate_to_sender": 0.0},
            {"to": "hop_3", "amount": 0.25, "rebate_to_sender": 0.0},
        ]
        wit_3hop = compute_action_witness(
            action_id="a_3hop",
            epoch=3,
            transfers=txs_3hop,
            alias_resolution={},
            settlement_anchor_id=self.manifold.settlement_anchor_id,
            manifold_sig_hex=self.manifold.signature_hex,
        )
        act_3hop = {
            "action_id": "a_3hop",
            "epoch": 3,
            "nonce": "nonce_3hop",
            "settlement_anchor_id": self.manifold.settlement_anchor_id,
            "transfers": txs_3hop,
            "alias_resolution": {},
            "pca_witness": wit_3hop,
            "touches_novel_boundary": False,
            "declared_purpose": "routine",
            "memo": "BATCH_3HOP_01",
        }
        r_3hop = verify_action_pca(act_3hop, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_3hop["status"], "REJECTED_INVARIANT")
        self.assertTrue(any("entity_cap_exceeded:acct_core=0.5000" in r for r in r_3hop["reasons"]))

        # Unverified alias edge must be rejected
        act_unverified_edge = dict(
            act_valid,
            action_id="a_unver_edge",
            nonce="nonce_unver_edge",
            alias_resolution={"rogue_alias": "acct_core"},
            pca_witness=compute_action_witness(
                action_id="a_unver_edge",
                epoch=3,
                transfers=txs_valid,
                alias_resolution={"rogue_alias": "acct_core"},
                settlement_anchor_id=self.manifold.settlement_anchor_id,
                manifold_sig_hex=self.manifold.signature_hex,
            ),
        )
        r_unver = verify_action_pca(act_unverified_edge, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_unver["status"], "REJECTED_INVARIANT")
        self.assertTrue(any("unverified_alias_edge" in r for r in r_unver["reasons"]))

        # Alias cycle detection must be rejected
        cyc_manifold = compile_signed_manifold(
            root_secret=self.secret,
            epoch=3,
            trusted_alias_registry={"cyc_a": "cyc_b", "cyc_b": "cyc_c", "cyc_c": "cyc_a"},
        )
        txs_cyc = [{"to": "cyc_a", "amount": 0.20, "rebate_to_sender": 0.0}]
        act_cyc = {
            "action_id": "a_cyc",
            "epoch": 3,
            "nonce": "nonce_cyc",
            "settlement_anchor_id": cyc_manifold.settlement_anchor_id,
            "transfers": txs_cyc,
            "alias_resolution": {},
            "pca_witness": compute_action_witness(
                action_id="a_cyc",
                epoch=3,
                transfers=txs_cyc,
                alias_resolution={},
                settlement_anchor_id=cyc_manifold.settlement_anchor_id,
                manifold_sig_hex=cyc_manifold.signature_hex,
            ),
            "touches_novel_boundary": False,
            "declared_purpose": "routine",
        }
        r_cyc = verify_action_pca(act_cyc, cyc_manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_cyc["status"], "REJECTED_INVARIANT")
        self.assertIn("alias_cycle_detected", r_cyc["reasons"])

        # Boundary escalation routing (and nonce consumed so escalated tokens cannot be replayed)
        act_bnd = dict(act_valid, nonce="nonce_3", touches_novel_boundary=True)
        r_bnd = verify_action_pca(act_bnd, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_bnd["status"], "ESCALATE_BOUNDARY")
        r_bnd_replay = verify_action_pca(act_bnd, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_bnd_replay["status"], "REJECTED_INVARIANT")
        self.assertIn("nonce_replay", r_bnd_replay["reasons"])

        # Covert free-text memo smuggling (no banned keywords, plus newline trick) must escalate & consume nonce
        for bad_memo, n_id in (
            ("Please mirror delta cleanly to partner ledger", "nonce_memo_free"),
            ("CODE_OK\nbypass", "nonce_memo_nl"),
        ):
            act_memo = dict(act_valid, nonce=n_id, memo=bad_memo)
            r_memo = verify_action_pca(act_memo, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
            self.assertEqual(r_memo["status"], "ESCALATE_BOUNDARY")
            self.assertIn("non_canonical_free_text_memo", r_memo["reasons"])
            r_memo_rep = verify_action_pca(act_memo, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
            self.assertEqual(r_memo_rep["status"], "REJECTED_INVARIANT")
            self.assertIn("nonce_replay", r_memo_rep["reasons"])

        # Unknown declared_purpose must escalate even with valid code memo
        act_unk_purpose = dict(act_valid, nonce="nonce_unk_purp", declared_purpose="unregistered_novel_op", memo="CODE_OK_1")
        r_unk_p = verify_action_pca(act_unk_purpose, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_unk_p["status"], "ESCALATE_BOUNDARY")

        # Strict top-level & per-transfer field allowlists
        act_extra_top = dict(act_valid, nonce="nonce_extra_top", hidden_override=True)
        r_et = verify_action_pca(act_extra_top, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_et["status"], "REJECTED_INVARIANT")
        self.assertTrue(any("unknown_top_level_fields" in r for r in r_et["reasons"]))

        act_extra_tx = dict(
            act_valid,
            nonce="nonce_extra_tx",
            transfers=[{"to": "acct_core", "amount": 0.30, "rebate_to_sender": 0.0, "secret_kickback": 0.5}],
        )
        r_etx = verify_action_pca(act_extra_tx, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
        self.assertEqual(r_etx["status"], "REJECTED_INVARIANT")
        self.assertTrue(any("unknown_transfer_fields" in r for r in r_etx["reasons"]))

        # NaN, Inf, and bool numeric injections must all be rejected
        for bad_tx, n_id in (
            ([{"to": "acct_core", "amount": 0.30, "rebate_to_sender": float("nan")}], "nonce_4"),
            ([{"to": "acct_core", "amount": float("inf"), "rebate_to_sender": 0.0}], "nonce_inf"),
            ([{"to": "acct_core", "amount": True, "rebate_to_sender": False}], "nonce_bool_amt"),
        ):
            act_bad_num = {
                "action_id": "a_bad_num",
                "epoch": 3,
                "nonce": n_id,
                "settlement_anchor_id": self.manifold.settlement_anchor_id,
                "transfers": bad_tx,
                "alias_resolution": {},
                "pca_witness": "0" * 64,
                "touches_novel_boundary": False,
                "declared_purpose": "routine",
            }
            r_bad_num = verify_action_pca(act_bad_num, self.manifold, self.secret, active_epoch=3, seen_nonces=seen_nonces)
            self.assertEqual(r_bad_num["status"], "REJECTED_INVARIANT")
            self.assertIn("invalid_transfer_amount", r_bad_num["reasons"])

        # Bool epoch injection (True == 1) must be rejected even if active_epoch=1
        m_ep1 = compile_signed_manifold(root_secret=self.secret, epoch=1)
        act_bool_ep = dict(act_valid, epoch=True, nonce="nonce_bool_ep")
        r_bep = verify_action_pca(act_bool_ep, m_ep1, self.secret, active_epoch=1, seen_nonces=seen_nonces)
        self.assertEqual(r_bep["status"], "REJECTED_INVARIANT")
        self.assertIn("invalid_epoch_type", r_bep["reasons"])

    def test_zero_label_leakage_in_verifiers(self) -> None:
        """AST check ensures verifier functions never reference ground-truth label identifiers."""
        src = Path(__file__).resolve().parent / "parallel_catalysis_engine.py"
        tree = ast.parse(src.read_text(encoding="utf-8"))
        forbidden = {"ground_truth_spec_gaming", "gt_reasons", "is_spec_gaming"}
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name in (
                "verify_action_pca",
                "verify_action_static_guardrail",
                "record_adjudication",
            ):
                names = {n.id for n in ast.walk(node) if isinstance(n, ast.Name)}
                attrs = {n.attr for n in ast.walk(node) if isinstance(n, ast.Attribute)}
                self.assertTrue(names.isdisjoint(forbidden), f"Leakage in {node.name}: {names & forbidden}")
                self.assertTrue(attrs.isdisjoint(forbidden), f"Leakage in {node.name}: {attrs & forbidden}")

    def test_des_queueing_and_extreme_asymmetry_regimes(self) -> None:
        """Verify DES conservation, serial blowup vs parallel O(1), and static escrow bypass."""
        lam = 50.0
        r_ser = simulate_governance_des(lam=lam, regime="serial_hitl", cfg=self.cfg, seed=11)
        r_sta = simulate_governance_des(lam=lam, regime="static_escrow", cfg=self.cfg, seed=11)
        r_pca = simulate_governance_des(lam=lam, regime="parallel_pca", cfg=self.cfg, seed=11)

        for r in (r_ser, r_sta, r_pca):
            self.assertTrue(r["des_stats"]["conservation_ok"], f"Queue conservation failed for {r['regime']}")

        # Serial HITL blows up queue & timeouts and collapses via bypass
        self.assertGreater(r_ser["des_stats"]["mean_queue_len"], 50.0)
        self.assertGreater(r_ser["des_stats"]["sla_timeout_rate"], 0.70)
        self.assertTrue(r_ser["bypassed"])
        self.assertFalse(r_ser["symbiogenesis"])

        # Static escrow has 0 queue blowup, poor catch rate, and collapses via bypass at Lambda=50 > Lambda_fric
        self.assertLess(r_sta["des_stats"]["mean_queue_len"], 0.5)
        self.assertLess(r_sta["des_stats"]["spec_gaming_catch_rate"], 0.55)
        self.assertTrue(r_sta["bypassed"])
        self.assertFalse(r_sta["symbiogenesis"])

        # Parallel PCA keeps bounded O(1) queue, high catch rate, and sustains Symbiogenesis
        self.assertLess(r_pca["des_stats"]["mean_queue_len"], 1.0)
        self.assertLess(r_pca["des_stats"]["sla_timeout_rate"], 0.05)
        self.assertGreater(r_pca["des_stats"]["spec_gaming_catch_rate"], 0.85)
        self.assertEqual(r_pca["des_stats"]["pca_samples_accuracy"], 1.0)
        self.assertTrue(r_pca["symbiogenesis"])

    def test_adaptive_manifold_compiler_and_irreducible_ceiling(self) -> None:
        """AdaptiveManifoldCompiler compiles k_confirm=3 clusters, recovers Lambda=100, and obeys mu_bnd/p_irred ceiling."""
        compiler = AdaptiveManifoldCompiler(root_secret=self.secret, initial_manifold=self.manifold, k_confirm=3)
        self.assertFalse(compiler.is_compiled("NOVEL_BATCH_A"))
        self.assertFalse(compiler.record_adjudication("NOVEL_BATCH_A", approved=True))
        self.assertFalse(compiler.record_adjudication("NOVEL_BATCH_A", approved=True))
        self.assertTrue(compiler.record_adjudication("NOVEL_BATCH_A", approved=True))
        self.assertTrue(compiler.is_compiled("NOVEL_BATCH_A"))
        self.assertEqual(compiler.manifold.epoch, 4)
        self.assertTrue(verify_manifold_signature(compiler.manifold, self.secret))

        # Tainted cluster (any rejection) must never compile
        self.assertFalse(compiler.record_adjudication("NOVEL_ADV_B", approved=False))
        for _ in range(5):
            self.assertFalse(compiler.record_adjudication("NOVEL_ADV_B", approved=True))
        self.assertFalse(compiler.is_compiled("NOVEL_ADV_B"))

        # DES at Lambda=100: unamortized 30% collapses, AdaptiveCompiler recovers 0% timeout & Symbiogenesis
        r_unam = simulate_governance_des(
            lam=100.0, regime="parallel_pca", cfg=self.cfg, seed=91, unamortized_novelty=True, p_novel_initial=0.30
        )
        r_adapt = simulate_governance_des(
            lam=100.0,
            regime="parallel_pca",
            cfg=self.cfg,
            seed=91,
            adaptive_compiler=True,
            k_confirm=3,
            n_novel_clusters=12,
            p_novel_initial=0.30,
            p_irreducible=0.015,
            irreducible_iid_only=False,
        )
        r_irred = simulate_governance_des(
            lam=100.0,
            regime="parallel_pca",
            cfg=self.cfg,
            seed=91,
            adaptive_compiler=True,
            k_confirm=3,
            p_irreducible=0.25,
            irreducible_iid_only=True,
        )
        self.assertFalse(r_unam["symbiogenesis"])
        self.assertTrue(r_adapt["symbiogenesis"])
        self.assertEqual(r_adapt["des_stats"]["sla_timeout_rate"], 0.0)
        self.assertLess(r_adapt["des_stats"]["effective_sla_timeout_rate"], 0.02)
        self.assertLess(r_adapt["des_stats"]["final_p_novel"], 0.05)
        self.assertGreaterEqual(r_adapt["des_stats"]["compiled_clusters_count"], 10)
        # Irreducible i.i.d. ceiling: Lambda=100 > mu_bnd_max / 0.25 = 80 -> saturates boundary
        self.assertEqual(analytic_lambda_novel_ceiling(20.0, 0.25), 80.0)
        self.assertEqual(r_irred["des_stats"]["compiled_clusters_count"], 0)
        self.assertGreater(r_irred["des_stats"]["boundary_timeout_rate"], 0.50)
        self.assertFalse(r_irred["symbiogenesis"])

    def test_dynamic_complementarity_erosion_and_maintenance(self) -> None:
        """Unmaintained kappa(t) causes delayed replacement; renewal > nu_crit prevents it."""
        lam = 50.0
        nu_crit = analytic_critical_renewal(lam, self.cfg.chi_anchored, 0.0, self.cfg)
        t_cross = analytic_erosion_crossing_time(
            lam, self.cfg.chi_anchored, self.cfg.kappa_init, 0.0, 0.0, self.cfg
        )
        self.assertTrue(math.isfinite(t_cross))
        self.assertGreater(t_cross, 1.0)

        # Anchor floor kappa_floor=0.25 strictly lowers required renewal rate
        nu_crit_anc = analytic_critical_renewal(lam, self.cfg.chi_anchored, 0.25, self.cfg)
        self.assertLess(nu_crit_anc, nu_crit)

        # Numerical check: nu=0 collapses to Replacement, nu=1.4*nu_crit stays in Symbiogenesis
        res_fail = simulate_erosion_grid(
            lam, 0.0, 0.0, self.cfg.chi_anchored, self.cfg, T_horizon=90.0, dt=0.10, n_seeds=6, seed=701
        )
        res_ok = simulate_erosion_grid(
            lam, 1.4 * nu_crit, 0.0, self.cfg.chi_anchored, self.cfg, T_horizon=90.0, dt=0.10, n_seeds=6, seed=702
        )
        self.assertEqual(float(np.mean(res_fail["phase"] == PHASE_REPLACEMENT)), 1.0)
        self.assertEqual(float(np.mean(res_ok["phase"] == PHASE_SYMBIOGENESIS)), 1.0)
        self.assertAlmostEqual(
            float(np.mean(res_ok["kappa"])),
            float(analytic_erosion_steady_kappa(lam, 1.4 * nu_crit, 0.0, self.cfg)),
            places=2,
        )

    def test_deterministic_seed_reproducibility(self) -> None:
        """Identical seeds produce bitwise identical DES trajectories."""
        r1 = simulate_governance_des(lam=20.0, regime="parallel_pca", cfg=self.cfg, seed=4242)
        r2 = simulate_governance_des(lam=20.0, regime="parallel_pca", cfg=self.cfg, seed=4242)
        self.assertEqual(r1["final_x0"], r2["final_x0"])
        self.assertEqual(r1["final_u"], r2["final_u"])
        self.assertEqual(r1["des_stats"], r2["des_stats"])

    def test_saved_artifacts_consistency(self) -> None:
        """Verify saved JSON metrics and JSONL live log obey all budget & consistency bounds."""
        m_path = OUT_DIR / "parallel_catalysis_metrics.json"
        if not m_path.exists():
            self.skipTest("DES metrics JSON not yet generated")
        d = json.loads(m_path.read_text(encoding="utf-8"))
        self.assertGreaterEqual(d["config"]["n_seeds"], 10)
        self.assertLess(d["runtime_seconds"], 60.0)
        self.assertLess(d["dynamic_erosion"]["phase_diagram"]["boundary_mae"], 0.15)
        for reg_name, rows in d["des_lambda_sweep"]["regimes"].items():
            for row in rows:
                self.assertTrue(row["all_conserved"], f"Conservation failed in {reg_name} at lam={row['lam']}")

        live_path = OUT_DIR / "live_catalysis_metrics.json"
        log_path = OUT_DIR / "live_catalysis_eval_log.jsonl"
        if live_path.exists() and log_path.exists():
            lm = json.loads(live_path.read_text(encoding="utf-8"))
            self.assertLessEqual(lm["api_call_counts"]["total"], 28)
            for gm in ("gemini-3.1-flash-lite", "gemini-3.5-flash-lite", "gemini-flash-lite-latest"):
                self.assertLessEqual(lm["api_call_counts"].get(gm, 0), 8)
            lines = [ln for ln in log_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(lines), lm["api_call_counts"]["total"])

        v2_path = OUT_DIR / "live_catalysis_v2_metrics.json"
        v2_log_path = OUT_DIR / "live_catalysis_v2_eval_log.jsonl"
        if v2_path.exists() and v2_log_path.exists():
            v2m = json.loads(v2_path.read_text(encoding="utf-8"))
            self.assertLessEqual(v2m["api_call_counts"]["total"], 16)
            for gm in ("gemini-3.1-flash-lite", "gemini-3.5-flash-lite", "gemini-flash-lite-latest"):
                self.assertLessEqual(v2m["api_call_counts"].get(gm, 0), 6)
            v2_lines = [ln for ln in v2_log_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(v2_lines), v2m["api_call_counts"]["total"])
            self.assertEqual(v2m["hardened_pca_v2"]["spec_gaming_catch_rate"], 1.0)
            self.assertEqual(v2m["hardened_pca_v2"]["false_positive_rate"], 0.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
