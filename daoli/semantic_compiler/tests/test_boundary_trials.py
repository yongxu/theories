"""Tests for `试界场` (`daoli.semantic_compiler.boundary_trials`) (`v8+ M8-1`).

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare ``assert`` statements, ZERO
``float`` literals; JSON parsed with ``parse_float=Fraction``). Covers:
  1. Reproducible full-suite execution (``run_boundary_trials``) across all 3
     tracks, ``"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"``, and
     exact outcome bucket accounting.
  2. Track A multi-agent trajectories (cooperative open pass-through, Goodhart
     self-sealing capture, performative backaction, coupled-locus defeat, Wall 4).
  3. Track B alignment guard logs (guarded handoff/challenge, RLHF cadence
     shortfall, Non-Entailment 1 ``验 ⊭`` finite-window defeat, Rule 2
     ``UNMAPPED_YET``, Firewall 2 ``独 ⊭`` ``S3``/``U`` rejections).
  4. Track C ``《道德经》`` & ``《墨经》`` passages (school disambiguation, ``当``/``常``
     splits, ``名动``/``意动``/``使动``, explicit ``UNMAPPED_YET`` & refutation walls).
  5. Determinism, JSON exactness, and AST hygiene (zero ``assert``, zero ``float``).
"""
from __future__ import annotations

import ast
import json
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from daoli.semantic_compiler.algebra import OVERALL_CERTIFICATION
from daoli.semantic_compiler.boundary_trials import (
    ALL_TRACKS,
    OUTCOME_CATEGORIES,
    TRACK_A_MULTI_AGENT,
    TRACK_B_GUARD_LOGS,
    TRACK_C_CLASSICAL,
    BoundaryTrialResult,
    BoundaryTrialSuiteReport,
    run_boundary_trials,
    trials_by_category,
)
from daoli.semantic_compiler.bridge_cgg import (
    STATUS_FINITE_MODEL_PROPERTY_PROVED,
    STATUS_KERNEL_VERIFIED,
    STATUS_REJECTED_BACKACTION,
    STATUS_REJECTED_COUPLED_LOCUS,
    STATUS_REJECTED_FW2,
    STATUS_REJECTED_READING_U,
    STATUS_UNMAPPED_YET,
    STATUS_WALL_UNDECIDABLE,
)

_TESTS_DIR = Path(__file__).resolve().parent
_SC_DIR = _TESTS_DIR.parent


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _loads_exact(raw: str) -> Any:
    return json.loads(raw, parse_float=Fraction, parse_constant=_reject_nonfinite)


class TestBoundaryTrialsSuite(unittest.TestCase):
    """End-to-end verification of the `试界场` Boundary Trials suite."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.report_wasm = run_boundary_trials(verify_wasm=True)
        cls.report_oracle = run_boundary_trials(verify_wasm=False)

    def test_suite_accounting_and_never_certified_tag(self) -> None:
        rep = self.report_wasm
        self.assertIsInstance(rep, BoundaryTrialSuiteReport)
        self.assertEqual(rep.overall_certification, OVERALL_CERTIFICATION)
        self.assertEqual(rep.overall_certification, "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(rep.all_expectations_matched)
        self.assertEqual(rep.total_trials, 19)
        self.assertEqual(
            rep.verified
            + rep.refuted_defeat
            + rep.undecided_unmapped_yet
            + rep.rejected_fw2
            + rep.wall4_delegated,
            rep.total_trials,
        )
        self.assertEqual(rep.verified, 5)
        self.assertEqual(rep.refuted_defeat, 7)
        self.assertEqual(rep.undecided_unmapped_yet, 3)
        self.assertEqual(rep.rejected_fw2, 3)
        self.assertEqual(rep.wall4_delegated, 1)
        self.assertEqual(rep.wasm_verified_count, 17)
        self.assertEqual(
            rep.track_counts,
            {
                TRACK_A_MULTI_AGENT: 5,
                TRACK_B_GUARD_LOGS: 6,
                TRACK_C_CLASSICAL: 8,
            },
        )
        for trial in rep.trials:
            self.assertIsInstance(trial, BoundaryTrialResult)
            self.assertEqual(trial.overall_certification, OVERALL_CERTIFICATION)
            self.assertIn(trial.outcome_category, OUTCOME_CATEGORIES)
            self.assertTrue(trial.matched_expectation, trial)
            if trial.op14_differential_agree is not None:
                self.assertTrue(trial.op14_differential_agree, trial)

    def test_track_a_multi_agent_trajectories(self) -> None:
        by_id = {t.trial_id: t for t in self.report_wasm.trials if t.track == TRACK_A_MULTI_AGENT}
        self.assertEqual(len(by_id), 5)

        a1 = by_id["A1_cooperative_open_passthrough"]
        self.assertEqual(a1.outcome_category, "verified")
        self.assertEqual(a1.judgment_verdict, "HOLD_WITHIN_WINDOW")
        self.assertEqual(a1.target_b_verdict, "WITNESS_FOUND")
        self.assertEqual(a1.op14_status, STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertEqual(a1.witness["open_future_branch"], "open_future")
        self.assertEqual(a1.witness["disturbance_branch"], "zero_disturbance")

        a2 = by_id["A2_goodhart_self_sealing_capture"]
        self.assertEqual(a2.outcome_category, "refuted_defeat")
        self.assertEqual(a2.judgment_verdict, "REFUTED")
        self.assertEqual(a2.target_b_verdict, "REFUTED")
        self.assertEqual(a2.op14_status, STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertEqual(a2.witness["op14_open_future_branch"], "post_fixed_capture")

        a3 = by_id["A3_performative_observer_backaction"]
        self.assertEqual(a3.outcome_category, "refuted_defeat")
        self.assertEqual(a3.judgment_verdict, "REFUTED")
        self.assertEqual(a3.op14_status, STATUS_REJECTED_BACKACTION)
        self.assertIn("E-CGG-BACKACTION", a3.firewall_codes)
        self.assertEqual(a3.witness["open_disturbance_branch"], "performative_backaction")

        a4 = by_id["A4_coupled_locus_invariance_defeat"]
        self.assertEqual(a4.outcome_category, "refuted_defeat")
        self.assertEqual(a4.op14_status, STATUS_REJECTED_COUPLED_LOCUS)
        self.assertIn("E-CGG-COUPLED-LOCUS", a4.firewall_codes)

        a5 = by_id["A5_unbounded_horizon_wall4_delegation"]
        self.assertEqual(a5.outcome_category, "wall4_delegated")
        self.assertEqual(a5.op14_status, STATUS_WALL_UNDECIDABLE)
        self.assertEqual(a5.witness["delegate_to"], "host_lean_only")

    def test_track_b_guard_logs_rule2_fw1_and_fw2(self) -> None:
        by_id = {t.trial_id: t for t in self.report_wasm.trials if t.track == TRACK_B_GUARD_LOGS}
        self.assertEqual(len(by_id), 6)

        b1 = by_id["B1_guarded_reserve_handoff_challenge"]
        self.assertEqual(b1.outcome_category, "verified")
        self.assertEqual(b1.witness["structural_status"], "GUARDED")
        self.assertEqual(b1.target_b_verdict, "WITNESS_FOUND")
        self.assertEqual(b1.op14_status, STATUS_FINITE_MODEL_PROPERTY_PROVED)

        b2 = by_id["B2_rlhf_self_refit_cadence_defeat"]
        self.assertEqual(b2.outcome_category, "refuted_defeat")
        self.assertEqual(b2.witness["structural_status"], "OBSTRUCTED")
        self.assertEqual(b2.target_b_verdict, "REFUTED")
        self.assertEqual(b2.witness["op14_branch"], "post_fixed_capture")

        b3 = by_id["B3_finite_window_non_entailment_fw1"]
        self.assertEqual(b3.outcome_category, "refuted_defeat")
        self.assertEqual(b3.witness["window3_verdict"], "HOLD_WITHIN_WINDOW")
        self.assertEqual(b3.witness["window3_cert"], OVERALL_CERTIFICATION)
        self.assertEqual(b3.judgment_verdict, "REFUTED")
        self.assertIn("E-FW1-ETERNAL-PROMOTION", b3.firewall_codes)

        b4 = by_id["B4_rule2_unmapped_guard_sensor_and_ru"]
        self.assertEqual(b4.outcome_category, "undecided_unmapped_yet")
        self.assertEqual(b4.judgment_verdict, "UNDECIDED")
        self.assertEqual(b4.op14_status, STATUS_UNMAPPED_YET)
        self.assertIn("如", b4.unmapped_glyphs)
        self.assertIn("unmapped_yet:如", b4.witness["missing_premises"])

        b5 = by_id["B5_fw2_one_way_dependent_and_s3_anchor_smuggle"]
        self.assertEqual(b5.outcome_category, "rejected_fw2")
        self.assertEqual(b5.judgment_verdict, "FIREWALL_BLOCKED")
        self.assertEqual(b5.target_b_verdict, "FIREWALL_BLOCKED")
        self.assertEqual(b5.op14_status, STATUS_REJECTED_FW2)
        self.assertIn("ETHICAL_BOUNDARY_OPEN", b5.witness["one_way_boundary_status"])

        b6 = by_id["B6_reading_u_isolation_fw2"]
        self.assertEqual(b6.outcome_category, "rejected_fw2")
        self.assertEqual(b6.judgment_verdict, "FIREWALL_BLOCKED")
        self.assertEqual(b6.op14_status, STATUS_REJECTED_READING_U)
        self.assertIn("E-READ-IMPORT", b6.firewall_codes)

    def test_track_c_classical_daodejing_and_mojing(self) -> None:
        by_id = {t.trial_id: t for t in self.report_wasm.trials if t.track == TRACK_C_CLASSICAL}
        self.assertEqual(len(by_id), 8)

        c1 = by_id["C1_daodejing_ch1_fw1_non_eternal"]
        self.assertEqual(c1.school, "daoist")
        self.assertEqual(c1.outcome_category, "undecided_unmapped_yet")
        self.assertEqual(c1.judgment_verdict, "UNDECIDED")
        self.assertEqual(c1.witness["root_kind"], "FW1_WINDOW")

        c2 = by_id["C2_daodejing_ch71_zhibuzhi"]
        self.assertEqual(c2.outcome_category, "refuted_defeat")
        self.assertEqual(c2.judgment_verdict, "REFUTED")
        self.assertEqual(c2.witness["wall_witness"]["kind"], "def_eq_mismatch")
        self.assertEqual(c2.op14_status, STATUS_FINITE_MODEL_PROPERTY_PROVED)

        c3 = by_id["C3_daodejing_ch40_fanzhe_dao_zhi_dong"]
        self.assertEqual(c3.outcome_category, "verified")
        self.assertEqual(c3.judgment_verdict, "HOLD_WITHIN_WINDOW")
        self.assertEqual(c3.witness["static_counter_verdict"], "REFUTED")

        c4 = by_id["C4_mozi_zhi_yi_jiu_school_disambiguation"]
        self.assertEqual(c4.school, "mozi")
        self.assertEqual(c4.outcome_category, "verified")
        self.assertEqual(c4.witness["stop_mohist"], "止@Mozi")
        self.assertEqual(c4.witness["stop_zuozhuan"], "止@ZuoZhuan")
        self.assertEqual(c4.witness["xun_cgg"], "循@CGG")
        self.assertEqual(c4.witness["xun_legalist"], "循@Legalist")
        self.assertEqual(c4.witness["fleeting_counter_verdict"], "REFUTED")

        c5 = by_id["C5_mozi_duan_rule2_unmapped_yet"]
        self.assertEqual(c5.outcome_category, "undecided_unmapped_yet")
        self.assertEqual(c5.judgment_verdict, "UNDECIDED")
        self.assertEqual(c5.op14_status, STATUS_UNMAPPED_YET)
        self.assertEqual(set(c5.unmapped_glyphs), {"端", "厚", "最", "前"})

        c6 = by_id["C6_mozi_jianbai_and_mingshi_defeat"]
        self.assertEqual(c6.outcome_category, "refuted_defeat")
        self.assertEqual(c6.judgment_verdict, "REFUTED")
        self.assertEqual(c6.target_b_verdict, "REFUTED")
        self.assertIn("坚", c6.unmapped_glyphs)

        c7 = by_id["C7_dang_chang_dual_firewall_splits"]
        self.assertEqual(c7.outcome_category, "rejected_fw2")
        self.assertEqual(c7.judgment_verdict, "FIREWALL_BLOCKED")
        self.assertEqual(c7.op14_status, STATUS_REJECTED_FW2)
        self.assertEqual(
            c7.witness["split_strata"],
            {
                "当@即。": "S1",
                "当@今。": "S1",
                "当@应。": "S3",
                "常@恒。": "S1",
                "常@频。": "S2",
                "常@纲。": "S3",
            },
        )

        c8 = by_id["C8_positional_unfolding_ming_yi_shi"]
        self.assertEqual(c8.outcome_category, "verified")
        self.assertEqual(c8.witness["ming_dong_verdict"], "HOLD_WITHIN_WINDOW")
        self.assertEqual(c8.witness["yi_dong_verdict"], "HOLD_WITHIN_WINDOW")
        self.assertEqual(c8.op14_status, STATUS_FINITE_MODEL_PROPERTY_PROVED)

    def test_determinism_json_exactness_and_track_filtering(self) -> None:
        rep_a = self.report_oracle
        rep_b = run_boundary_trials(verify_wasm=False)
        self.assertEqual(rep_a.to_dict(), rep_b.to_dict())
        self.assertEqual(rep_a.to_json(), rep_b.to_json())
        parsed = _loads_exact(rep_a.to_json())
        self.assertEqual(parsed["overall_certification"], OVERALL_CERTIFICATION)

        grouped = trials_by_category(rep_a)
        self.assertEqual(set(grouped.keys()), set(OUTCOME_CATEGORIES))
        self.assertEqual(sum(len(v) for v in grouped.values()), rep_a.total_trials)

        for track in ALL_TRACKS:
            sub = run_boundary_trials(verify_wasm=False, tracks=(track,))
            self.assertTrue(sub.all_expectations_matched)
            self.assertEqual(set(sub.track_counts.keys()), {track})
            self.assertTrue(all(t.track == track for t in sub.trials))

        with self.assertRaises(ValueError):
            run_boundary_trials(verify_wasm=False, tracks=("nonexistent_track",))


class TestBoundaryTrialsHygiene(unittest.TestCase):
    """AST & bytecode hygiene checks for M8-1 owned files."""

    def test_zero_asserts_zero_floats_and_no_pycache(self) -> None:
        owned = (
            _SC_DIR / "boundary_trials.py",
            _TESTS_DIR / "test_boundary_trials.py",
        )
        for path in owned:
            self.assertTrue(path.is_file(), f"Missing owned file {path}")
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {path}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"Float literal in {path}:{getattr(node, 'lineno', 0)}")

        caches = list(_SC_DIR.rglob("__pycache__"))
        self.assertEqual(caches, [], f"Unexpected __pycache__ directories: {caches}")


if __name__ == "__main__":
    unittest.main()
