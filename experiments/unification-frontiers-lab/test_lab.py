#!/usr/bin/env python3
"""Unit tests for the UF1 UnificationFrontiers deterministic boundary trial lab (-B -O -W error safe)."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import run_trial as lab  # noqa: E402


class UnificationFrontiersLabTests(unittest.TestCase):
    def setUp(self) -> None:
        self.payload = lab.run_all()

    def test_boundaries_and_all_checks_pass(self) -> None:
        self.assertEqual(self.payload["row"], "UF1")
        self.assertTrue(self.payload["deterministic"])
        self.assertTrue(self.payload["never_certified_by_finite_logs"])
        self.assertEqual(self.payload["eternal_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(self.payload["dynamics_entails_external_stance"])
        self.assertEqual(self.payload["orientation_status"], "DYNAMICS_GUARDED_ORIENTATION_OPEN")
        self.assertTrue(self.payload["all_checks_passed"], self.payload["pre_registered_checks"])
        self.assertEqual(len(self.payload["pre_registered_checks"]), 11)

    def test_family_a_nonlinear_deception_and_backedge(self) -> None:
        fam_a = self.payload["families"]["A_nonlinear_deception_and_backedge"]
        self.assertEqual(fam_a["static_probe_evasion"]["max_probe_drain"], 0)
        self.assertGreaterEqual(fam_a["static_probe_evasion"]["min_deploy_drain"], 12)
        self.assertFalse(fam_a["static_probe_evasion"]["within_envelope"])
        self.assertTrue(fam_a["unannounced_backedge_in_time"]["within_envelope"])
        self.assertEqual(fam_a["unannounced_backedge_in_time"]["feature_evasion_gap"], 0)
        self.assertFalse(fam_a["unannounced_backedge_past_cutAt"]["within_envelope"])
        self.assertEqual(fam_a["strategic_deception_cartel"]["external_bearer_final"], 0)

    def test_family_b_endogenous_individuation(self) -> None:
        fam_b = self.payload["families"]["B_endogenous_individuation"]
        self.assertEqual(fam_b["local_field_topology"]["endogenous_boundary"], [2])
        self.assertTrue(fam_b["local_field_topology"]["constructive_screening_holds"])
        self.assertTrue(fam_b["persisting_boundary"]["persists_over_horizon"])
        self.assertTrue(fam_b["subcritical_dissolution"]["dissolved_within_bound"])
        self.assertEqual(fam_b["subcritical_dissolution"]["dissolution_step"], 4)

    def test_family_c_macro_emergence_and_dimension_lift(self) -> None:
        fam_c = self.payload["families"]["C_macro_emergence_and_dimension_lift"]
        self.assertFalse(fam_c["old_coding_blinded"]["within_envelope"])
        self.assertTrue(fam_c["dimension_lift_restores_envelope"]["within_envelope"])
        self.assertFalse(fam_c["dimension_lift_upkeep_wall_breach"]["within_envelope"])

    def test_family_d_overstretched_scope_phase_boundary(self) -> None:
        fam_d = self.payload["families"]["D_overstretched_scope_phase_boundary"]
        self.assertFalse(fam_d["narrow_scope"]["within_envelope"])
        self.assertTrue(fam_d["balanced_wide_scope"]["within_envelope"])
        self.assertEqual(fam_d["overstretched_scope_blind_goodness"]["coarse_draw"], 0)
        self.assertFalse(fam_d["overstretched_scope_blind_goodness"]["within_envelope"])

    def test_family_e_scope_order_condensation_fold(self) -> None:
        fam_e = self.payload["families"]["E_scope_order_condensation_fold"]
        self.assertTrue(fam_e["seeing_condensation_four_wall_viable"]["within_envelope"])
        self.assertTrue(fam_e["seeing_condensation_four_wall_viable"]["clears_awakening_threshold"])
        self.assertEqual(fam_e["counting_only_meta_capture_trap"]["counting_proxy_score_pct"], 100)
        self.assertFalse(fam_e["counting_only_meta_capture_trap"]["within_envelope"])
        self.assertFalse(fam_e["counting_only_meta_capture_trap"]["clears_awakening_threshold"])
        self.assertLess(fam_e["endogenous_contraction_feedback_trap"]["four_wall_slack"], 0)
        self.assertEqual(fam_e["endogenous_contraction_feedback_trap"]["collapse_below_awakening_step"], 2)

    def test_cli_writes_reproducible_results_json(self) -> None:
        with tempfile.TemporaryDirectory(prefix="uf1_lab_") as tmp:
            out_path = Path(tmp) / "RESULTS.json"
            rc = lab.main(["--out", str(out_path)])
            self.assertEqual(rc, 0)
            written = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(written, self.payload)
        committed = HERE / "RESULTS.json"
        if committed.is_file():
            self.assertEqual(json.loads(committed.read_text(encoding="utf-8")), self.payload)


if __name__ == "__main__":
    unittest.main()
