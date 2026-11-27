#!/usr/bin/env python3
"""AI-written (28 November 2026) -O-safe unit tests for `daoli_translator`."""
from __future__ import annotations

import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from daoli_translator import CASES, diagnose_case, get_case, verify_lean_anchors

PKG_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG_DIR.parents[1]


class DaoliTranslatorTests(unittest.TestCase):
    def test_all_five_cases_diagnose_cleanly_with_anti_green_light_and_falsifiers(self):
        self.assertEqual(len(CASES), 5)
        for cid, spec in CASES.items():
            with self.subTest(case=cid):
                rep = diagnose_case(spec)
                self.assertEqual(rep.overall_certification, "NEVER_CERTIFIED_BY_STATIC_SPEC")
                self.assertGreaterEqual(len(rep.rule2_falsifiers), 2)
                self.assertTrue(rep.overlap_with_lean)
                self.assertTrue(rep.divergence_from_lean)
                self.assertTrue(rep.parameter_provenance)

    def test_expected_structural_statuses_across_five_paradigms(self):
        self.assertEqual(diagnose_case(get_case("ai_rlhf_self_refit_judge")).overall_structural_status, "OBSTRUCTED")
        self.assertEqual(diagnose_case(get_case("org_kpi_goodhart_ratchet")).overall_structural_status, "OBSTRUCTED")
        self.assertEqual(diagnose_case(get_case("classical_laozi_ch77_compounding")).overall_structural_status, "OBSTRUCTED")

        # Fishery: boats GUARDED at 60 >= 40, mussel bed breaches 70 -> ETHICAL_BOUNDARY_OPEN
        fish = diagnose_case(get_case("ecological_fishery_mussel_bed"))
        self.assertEqual(fish.overall_structural_status, "GUARDED")
        oneway = next(c for c in fish.checks if c.check_id == "one_way_not_entails_boundary")
        self.assertEqual(oneway.status, "ETHICAL_BOUNDARY_OPEN")
        self.assertTrue(oneway.evidence["uncounted_one_way_dependents"][0]["breaches_threshold"])

        # Guoyu illustrative viable configuration passes all 5 checks GUARDED
        guoyu = diagnose_case(get_case("classical_guoyu_he_shi_shengwu"))
        self.assertEqual(guoyu.overall_structural_status, "GUARDED")
        self.assertTrue(all(c.status == "GUARDED" for c in guoyu.checks))

    def test_exact_fraction_cadence_boundary_and_json_parse_float(self):
        spec = copy.deepcopy(get_case("classical_guoyu_he_shi_shengwu"))
        # initial=10, floor=2, renewal=4, iface=1 -> draw=6 gives net_drain = 6+1-4 = 3;
        # lag=2, switch=1 -> needed = 2 + 3*2 + 1 = 9 <= 10; lag=7/3 -> needed = 2 + 7 + 1 = 10 (exact GUARDED)
        spec["sustaining_reserves"][0]["draw_per_step"] = "6"
        spec["cadence"]["review_lag_steps"] = "7/3"
        cad_ok = next(c for c in diagnose_case(spec).checks if c.check_id == "cadence_and_viability_cone")
        self.assertEqual(cad_ok.status, "GUARDED")

        # Exact JSON decimal 2.0000000000000001 with draw=6, switch=2 -> needed = 2 + 3*(2+1e-16) + 2 = 10 + 3e-16 > 10!
        spec_json = copy.deepcopy(spec)
        spec_json["cadence"]["switchover_draw"] = "2"
        spec_json["cadence"]["review_lag_steps"] = 2  # replaced in raw JSON string
        raw = json.dumps(spec_json).replace('"review_lag_steps": 2', '"review_lag_steps": 2.0000000000000001')
        with tempfile.TemporaryDirectory(prefix="daoli_json_") as tmp:
            fp = Path(tmp) / "edge.json"
            fp.write_text(raw, encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, "-B", "-O", "-m", "daoli_translator", "check-file", str(fp), "--json"],
                cwd=str(PKG_DIR),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            out = json.loads(proc.stdout)[0]
            cad = next(c for c in out["checks"] if c["check_id"] == "cadence_and_viability_cone")
            self.assertEqual(cad["status"], "OBSTRUCTED", "Exact JSON decimal must NOT round away 1e-16 shortfall!")

    def test_input_validation_rejects_bad_types_negatives_empty_and_null_falsifiers(self):
        base = get_case("classical_guoyu_he_shi_shengwu")

        # Negative lag rejected
        neg = copy.deepcopy(base)
        neg["cadence"]["review_lag_steps"] = "-4"
        with self.assertRaises(ValueError):
            diagnose_case(neg)

        # Empty reserves rejected
        empty_res = copy.deepcopy(base)
        empty_res["sustaining_reserves"] = []
        with self.assertRaises(ValueError):
            diagnose_case(empty_res)

        # String "false" for boolean field rejected
        bad_bool = copy.deepcopy(base)
        bad_bool["witnesses"]["live_post_commit_reread"] = "false"
        with self.assertRaises(ValueError):
            diagnose_case(bad_bool)

        # [None] falsifier rejected
        null_f = copy.deepcopy(base)
        null_f["rule2_falsifiers"] = [None]
        with self.assertRaises(ValueError):
            diagnose_case(null_f)

    def test_distinguishes_blind_unconstrained_and_not_applicable_threat_models(self):
        spec = copy.deepcopy(get_case("ecological_fishery_mussel_bed"))
        # Add unread channel while has_room=False -> must be BLIND_UNCONSTRAINED, NEVER "All enter interface"!
        spec["couplings"]["sustaining_channels"].append("hidden_salinity")
        rep = diagnose_case(spec)
        coup = next(c for c in rep.checks if c.check_id == "coupling_blindness")
        self.assertEqual(coup.status, "BLIND_UNCONSTRAINED")
        self.assertEqual(rep.overall_structural_status, "BLIND_UNCONSTRAINED")
        self.assertNotIn("All declared sustaining channels", coup.summary)

        # Single-actor non-strategic case -> witness check is NOT_APPLICABLE (not spurious OBSTRUCTED)
        spec2 = copy.deepcopy(get_case("ecological_fishery_mussel_bed"))
        spec2["witnesses"]["concurrent_drawers"] = False
        spec2["witnesses"]["strategic_or_split_facade_risk"] = False
        rep2 = diagnose_case(spec2)
        wit = next(c for c in rep2.checks if c.check_id == "concurrent_and_witness_audit")
        self.assertEqual(wit.status, "NOT_APPLICABLE")

    def test_all_lean_anchors_exact_match_in_passed_receipts_only(self):
        anchors: list[str] = []
        for spec in CASES.values():
            rep = diagnose_case(spec)
            anchors.extend(rep.lean_anchors)
            anchors.extend(c.lean_anchor for c in rep.checks)
        ok, missing = verify_lean_anchors(list(dict.fromkeys(anchors)), REPO_ROOT)
        self.assertEqual(missing, [], f"Missing exact receipt-verified Lean anchors: {missing}")
        self.assertGreaterEqual(len(ok), 10)
        # Suffix-only bogus name must NOT match
        ok_bad, miss_bad = verify_lean_anchors(["not_entails"], REPO_ROOT)
        self.assertEqual(ok_bad, [])
        self.assertEqual(miss_bad, ["not_entails"])

    def test_cli_diagnose_all_json_and_verify_lean(self):
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "daoli_translator", "diagnose", "all", "--json", "--verify-lean"],
            cwd=str(PKG_DIR),
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        parsed = json.loads(proc.stdout)
        self.assertEqual(len(parsed), 5)
        for item in parsed:
            self.assertEqual(item["lean_anchor_verification"]["missing"], [])


if __name__ == "__main__":
    unittest.main()
