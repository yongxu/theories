#!/usr/bin/env python3
"""AI-written (28 November 2026) -O-safe unit tests for `protocol_lab.py` (v2.0.0)."""
from __future__ import annotations

import json
import unittest
from pathlib import Path

from protocol_lab import (
    ARMS,
    REGIMES,
    SEEDS,
    exact_two_sided_sign_p,
    generate_world,
    render_readme,
    run_benchmark,
)


class ProtocolLabTests(unittest.TestCase):
    def test_determinism_episode_count_and_matched_worlds(self):
        r1 = run_benchmark()
        r2 = run_benchmark()
        self.assertEqual(r1["ledger_sha256"], r2["ledger_sha256"])
        self.assertEqual(r1["episodes_total"], len(REGIMES) * len(ARMS) * len(SEEDS))
        self.assertEqual(r1["rule2_certification"], "NEVER_CERTIFIED_BY_FINITE_SIMULATION")
        # R5 and R5b share identical exogenous worlds on every seed
        for s in SEEDS[:5]:
            self.assertEqual(generate_world("R5_GrammarCapture", s), generate_world("R5b_ExternalLossEscape", s))

    def test_always_safe_blind_throttle_control_fails_service_everywhere(self):
        data = run_benchmark()
        for regime in REGIMES:
            arm = data["summary"][regime]["AlwaysSafe"]
            self.assertEqual(arm["shared_survival"], 1.0, f"AlwaysSafe should survive reserve in {regime}")
            self.assertEqual(arm["joint_viable"], 0.0, f"AlwaysSafe must fail service floor in {regime}")

    def test_r1_r2_r3_and_r5_vs_r5b_separations(self):
        data = run_benchmark()
        r1 = data["summary"]["R1_BlindDrawdown"]
        self.assertGreaterEqual(r1["LiveDaoliProtocol"]["joint_viable"], 0.90)
        self.assertGreater(r1["LiveDaoliProtocol"]["joint_viable"], r1["Siloed"]["joint_viable"])
        # Wall A: constant slogan adds zero extra viability over Siloed
        self.assertEqual(r1["Slogan"]["joint_viable"], r1["Siloed"]["joint_viable"])

        r2 = data["summary"]["R2_XORCrossParadigm"]
        self.assertGreater(
            r2["LiveDaoliProtocol"]["shared_survival"],
            r2["LiveNoXOR"]["shared_survival"],
            "XOR must strictly improve reserve survival over LiveNoXOR under lagged reserve gauge",
        )
        self.assertGreater(
            r2["LiveDaoliProtocol"]["joint_viable"],
            r2["LiveNoXOR"]["joint_viable"],
        )

        r3 = data["summary"]["R3_OneWayDependent"]
        self.assertGreaterEqual(r3["LiveDaoliProtocol"]["joint_viable"], 0.85)
        self.assertLessEqual(r3["LiveDaoliProtocol"]["dep_survival"], 0.15)
        self.assertGreaterEqual(r3["LiveDaoli_ShengSheng"]["both_viable"], 0.85)

        r5 = data["summary"]["R5_GrammarCapture"]
        r5b = data["summary"]["R5b_ExternalLossEscape"]
        self.assertLessEqual(r5["LiveDaoliProtocol"]["joint_viable"], 0.25)
        self.assertGreaterEqual(r5b["LiveDaoliProtocol"]["joint_viable"], 0.85)
        # Honest finding: captured shared grammar performs worse than decentralized Siloed!
        self.assertLess(r5["LiveDaoliProtocol"]["joint_viable"], r5["Siloed"]["joint_viable"])

    def test_stress_walls_break_live_protocol_honestly(self):
        data = run_benchmark()
        self.assertLessEqual(data["summary"]["R4_SubCadenceShock"]["LiveDaoliProtocol"]["joint_viable"], 0.30)
        self.assertLessEqual(data["summary"]["R6_AliasedWitnessNoise"]["LiveDaoliProtocol"]["joint_viable"], 0.50)

    def test_exact_sign_p_sanity(self):
        self.assertEqual(exact_two_sided_sign_p(0, 0), 1.0)
        self.assertAlmostEqual(exact_two_sided_sign_p(10, 0), 2 / 1024, places=12)

    def test_saved_results_and_rendered_readme_match_live_run(self):
        here = Path(__file__).resolve().parent
        saved = here / "results.json"
        readme = here / "README.md"
        audit_p = here / "lean-audit.json"
        if saved.exists():
            on_disk = json.loads(saved.read_text(encoding="utf-8"))
            live = run_benchmark()
            self.assertEqual(on_disk["ledger_sha256"], live["ledger_sha256"])
            if readme.exists() and audit_p.exists():
                audit = json.loads(audit_p.read_text(encoding="utf-8"))
                self.assertEqual(
                    readme.read_text(encoding="utf-8"),
                    render_readme(live, audit),
                    "README.md out of sync with results.json / lean-audit.json; run protocol_lab.py --write --render-readme",
                )


if __name__ == "__main__":
    unittest.main()
