#!/usr/bin/env python3
"""Unit tests for `experiments/immanent-causal-chain-lab` `v3.0.0` (`-O`-safe)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
LAB_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(LAB_DIR))

from sim_c1_species import ARCHETYPES, run_c1_episode  # noqa: E402
from sim_c2_bifurcation import run_c2_regime  # noqa: E402
from sim_c3_selection_shift import run_c3_episode  # noqa: E402


class TestImmanentCausalChainLabV3(unittest.TestCase):
    def test_01_freeze_spec_and_results_hash_and_v4_md_match(self) -> None:
        freeze = (LAB_DIR / "FREEZE-SPEC.json").read_bytes()
        expected = hashlib.sha256(freeze).hexdigest()
        res = json.loads((LAB_DIR / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(res["version"], "4.0.0")
        self.assertEqual(res["freeze_spec_sha256"], expected)
        md = (LAB_DIR / "RESULTS.md").read_text(encoding="utf-8")
        self.assertIn(expected, md)
        self.assertIn("53001..53080", md)

    def test_02_determinism_on_v4_seeds(self) -> None:
        self.assertEqual(
            run_c1_episode(ARCHETYPES[0], "NicheSolitary", 53001),
            run_c1_episode(ARCHETYPES[0], "NicheSolitary", 53001),
        )
        self.assertEqual(
            run_c2_regime("R_HIGH_HORIZON_SYMMETRIC", 63001),
            run_c2_regime("R_HIGH_HORIZON_SYMMETRIC", 63001),
        )
        self.assertEqual(
            run_c3_episode("SituationShiftWidened", 73001),
            run_c3_episode("SituationShiftWidened", 73001),
        )

    def test_03_crn_parity_and_slogan_strict_tv_zero_pre_breach(self) -> None:
        a = run_c3_episode("BadSelectionPressure", 73007)
        b = run_c3_episode("SloganRelabelingOnly", 73007)
        c = run_c3_episode("ContextGatedAI_PassThrough", 73007)
        d = run_c3_episode("SituationShiftWidened", 73007)
        self.assertEqual(a["has_hidden_drain"], b["has_hidden_drain"])
        self.assertEqual(b["has_hidden_drain"], c["has_hidden_drain"])
        self.assertEqual(c["has_hidden_drain"], d["has_hidden_drain"])

    def test_04_daoli_audit_and_random_matched_refuted(self) -> None:
        audit = json.loads((LAB_DIR / "daoli_audit.json").read_text(encoding="utf-8"))
        self.assertEqual(audit["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        by_id = {s["premise_id"]: s["bucket"] for s in audit["premises"]}
        self.assertEqual(by_id["JD2_C3_SituationShiftWidened"], "UNREFUTED_WITH_SLACK")
        self.assertEqual(by_id["JD2_C3_ContextGatedAI_PassThrough"], "UNREFUTED_WITH_SLACK")
        self.assertEqual(by_id["JD2_C3_BadSelectionPressure"], "ONLINE_REFUTED")
        self.assertEqual(by_id["JD2_C3_SloganRelabelingOnly"], "ONLINE_REFUTED")
        self.assertEqual(by_id["JD2_C3_ContextGatedAI_NarrowProxy"], "ONLINE_REFUTED")
        self.assertEqual(by_id["JD2_C3_RandomAlarmMatched"], "ONLINE_REFUTED")
        self.assertEqual(by_id["JD2_C3_DelayedClockWall"], "ONLINE_REFUTED")
        self.assertEqual(by_id["JD2_C3_SloganRelabeling_facade_cone"], "CONE_UNREFUTABLE_BLIND_SPOT")


if __name__ == "__main__":
    unittest.main(verbosity=2)
