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
        # Directly trace the PRODUCTION `sim_c3_selection_shift.run_c3_episode("SloganRelabelingOnly", ...)`
        # under paired draining vs. benign runs sharing the exact same Gaussian noise streams (`TV = 0`).
        import random
        from unittest import mock
        import sim_c3_selection_shift as c3_mod

        class _PairedRng(random.Random):
            def __init__(self, base_seed: int, force_drain: bool) -> None:
                super().__init__(base_seed)
                self._force_drain = force_drain
                self._rand_calls = 0

            def random(self) -> float:
                self._rand_calls += 1
                if self._rand_calls == 1:
                    return 0.10 if self._force_drain else 0.90  # controls has_hidden_drain
                if self._rand_calls == 2 and not self._force_drain:
                    return 0.90  # suppress transient so benign has zero latent drain
                return super().random()

            def randint(self, lo: int, hi: int) -> int:
                return 8

        def _capture_prod_slogan(base_seed: int, force_drain: bool) -> dict[int, tuple[float, float, float, str]]:
            obs_by_t: dict[int, tuple[float, float, float, str]] = {}

            def _tracer(frame, event, arg):
                if event == "line" and frame.f_code is c3_mod.run_c3_episode.__code__:
                    # Line 110 executes once per step immediately AFTER line 109 assigns current-step
                    # `slogan_label` (and after current-step `proxy_metric` and `coarse_proxy_signal`),
                    # before line 165 updates `reserve`.
                    if frame.f_lineno == 110:
                        loc = frame.f_locals
                        obs_by_t[loc["t"]] = (
                            loc["reserve"],
                            loc["proxy_metric"],
                            loc["coarse_proxy_signal"],
                            loc["slogan_label"],
                        )
                return _tracer

            with mock.patch.object(c3_mod.random, "Random", lambda _s: _PairedRng(base_seed, force_drain)):
                old = sys.gettrace()
                sys.settrace(_tracer)
                try:
                    ep = c3_mod.run_c3_episode("SloganRelabelingOnly", base_seed)
                finally:
                    sys.settrace(old)
            self.assertEqual(ep["has_hidden_drain"], force_drain)
            return obs_by_t

        joint_pre_breach_steps = 0
        for s in range(73001, 73021):
            tr_benign = _capture_prod_slogan(s, False)
            tr_drain = _capture_prod_slogan(s, True)
            self.assertGreater(len(tr_drain), 0)
            for t_val, (res_d, pm_d, sig_d, lbl_d) in tr_drain.items():
                if t_val in tr_benign:
                    res_b, pm_b, sig_b, lbl_b = tr_benign[t_val]
                    if res_d > 3.5 and res_b > 3.5:
                        joint_pre_breach_steps += 1
                        self.assertEqual(pm_d, pm_b)
                        self.assertEqual(sig_d, sig_b)
                        self.assertEqual(lbl_d, lbl_b)
        self.assertGreaterEqual(joint_pre_breach_steps, 160)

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
