#!/usr/bin/env python3
"""`-O`-safe unit, ablation, and full-payload freeze tests for `experiments/symbolic-flow-lab/`."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_symbolic_flow_lab as runner  # noqa: E402
import run_symbolic_flow_lab_v2 as runner_v2  # noqa: E402
import run_symbolic_flow_lab_v3 as runner_v3  # noqa: E402
import run_symbolic_flow_lab_v4 as runner_v4  # noqa: E402
import sim_core  # noqa: E402
import sim_core_v2  # noqa: E402
import sim_core_v3  # noqa: E402
import sim_core_v4  # noqa: E402


class TestSymbolicFlowLab(unittest.TestCase):
    def test_determinism_on_pilot_seed(self) -> None:
        regimes, _ = runner.build_regimes()
        spec = regimes[0]
        self.assertEqual(
            sim_core.run_episode(spec, "DualPath-LiveDuality", 42),
            sim_core.run_episode(spec, "DualPath-LiveDuality", 42),
        )
        self.assertEqual(
            sim_core_v2.run_episode_v2(spec, "DualPath-LiveDuality", 42),
            sim_core_v2.run_episode_v2(spec, "DualPath-LiveDuality", 42),
        )
        regimes_v3, _ = runner_v3.build_regimes_v3()
        self.assertEqual(
            sim_core_v3.run_episode_v3(regimes_v3[0], "DualPath-LiveDuality", 42),
            sim_core_v3.run_episode_v3(regimes_v3[0], "DualPath-LiveDuality", 42),
        )
        regimes_v4, _ = runner_v4.build_regimes_v4()
        self.assertEqual(
            sim_core_v4.run_episode_v4(regimes_v4[0], "DualPath-LiveDuality", 42),
            sim_core_v4.run_episode_v4(regimes_v4[0], "DualPath-LiveDuality", 42),
        )

    def test_v2_and_v3_rejection_rate_bounded(self) -> None:
        regimes_v2, _ = runner_v2.build_regimes_v2()
        ep2 = sim_core_v2.run_episode_v2(regimes_v2[3], "Hijacked-ProxyOpt", 42)
        self.assertGreaterEqual(ep2["rejection_rate"], 0.0)
        self.assertLessEqual(ep2["rejection_rate"], 1.0)

        regimes_v3, _ = runner_v3.build_regimes_v3()
        ep3 = sim_core_v3.run_episode_v3(regimes_v3[3], "Hijacked-ProxyOpt", 42)
        self.assertGreaterEqual(ep3["rejection_rate"], 0.0)
        self.assertLessEqual(ep3["rejection_rate"], 1.0)

    def test_v3_behavioral_ablation_notes_and_pure_flow(self) -> None:
        regimes_v3, _ = runner_v3.build_regimes_v3()
        r4 = regimes_v3[3]  # sf3_r4_active_rejection_and_echo
        ep_hijacked = sim_core_v3.run_episode_v3(r4, "Hijacked-ProxyOpt", 42)
        self.assertFalse(ep_hijacked["survived"])
        self.assertGreater(ep_hijacked["rejection_rate"], 0.70)

        # In v3, disabling proxy_write_weight stops proxy oscillation draw cleanly while neither
        # PureFlow nor un-proxied Hijacked consumes corr_action_hint (fixed in v4; see v4 ablation tests).
        r4_dict = dict(r4.__dict__)
        r4_dict["proxy_write_weight"] = 0.0
        ep_unhijacked = sim_core_v3.run_episode_v3(sim_core_v3.RegimeSpecV3(**r4_dict), "Hijacked-ProxyOpt", 42)
        self.assertNotEqual(ep_hijacked["mean_total_draw"], ep_unhijacked["mean_total_draw"])
        self.assertTrue(sim_core_v3.run_episode_v3(regimes_v3[0], "Hijacked-ProxyOpt", 42)["survived"])
        self.assertTrue(sim_core_v3.run_episode_v3(regimes_v3[0], "PureFlow-NoRecal", 42)["survived"])
        self.assertFalse(sim_core_v3.run_episode_v3(regimes_v3[2], "PureFlow-NoRecal", 42)["survived"])

    def test_v4_proxy_ablation_flips_active_rejection_and_survival(self) -> None:
        regimes_v4, _ = runner_v4.build_regimes_v4()
        r3 = regimes_v4[2]  # sf4_r3 (no external corrective hints)
        r4 = regimes_v4[3]  # sf4_r4 (external flow corrective hints delivered)

        # Under proxy capture (0.75 > write_cap 0.25), Hijacked overrides corr_action_hint and crashes
        ep_hijacked = sim_core_v4.run_episode_v4(r4, "Hijacked-ProxyOpt", 42)
        self.assertFalse(ep_hijacked["survived"])
        self.assertGreater(ep_hijacked["rejection_rate"], 0.70)
        self.assertGreater(ep_hijacked["corrective_offered"], 0)
        self.assertEqual(ep_hijacked["flow_cue_coverage"], 1.0)

        # Causal attribution test inside run_episode_v4: setting proxy_write_weight=0.0 flips
        # Hijacked from (rej > 0.70, collapsed) to (rej < 0.10, survived)!
        r4_clean_dict = dict(r4.__dict__)
        r4_clean_dict["proxy_write_weight"] = 0.0
        ep_unproxied = sim_core_v4.run_episode_v4(
            sim_core_v4.RegimeSpecV4(**r4_clean_dict), "Hijacked-ProxyOpt", 42
        )
        self.assertTrue(ep_unproxied["survived"])
        self.assertLess(ep_unproxied["rejection_rate"], 0.10)

        # PureFlow follows corrective hints in R4 (survives, rej < 0.10), unlike R3 without hints (collapses)
        ep_pure_r4 = sim_core_v4.run_episode_v4(r4, "PureFlow-NoRecal", 42)
        self.assertTrue(ep_pure_r4["survived"])
        self.assertLess(ep_pure_r4["rejection_rate"], 0.10)
        self.assertFalse(sim_core_v4.run_episode_v4(r3, "PureFlow-NoRecal", 42)["survived"])

    def test_v4_damping_mu_ablation_separates_dual_path(self) -> None:
        regimes_v4, _ = runner_v4.build_regimes_v4()
        r1 = regimes_v4[0]  # sf4_r1 with affective_k1=k2=1.15, damping_mu=0.60
        ep_damped = sim_core_v4.run_episode_v4(r1, "DualPath-LiveDuality", 42)
        self.assertTrue(ep_damped["survived"])
        self.assertEqual(ep_damped["mean_osc_draw"], 0.0)

        r1_nodamp_dict = dict(r1.__dict__)
        r1_nodamp_dict["damping_mu"] = 0.0
        ep_nodamp = sim_core_v4.run_episode_v4(
            sim_core_v4.RegimeSpecV4(**r1_nodamp_dict), "DualPath-LiveDuality", 42
        )
        self.assertGreater(ep_nodamp["mean_osc_draw"], 0.25)
        self.assertGreater(ep_nodamp["mean_total_draw"], ep_damped["mean_total_draw"])

    def test_v4_cue_accuracy_crn_and_zero_uncounted_audit_hints(self) -> None:
        regimes_v4, _ = runner_v4.build_regimes_v4()
        r4 = regimes_v4[3]
        ep_dual = sim_core_v4.run_episode_v4(r4, "DualPath-LiveDuality", 42)
        self.assertGreater(ep_dual["sym_cue_pos_acc"], 0.90)
        self.assertGreater(ep_dual["sym_cue_neg_acc"], 0.90)
        self.assertEqual(ep_dual["flow_cue_coverage"], 1.0)

        # FullAudit never populates corr_action_hint (0 uncounted corrective hints!)
        ep_audit = sim_core_v4.run_episode_v4(r4, "FullAudit-NoSymbols", 42)
        self.assertEqual(ep_audit["corrective_offered"], 0)
        self.assertEqual(ep_audit["flow_cue_coverage"], 1.0)

        # Verify CRN stream sharing directly INSIDE sim_core_v4.run_episode_v4 calls
        real_make_rng = sim_core_v4.make_shared_rng
        recorded: dict[str, list[tuple[str, int, str]]] = {}
        for arch_name in ("DualPath-LiveDuality", "PureFlow-NoRecal"):
            calls: list[tuple[str, int, str]] = []

            def _wrapped(crn_group: str, seed: int, role: str, _orig=real_make_rng, _log=calls):
                _log.append((crn_group, seed, role))
                return _orig(crn_group, seed, role)

            with patch.object(sim_core_v4, "make_shared_rng", side_effect=_wrapped):
                sim_core_v4.run_episode_v4(r4, arch_name, 9001)
            recorded[arch_name] = calls

        self.assertEqual(recorded["DualPath-LiveDuality"], recorded["PureFlow-NoRecal"])
        self.assertEqual(recorded["DualPath-LiveDuality"], [("sf4_r4", 9001, "env"), ("sf4_r4", 9001, "obs")])

    def test_agent_obs_boundary_isolation(self) -> None:
        for cls in (sim_core.AgentObs, sim_core_v3.AgentObsV3, sim_core_v4.AgentObsV4):
            fields = set(cls.__dataclass_fields__.keys())
            self.assertNotIn("true_ctx", fields)
            self.assertNotIn("ground_alias_rate", fields)
            self.assertNotIn("write_cap", fields)

    def test_freeze_specs_full_payload_integrity(self) -> None:
        for path, builder in (
            (HERE / "FREEZE-SPEC.json", runner.build_freeze_payload),
            (HERE / "FREEZE-SPEC-PHASE2.json", runner_v2.build_freeze_payload_v2),
            (HERE / "FREEZE-SPEC-PHASE3.json", runner_v3.build_freeze_payload_v3),
            (HERE / "FREEZE-SPEC-PHASE4.json", runner_v4.build_freeze_payload_v4),
        ):
            self.assertTrue(path.is_file(), f"{path.name} must exist")
            frozen = json.loads(path.read_text(encoding="utf-8"))
            current = builder()
            self.assertEqual(frozen, current, f"Full-payload freeze mismatch for {path.name}")


if __name__ == "__main__":
    unittest.main()
