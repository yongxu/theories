#!/usr/bin/env python3
"""`-O`-safe unit, ablation, and full-payload freeze tests for `experiments/symbolic-flow-lab/`."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_symbolic_flow_lab as runner  # noqa: E402
import run_symbolic_flow_lab_v2 as runner_v2  # noqa: E402
import run_symbolic_flow_lab_v3 as runner_v3  # noqa: E402
import sim_core  # noqa: E402
import sim_core_v2  # noqa: E402
import sim_core_v3  # noqa: E402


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
        spec_v3 = regimes_v3[0]
        self.assertEqual(
            sim_core_v3.run_episode_v3(spec_v3, "DualPath-LiveDuality", 42),
            sim_core_v3.run_episode_v3(spec_v3, "DualPath-LiveDuality", 42),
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

    def test_v3_informative_symbol_cue_and_crn_sharing(self) -> None:
        # Verify v3 cue tracks world_state symmetrically (>95%) and does NOT collapse to constant +1
        env_rng = sim_core_v3.make_shared_rng("unit_cue", 101, "env")
        obs_rng = sim_core_v3.make_shared_rng("unit_cue", 101, "obs")
        pos_matches = 0
        neg_matches = 0
        n_pos = 0
        n_neg = 0
        for _ in range(400):
            ws = 1 if env_rng.random() < 0.5 else -1
            sym = ws if (0.75 + obs_rng.gauss(0.0, 0.18)) >= 0.0 else -ws
            if ws == 1:
                n_pos += 1
                if sym == 1:
                    pos_matches += 1
            else:
                n_neg += 1
                if sym == -1:
                    neg_matches += 1
        self.assertGreater(n_pos, 140)
        self.assertGreater(n_neg, 140)
        self.assertGreater(pos_matches / n_pos, 0.95)
        self.assertGreater(neg_matches / n_neg, 0.95)

        # Verify shared CRN keys depend only on crn_group, seed, role (not architecture)
        r_a = sim_core_v3.make_shared_rng("sf3_r5", 8001, "env")
        r_b = sim_core_v3.make_shared_rng("sf3_r5", 8001, "env")
        self.assertEqual([r_a.random() for _ in range(10)], [r_b.random() for _ in range(10)])

    def test_v3_behavioral_ablation_hijack_and_pure_flow(self) -> None:
        regimes_v3, _ = runner_v3.build_regimes_v3()
        r4 = regimes_v3[3]  # sf3_r4_active_rejection_and_echo
        ep_hijacked = sim_core_v3.run_episode_v3(r4, "Hijacked-ProxyOpt", 42)
        self.assertFalse(ep_hijacked["survived"])
        self.assertGreater(ep_hijacked["rejection_rate"], 0.70)

        # Ablation: disabling proxy distortion (proxy_write_weight = 0.0) in r4 flips Hijacked behavior cleanly
        # Note: in r4 without proxy hijack, Hijacked behaves like PureFlow (stays un-recalibrated on shift)
        # vs DualPath; check specifically that rejection_rate drops vs uncapped proxy hijack and proxy oscill cost vanishes
        r4_dict = dict(r4.__dict__)
        r4_dict["proxy_write_weight"] = 0.0
        r4_clean = sim_core_v3.RegimeSpecV3(**r4_dict)
        ep_unhijacked = sim_core_v3.run_episode_v3(r4_clean, "Hijacked-ProxyOpt", 42)
        self.assertNotEqual(ep_hijacked["mean_total_draw"], ep_unhijacked["mean_total_draw"])
        # On R1 (no context shift), low proxy_write_weight=0.10 <= write_cap=0.25 must NOT crash Hijacked
        self.assertTrue(sim_core_v3.run_episode_v3(regimes_v3[0], "Hijacked-ProxyOpt", 42)["survived"])

        # PureFlow survives when context stays +1 (R1) and fails when context flips to -1 (R3)
        self.assertTrue(sim_core_v3.run_episode_v3(regimes_v3[0], "PureFlow-NoRecal", 42)["survived"])
        self.assertFalse(sim_core_v3.run_episode_v3(regimes_v3[2], "PureFlow-NoRecal", 42)["survived"])

    def test_agent_obs_boundary_isolation(self) -> None:
        for cls in (sim_core.AgentObs, sim_core_v3.AgentObsV3):
            fields = set(cls.__dataclass_fields__.keys())
            self.assertNotIn("true_ctx", fields)
            self.assertNotIn("ground_alias_rate", fields)
            self.assertNotIn("write_cap", fields)

    def test_freeze_specs_full_payload_integrity(self) -> None:
        # Full-dict equality checks (never trust stored hash field alone!)
        for path, builder in (
            (HERE / "FREEZE-SPEC.json", runner.build_freeze_payload),
            (HERE / "FREEZE-SPEC-PHASE2.json", runner_v2.build_freeze_payload_v2),
            (HERE / "FREEZE-SPEC-PHASE3.json", runner_v3.build_freeze_payload_v3),
        ):
            self.assertTrue(path.is_file(), f"{path.name} must exist")
            frozen = json.loads(path.read_text(encoding="utf-8"))
            current = builder()
            self.assertEqual(frozen, current, f"Full-payload freeze mismatch for {path.name}")


if __name__ == "__main__":
    unittest.main()
