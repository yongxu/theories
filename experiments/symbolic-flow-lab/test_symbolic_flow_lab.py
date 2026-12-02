#!/usr/bin/env python3
"""`-O`-safe unit tests for `experiments/symbolic-flow-lab/`."""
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
import sim_core  # noqa: E402
import sim_core_v2  # noqa: E402


class TestSymbolicFlowLab(unittest.TestCase):
    def test_determinism_on_pilot_seed(self) -> None:
        regimes, _ = runner.build_regimes()
        spec = regimes[0]
        a = sim_core.run_episode(spec, "DualPath-LiveDuality", 42)
        b = sim_core.run_episode(spec, "DualPath-LiveDuality", 42)
        self.assertEqual(a, b)
        a2 = sim_core_v2.run_episode_v2(spec, "DualPath-LiveDuality", 42)
        b2 = sim_core_v2.run_episode_v2(spec, "DualPath-LiveDuality", 42)
        self.assertEqual(a2, b2)

    def test_v2_rejection_rate_bounded(self) -> None:
        regimes, _ = runner_v2.build_regimes_v2()
        ep = sim_core_v2.run_episode_v2(regimes[3], "Hijacked-ProxyOpt", 42)
        self.assertGreaterEqual(ep["rejection_rate"], 0.0)
        self.assertLessEqual(ep["rejection_rate"], 1.0)

    def test_agent_obs_boundary_isolation(self) -> None:
        fields = set(sim_core.AgentObs.__dataclass_fields__.keys())
        self.assertNotIn("true_ctx", fields)
        self.assertNotIn("ground_alias_rate", fields)
        self.assertNotIn("write_cap", fields)

    def test_freeze_spec_matches_current_sources(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(freeze_path.is_file(), "FREEZE-SPEC.json must exist")
        frozen = json.loads(freeze_path.read_text(encoding="utf-8"))
        current = runner.build_freeze_payload()
        self.assertEqual(frozen["freeze_payload_sha256"], current["freeze_payload_sha256"])
        self.assertEqual(frozen["source_sha256"], current["source_sha256"])

        freeze_v2 = HERE / "FREEZE-SPEC-PHASE2.json"
        self.assertTrue(freeze_v2.is_file(), "FREEZE-SPEC-PHASE2.json must exist")
        frozen_v2 = json.loads(freeze_v2.read_text(encoding="utf-8"))
        current_v2 = runner_v2.build_freeze_payload_v2()
        self.assertEqual(frozen_v2["freeze_payload_sha256"], current_v2["freeze_payload_sha256"])
        self.assertEqual(frozen_v2["source_sha256"], current_v2["source_sha256"])


if __name__ == "__main__":
    unittest.main()
