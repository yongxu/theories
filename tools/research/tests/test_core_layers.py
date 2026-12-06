"""Tests for pure-topological core_layers generation (`EXACT_LEAN=0`, `-O`-safe)."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

from tools.research import core_layers


class CoreLayersTest(unittest.TestCase):
    def test_live_core_layers_complete_and_rule2_safe(self) -> None:
        outputs = core_layers.render(core_layers.ROOT)
        self.assertIn(core_layers.OUT_JSON, outputs)
        self.assertIn(core_layers.OUT_MD, outputs)
        data = json.loads(outputs[core_layers.OUT_JSON])
        bdir = core_layers.ROOT / core_layers.BECOMING_DIR
        live_count = len(list(bdir.rglob("*.lean")))
        self.assertEqual(data["core_summary"]["total_becoming_modules"], live_count)
        self.assertGreaterEqual(data["core_summary"]["kernel_subgroup_count"], 6)
        self.assertGreater(data["core_summary"]["layer_counts"].get("standalone_unmapped_yet", 0), 0)
        self.assertGreater(data["core_summary"]["layer_counts"].get("witnesses_and_instances", 0), 0)
        self.assertEqual(
            outputs,
            core_layers.render(core_layers.ROOT),
            "core_layers.render must be deterministic",
        )
        self.assertIn("standalone_unmapped_yet", outputs[core_layers.OUT_MD])
        self.assertIn("Becoming.Kernel.Modal", outputs[core_layers.OUT_MD])


if __name__ == "__main__":
    unittest.main()
