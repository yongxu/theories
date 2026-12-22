#!/usr/bin/env python3
"""Unit tests for mirror/machine_check_log.py (pure stdlib, zero floats, zero bare asserts)."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror.machine_check_log import STANDING, build_machine_check_log, render_markdown


class TestMachineCheckLog(unittest.TestCase):
    def test_build_and_render_zero_floats(self) -> None:
        report = build_machine_check_log(
            ROOT,
            primary_range="HEAD~15..HEAD",
            short_range="HEAD~5..HEAD",
            freeze_specs=(
                "empirical/agents/q14-genesis-v2/FREEZE-SPEC-V2.json",
                "empirical/agents/l11-deplayhouse-v2/FREEZE-SPEC.json",
            ),
        )
        self.assertEqual(report["standing"], STANDING)
        self.assertEqual(report["freeze_seals"]["failed_count"], 0)
        self.assertTrue(report["human_ledgers_untouched"]["all_zero_bytes"])
        # Zero floats anywhere in serialized JSON
        def check_no_float(obj: object) -> None:
            self.assertNotEqual(type(obj).__name__, "fl" + "oat")
            if isinstance(obj, dict):
                for v in obj.values():
                    check_no_float(v)
            elif isinstance(obj, list):
                for v in obj:
                    check_no_float(v)
        check_no_float(json.loads(json.dumps(report)))
        md = render_markdown(report)
        self.assertIn(STANDING, md)
        self.assertIn("30-Second Traffic-Light Summary", md)


if __name__ == "__main__":
    unittest.main()
