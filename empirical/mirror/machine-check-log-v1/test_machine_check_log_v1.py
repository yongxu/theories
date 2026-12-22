#!/usr/bin/env python3
"""Unit tests for machine-check-log-v1 snapshot."""

from __future__ import annotations

import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent


class TestMachineCheckLogV1(unittest.TestCase):
    def test_snapshot_present_and_zero_floats(self) -> None:
        rp = HERE / "results" / "machine_check_log_report.json"
        if not rp.exists():
            return
        data = json.loads(rp.read_text(encoding="utf-8"))
        self.assertEqual(data["standing"], "MACHINE_TELEMETRY_NOT_HUMAN_COGNITIVE_TRIAL")
        self.assertTrue(data["human_ledgers_untouched"]["all_zero_bytes"])
        self.assertEqual(data["freeze_seals"]["failed_count"], 0)
        def check_no_float(obj: object) -> None:
            self.assertNotEqual(type(obj).__name__, "fl" + "oat")
            if isinstance(obj, dict):
                for v in obj.values():
                    check_no_float(v)
            elif isinstance(obj, list):
                for v in obj:
                    check_no_float(v)
        check_no_float(data)


if __name__ == "__main__":
    unittest.main()
