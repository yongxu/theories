#!/usr/bin/env python3
"""Non-frozen post-freeze integrity & hygiene suite for `aesthetic-mirror-ha4-lab` (`-B -O -W error` safe)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402


class TestHA4FrozenIntegrity(unittest.TestCase):
    def test_01_freeze_spec_and_recompute_7_of_7(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        for rel, exp in spec["file_sha256"].items():
            act = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(act, exp, f"Frozen SHA-256 mismatch on {rel}")
        committed = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        recomputed = run_lab.run_all_and_analyze()
        self.assertEqual(committed, recomputed)
        self.assertEqual(recomputed["rule2_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(recomputed["criteria_passed"], 7)
        self.assertEqual(recomputed["criteria_total"], 7)
        self.assertTrue(recomputed["all_criteria_pass"])

    def test_02_hygiene_no_bare_assert_no_actual_home_paths(self) -> None:
        needle = "/" + "Users" + "/ren"
        for rel in ("sim.py", "run_lab.py", "test_lab.py", "PROTOCOL.md", "RESULTS.md", "POSTHOC-DIAGNOSTICS.md"):
            txt = (HERE / rel).read_text(encoding="utf-8")
            self.assertNotIn(needle, txt)
            if rel.endswith(".py"):
                for line in txt.splitlines():
                    stripped = line.lstrip()
                    if stripped.startswith("#"):
                        continue
                    self.assertFalse(stripped.startswith("assert "), f"Bare assert in {rel}: {line}")


if __name__ == "__main__":
    unittest.main()
