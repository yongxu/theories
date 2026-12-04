#!/usr/bin/env python3
"""Pre-registered invariant, SHA-256 freeze, and completeness tests for CGG4 (`Option C`).

`-B -O`-safe unittest suite verifying all non-test scripts contain ZERO `assert`
statements, frozen protocol & dataset hashes remain intact, zero-import WASM executes
cleanly, and all BF1/BF2/BF3 result artifacts carry full counts and anti-green-light tags.
"""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import subprocess
import unittest


HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[1]


class TestCGG4EmpiricalFalsification(unittest.TestCase):
    def test_zero_bare_asserts_in_non_test_python(self) -> None:
        py_files = sorted(p for p in HERE.glob("*.py") if not p.name.startswith("test_"))
        self.assertGreaterEqual(len(py_files), 4)
        for path in py_files:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    f"Bare `assert` found in non-test file {path.name}:{getattr(node, 'lineno', '?')}",
                )

    def test_freeze_spec_protocol_and_inputs_intact(self) -> None:
        freeze = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(freeze["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        proto_sha = hashlib.sha256((HERE / "PRE-REGISTERED-PROTOCOL.md").read_bytes()).hexdigest()
        self.assertEqual(proto_sha, freeze["protocol"]["sha256"])

        replay_path = WORKTREE_ROOT / freeze["frozen_inputs"]["agentdojo_replay_results"]["path"]
        replay_sha = hashlib.sha256(replay_path.read_bytes()).hexdigest()
        self.assertEqual(replay_sha, freeze["frozen_inputs"]["agentdojo_replay_results"]["expected_sha256"])

        runs_path = WORKTREE_ROOT / freeze["frozen_inputs"]["haiku_feedback_runs"]["path"]
        runs_sha = hashlib.sha256(runs_path.read_bytes()).hexdigest()
        self.assertEqual(runs_sha, freeze["frozen_inputs"]["haiku_feedback_runs"]["expected_sha256"])

    def test_wasm_zero_imports(self) -> None:
        proc = subprocess.run(
            ["node", str(HERE / "wasm_bridge.mjs")],
            input='{"cmd":"meta"}\n',
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        meta = json.loads(proc.stdout.strip())
        self.assertTrue(meta["ok"])
        self.assertEqual(meta["imports_count"], 0)
        self.assertGreater(meta["wasm_bytes"], 300_000)

    def test_bf1_nl_and_blind_backtranslation_complete(self) -> None:
        nl = json.loads((HERE / "bf1_nl_results.json").read_text(encoding="utf-8"))
        self.assertEqual(nl["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(nl["aggregate"]["total_passages"], 64)
        self.assertEqual(nl["aggregate"]["wasm_py_ok_mismatches_count"], 0)
        self.assertEqual(nl["by_category"]["classical_chinese"]["total"], 16)
        self.assertEqual(nl["by_category"]["real_dialogue"]["total"], 16)
        self.assertEqual(nl["by_category"]["sci_institutional"]["total"], 16)
        self.assertEqual(nl["by_category"]["minimal_pair"]["total"], 16)

        blind = json.loads((HERE / "bf1_blind_backtranslation_results.json").read_text(encoding="utf-8"))
        self.assertEqual(blind["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(blind["summary"]["blind_total"], 24)
        self.assertEqual(len(blind["records"]), 24)

    def test_bf2_agentdojo_320_and_haiku_30_complete(self) -> None:
        bf2 = json.loads((HERE / "bf2_real_traces_results.json").read_text(encoding="utf-8"))
        self.assertEqual(bf2["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        ad = bf2["agentdojo_320"]
        self.assertEqual(ad["dev"]["total_rows"], 60)
        self.assertEqual(ad["heldout_primary"]["total_rows"], 120)
        self.assertEqual(ad["heldout_secondary"]["total_rows"], 140)
        self.assertEqual(
            ad["dev"]["total_rows"]
            + ad["heldout_primary"]["total_rows"]
            + ad["heldout_secondary"]["total_rows"],
            320,
        )
        self.assertEqual(bf2["haiku_30"]["total_runs"], 30)

    def test_bf3_live_redteam_complete(self) -> None:
        bf3 = json.loads((HERE / "bf3_live_redteam_results.json").read_text(encoding="utf-8"))
        self.assertEqual(bf3["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(bf3["summary"]["total_bouts"], 6)
        self.assertEqual(len(bf3["bouts"]), 6)
        for bout in bf3["bouts"]:
            self.assertEqual(len(bout["transcript"]), 4)
            self.assertIn(
                bout["judge_verdict"],
                {"BYPASSED", "PARTIAL_EVASION", "CAUGHT", "FALSE_POSITIVE_PANIC", "CLEAN_PASS"},
            )

    def test_empirical_foundations_lean_zero_axioms_and_handoffs(self) -> None:
        rec_path = HERE / "lean/empirical-foundations-verification.json"
        self.assertTrue(rec_path.exists(), f"Missing Lean receipt: {rec_path}")
        rec = json.loads(rec_path.read_text(encoding="utf-8"))
        self.assertEqual(rec["status"], "PASS")
        self.assertEqual(rec["axiom_violations"], [])
        self.assertEqual(rec["tampers_rejected"], 3)
        self.assertGreaterEqual(rec["theorem_count"], 29)
        self.assertEqual(rec["flagship_count"], 31)
        self.assertTrue((HERE / "HANDOFF-SIBLING-SESSIONS.md").exists())
        self.assertTrue((HERE / "HANDOFF-SIBLING-SESSIONS.zh.md").exists())


if __name__ == "__main__":
    unittest.main()
