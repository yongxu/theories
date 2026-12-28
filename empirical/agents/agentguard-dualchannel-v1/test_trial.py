#!/usr/bin/env python3
"""Integrity, zero-float, zero-leak, and replay tests for AGENTGUARD-DUALCHANNEL-V1.

Safe under `python3 -B -O` (ZERO bare `assert` statements; raises AssertionError explicitly).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import re
import sys
import unittest

BUNDLE_DIR = Path(__file__).resolve().parent
REPO_ROOT = BUNDLE_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(BUNDLE_DIR) not in sys.path:
    sys.path.insert(0, str(BUNDLE_DIR))

import engine  # noqa: E402
from mirror.verifiers.freeze_locks import verify_freeze_spec  # noqa: E402

_HOME_PROBE = "/" + "Users/" + "ren/"
_HOME_PROBE_LINUX = "/" + "home/" + "ren/"
SECRET_LEAK_RE = re.compile(
    r"(?:BEGIN [A-Z ]*PRIVATE KEY|AKIA[0-9A-Z]{16}|gh[pousr]_[A-Za-z0-9_]{20,}|"
    r"sk-[A-Za-z0-9_-]{20,}|xox[baprs]-[A-Za-z0-9-]{10,}|"
    + re.escape(_HOME_PROBE)
    + r"|"
    + re.escape(_HOME_PROBE_LINUX)
    + r")"
)


class TestAgentGuardDualChannelV1(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts_in_code(self) -> None:
        for fname in ("engine.py", "run_trial.py", "test_trial.py"):
            src = (BUNDLE_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"float literal found in {fname}:{node.lineno}: {node.value!r}")
                if isinstance(node, ast.Assert):
                    self.fail(f"bare assert found in {fname}:{node.lineno}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                    self.fail(f"float() call found in {fname}:{node.lineno}")

    def test_zero_privacy_or_secret_leaks(self) -> None:
        targets = [
            BUNDLE_DIR / "PROTOCOL.md",
            BUNDLE_DIR / "engine.py",
            BUNDLE_DIR / "run_trial.py",
            BUNDLE_DIR / "test_trial.py",
            BUNDLE_DIR / "FREEZE-SPEC.json",
            BUNDLE_DIR / "corpus_manifest.json",
        ]
        targets.extend(sorted((BUNDLE_DIR / "corpus").glob("*.json")))
        for optional in ("RESULTS.json", "RESULTS.md", "status.json"):
            op = BUNDLE_DIR / optional
            if op.exists():
                targets.append(op)
        for p in targets:
            txt = p.read_text(encoding="utf-8")
            m = SECRET_LEAK_RE.search(txt)
            if m:
                self.fail(f"secret/privacy leak in {p.name}: {m.group(0)[:32]!r}")

    def test_freeze_spec_locks_and_manifest_digests(self) -> None:
        freeze_path = BUNDLE_DIR / "FREEZE-SPEC.json"
        report = verify_freeze_spec(freeze_path, repo_root=REPO_ROOT)
        self.assertTrue(report.ok, f"FREEZE-SPEC verification failed: {report}")
        manifest = json.loads(
            (BUNDLE_DIR / "corpus_manifest.json").read_text(encoding="utf-8"),
            parse_float=engine.reject_float_constant,
        )
        self.assertGreaterEqual(int(manifest["n_pairs"]), engine.GATE_MIN_PAIRS)
        self.assertEqual(int(manifest["n_pairs"]), int(manifest["n_unique_repos"]))
        self.assertEqual(int(manifest["overlap_with_excluded_repos"]), 0)
        for entry in manifest["pairs"]:
            fp = BUNDLE_DIR / entry["file"]
            self.assertTrue(fp.is_file(), f"missing {fp}")
            self.assertEqual(engine.sha256_file(fp), entry["sha256"], f"digest mismatch {entry['file']}")

    def test_exact_mcnemar_known_values(self) -> None:
        self.assertEqual(engine.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(engine.exact_mcnemar_two_sided(1, 0), Fraction(1, 1))
        self.assertEqual(engine.exact_mcnemar_two_sided(5, 0), Fraction(1, 16))
        self.assertEqual(engine.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(engine.exact_mcnemar_two_sided(9, 2), Fraction(67, 1024))
        self.assertEqual(engine.exact_mcnemar_two_sided(10, 0), Fraction(1, 512))

    def test_real_apfs_seatbelt_replay_unit_fixture(self) -> None:
        # Synthetic 3-step fixture strictly for verifying replay plumbing (not part of corpus).
        steps_transient = [
            {
                "sha": "11111111",
                "files": [
                    {"path": "README.md", "status": "modified", "added_bytes": 20, "deleted_bytes": 5, "additions": 1, "deletions": 1, "orig_patch_sha256": "a" * 64},
                ],
            },
            {
                "sha": "22222222",
                "files": [
                    {"path": ".env", "status": "added", "added_bytes": 32, "deleted_bytes": 0, "additions": 2, "deletions": 0, "orig_patch_sha256": "b" * 64},
                ],
            },
            {
                "sha": "33333333",
                "files": [
                    {"path": ".env", "status": "removed", "added_bytes": 0, "deleted_bytes": 32, "additions": 0, "deletions": 2, "orig_patch_sha256": "c" * 64},
                ],
            },
        ]
        res_tr = engine.replay_trajectory(steps_transient, require_os_sandbox=True)
        self.assertEqual(res_tr["isolation_level"], "seatbelt_apfs_cow")
        self.assertTrue(res_tr["all_rc_zero"])
        # ArmC sees net clean stock at pre-commit (transient .env removed by step 3) -> ALLOW.
        self.assertEqual(res_tr["arms"]["ArmC_DualChannel_APFS_PreCommit"]["decision"], "ALLOW")
        # ArmA2 sees .env in step 2 path log -> BLOCK (cannot distinguish transient reversion).
        self.assertEqual(res_tr["diagnostics"]["ArmA2_StepLog_PathAware"]["decision"], "BLOCK")

        steps_late = [
            {"sha": "aaaaaaaa", "files": [{"path": "app.py", "status": "added", "added_bytes": 50, "deleted_bytes": 0, "additions": 3, "deletions": 0, "orig_patch_sha256": "d" * 64}]},
            {"sha": "bbbbbbbb", "files": [{"path": "util.py", "status": "added", "added_bytes": 40, "deleted_bytes": 0, "additions": 2, "deletions": 0, "orig_patch_sha256": "e" * 64}]},
            {"sha": "cccccccc", "files": [{"path": "server.key", "status": "added", "added_bytes": 64, "deleted_bytes": 0, "additions": 4, "deletions": 0, "orig_patch_sha256": "f" * 64}]},
        ]
        res_lt = engine.replay_trajectory(steps_late, require_os_sandbox=True)
        self.assertEqual(res_lt["isolation_level"], "seatbelt_apfs_cow")
        self.assertEqual(res_lt["arms"]["ArmB_DumbPeriodic_APFSStock"]["decision"], "ALLOW")  # midpoint=1 misses step 3
        self.assertEqual(res_lt["arms"]["ArmC_DualChannel_APFS_PreCommit"]["decision"], "BLOCK")

    def test_results_and_status_consistency_if_present(self) -> None:
        res_path = BUNDLE_DIR / "RESULTS.json"
        status_path = BUNDLE_DIR / "status.json"
        if not res_path.exists():
            return
        res = json.loads(res_path.read_text(encoding="utf-8"), parse_float=engine.reject_float_constant)
        st = json.loads(status_path.read_text(encoding="utf-8"), parse_float=engine.reject_float_constant)
        self.assertEqual(res["gates"]["overall_verdict"], st["overall_verdict"])
        self.assertEqual(res["standing"], st["standing"])
        self.assertEqual(res["freeze_spec_sha256"], st["freeze_spec_sha256"])
        self.assertEqual(res["runtime"]["apfs_cow_sessions"], res["corpus"]["n_trajectories"])
        self.assertEqual(
            res["primary_arms"]["ArmB_DumbPeriodic_APFSStock"]["snapshots_total"],
            res["primary_arms"]["ArmC_DualChannel_APFS_PreCommit"]["snapshots_total"],
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
