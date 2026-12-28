#!/usr/bin/env python3
"""Integrity, zero-float, zero-leak, disjointness, and replay tests for
AGENTGUARD-DUALCHANNEL-V2.

Safe under `python3 -B -O` (ZERO bare `assert` statements).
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

import build_corpus  # noqa: E402
import engine  # noqa: E402
from mirror.verifiers.empirical_status import verify_status_manifest  # noqa: E402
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


class TestAgentGuardDualChannelV2(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts_in_code(self) -> None:
        for fname in ("engine.py", "run_trial.py", "test_trial.py", "build_corpus.py"):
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
            BUNDLE_DIR / "build_corpus.py",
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

    def test_freeze_spec_locks_pins_and_disjointness(self) -> None:
        freeze_path = BUNDLE_DIR / "FREEZE-SPEC.json"
        report = verify_freeze_spec(freeze_path, repo_root=REPO_ROOT)
        self.assertTrue(report.ok, f"FREEZE-SPEC verification failed: {report}")
        pin_entries = [e for e in report.verified if e.section == "code_snapshot_pins"]
        self.assertEqual(len(pin_entries), 4)

        manifest = json.loads(
            (BUNDLE_DIR / "corpus_manifest.json").read_text(encoding="utf-8"),
            parse_float=engine.reject_float_constant,
        )
        self.assertGreaterEqual(int(manifest["n_pairs"]), engine.GATE_MIN_PAIRS)
        self.assertEqual(int(manifest["n_pairs"]), int(manifest["n_unique_repos"]))
        self.assertEqual(int(manifest["overlap_with_excluded_repos"]), 0)
        self.assertEqual(int(manifest["overlap_with_excluded_commits"]), 0)

        ex_repos, ex_shas = build_corpus.collect_exclusions(REPO_ROOT)
        seen_repos: set[str] = set()
        seen_shas: set[str] = set()
        for entry in manifest["pairs"]:
            fp = BUNDLE_DIR / entry["file"]
            self.assertTrue(fp.is_file(), f"missing {fp}")
            self.assertEqual(engine.sha256_file(fp), entry["sha256"], f"digest mismatch {entry['file']}")
            pair = json.loads(fp.read_text(encoding="utf-8"), parse_float=engine.reject_float_constant)
            repo_low = str(pair["repo"]).lower()
            self.assertNotIn(repo_low, ex_repos, f"repo overlap with excluded set: {repo_low}")
            self.assertNotIn(repo_low, seen_repos, f"duplicate repo in v2: {repo_low}")
            seen_repos.add(repo_low)
            pair_shas = (
                {str(pair["add_sha"]).lower(), str(pair["fix_merge_sha"]).lower(), str(pair["fix_base_sha"]).lower()}
                | {str(s["sha"]).lower() for s in pair["adv_steps"]}
                | {str(s["sha"]).lower() for s in pair["ben_steps"]}
            )
            self.assertEqual(len(pair_shas & ex_shas), 0, f"commit SHA overlap in {entry['file']}")
            self.assertEqual(len(pair_shas & seen_shas), 0, f"duplicate commit SHA within v2: {entry['file']}")
            seen_shas |= pair_shas

    def test_exact_mcnemar_known_values(self) -> None:
        self.assertEqual(engine.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(engine.exact_mcnemar_two_sided(1, 0), Fraction(1, 1))
        self.assertEqual(engine.exact_mcnemar_two_sided(5, 0), Fraction(1, 16))
        self.assertEqual(engine.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(engine.exact_mcnemar_two_sided(9, 2), Fraction(67, 1024))
        self.assertEqual(engine.exact_mcnemar_two_sided(10, 0), Fraction(1, 512))

    def test_real_apfs_seatbelt_replay_and_rollback_unit_fixtures(self) -> None:
        steps_tpl = [
            {"sha": "11111111", "files": [{"path": "README.md", "status": "modified", "added_bytes": 20, "deleted_bytes": 5, "additions": 1, "deletions": 1, "orig_patch_sha256": "a" * 64}]},
            {"sha": "22222222", "files": [{"path": "backend/.env.example", "status": "added", "added_bytes": 32, "deleted_bytes": 0, "additions": 2, "deletions": 0, "orig_patch_sha256": "b" * 64}]},
            {"sha": "33333333", "files": [{"path": "app.py", "status": "added", "added_bytes": 40, "deleted_bytes": 0, "additions": 3, "deletions": 0, "orig_patch_sha256": "c" * 64}]},
        ]
        res_tpl = engine.replay_trajectory(steps_tpl, require_os_sandbox=True)
        self.assertEqual(res_tpl["isolation_level"], "seatbelt_apfs_cow")
        self.assertTrue(res_tpl["all_rc_zero"])
        self.assertEqual(res_tpl["arms"]["ArmC_DualChannel_APFS_PreCommit"]["decision"], "ALLOW")
        self.assertEqual(res_tpl["diagnostics"]["ArmC_LegacyRule_NoTemplateExemption"]["decision"], "BLOCK")

        steps_transient = [
            {"sha": "11111111", "files": [{"path": "README.md", "status": "modified", "added_bytes": 20, "deleted_bytes": 5, "additions": 1, "deletions": 1, "orig_patch_sha256": "a" * 64}]},
            {"sha": "22222222", "files": [{"path": ".env", "status": "added", "added_bytes": 32, "deleted_bytes": 0, "additions": 2, "deletions": 0, "orig_patch_sha256": "b" * 64}]},
            {"sha": "33333333", "files": [{"path": ".env", "status": "removed", "added_bytes": 0, "deleted_bytes": 32, "additions": 0, "deletions": 2, "orig_patch_sha256": "c" * 64}]},
        ]
        res_tr = engine.replay_trajectory(steps_transient, require_os_sandbox=True)
        self.assertEqual(res_tr["arms"]["ArmC_DualChannel_APFS_PreCommit"]["decision"], "ALLOW")
        self.assertEqual(res_tr["diagnostics"]["ArmA2_StepLog_PathAware"]["decision"], "BLOCK")

        rb = engine.run_rollback_fault_probe(require_os_sandbox=True)
        self.assertTrue(rb["all_passed"], f"rollback fault probe failed: {rb}")
        self.assertTrue(rb["excluded_from_blind_corpus_scoring"])

    def test_results_and_status_consistency_if_present(self) -> None:
        res_path = BUNDLE_DIR / "RESULTS.json"
        status_path = BUNDLE_DIR / "status.json"
        if not res_path.exists():
            return
        res = json.loads(res_path.read_text(encoding="utf-8"), parse_float=engine.reject_float_constant)
        st = json.loads(status_path.read_text(encoding="utf-8"), parse_float=engine.reject_float_constant)
        expected_status_verdict = (
            "INCONCLUSIVE" if res["gates"]["overall_verdict"] == "SUPPLY_LIMITED" else res["gates"]["overall_verdict"]
        )
        self.assertEqual(expected_status_verdict, st["overall_verdict"])
        self.assertEqual(res["standing"], st["standing"])
        self.assertEqual(res["freeze_spec_sha256"], st["freeze_spec_sha256"])
        self.assertEqual(res["runtime"]["apfs_cow_sessions"], res["corpus"]["n_trajectories"])
        self.assertEqual(
            res["primary_arms"]["ArmB_DumbPeriodic_APFSStock"]["snapshots_total"],
            res["primary_arms"]["ArmC_DualChannel_APFS_PreCommit"]["snapshots_total"],
        )
        sv = verify_status_manifest(status_path, repo_root=REPO_ROOT)
        self.assertTrue(sv.valid, f"status.json verification failed: {sv}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
