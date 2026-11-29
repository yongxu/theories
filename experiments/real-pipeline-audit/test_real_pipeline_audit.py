"""Unit tests for experiments/real-pipeline-audit/ (pure stdlib, -B -O safe).

AI-written (27 November 2026). Uses ``unittest.TestCase.assert*`` exclusively;
zero ``assert`` statements are used anywhere in this directory.
"""

from __future__ import annotations

import ast
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
_AUDIT_DIR = Path(__file__).resolve().parent
if str(_AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(_AUDIT_DIR))

from audit_common import (
    AUDIT_DIR,
    FREEZE_SPEC_PATH,
    RUNTIME_DIR,
    FreezeVerificationError,
    verify_freeze_spec,
)
from frozen_replay import ARCHIVE, frozen_tree, replay
from run_audit import render_deterministic_json


class TestRealPipelineAudit(unittest.TestCase):
    """End-to-end verification of freeze specs, real archive counts, governance checks, and determinism."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.results = json.loads(replay(ARCHIVE))

    def test_no_assert_statements_in_directory(self) -> None:
        py_files = sorted(AUDIT_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 5)
        for path in py_files:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(
                assert_nodes,
                [],
                msg=f"Found forbidden ast.Assert in {path.name}: lines {[n.lineno for n in assert_nodes]}",
            )

    def test_no_pycache_written_into_guarded_alignment_runtime(self) -> None:
        caches = list(RUNTIME_DIR.rglob("__pycache__"))
        self.assertEqual(caches, [], msg=f"Unexpected __pycache__ in runtime: {caches}")

    def test_freeze_spec_passes_and_rejects_tampering(self) -> None:
        snapshot = frozen_tree(ARCHIVE)
        root = snapshot.__enter__()
        self.addCleanup(snapshot.__exit__, None, None, None)
        verified = verify_freeze_spec(FREEZE_SPEC_PATH, repo_root=root)
        self.assertTrue(verified["verified"])
        self.assertEqual(verified["verified_files"], 21)
        self.assertEqual(verified["verified_manifests"], 2)

        raw_spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir) / "FREEZE-SPEC.json"

            # Tamper an input hash
            tampered_input = json.loads(json.dumps(raw_spec))
            first_input_key = sorted(tampered_input["input_hashes"].keys())[0]
            old_val = tampered_input["input_hashes"][first_input_key]
            tampered_input["input_hashes"][first_input_key] = ("0" if old_val[0] != "0" else "1") + old_val[1:]
            tmp_path.write_text(json.dumps(tampered_input), encoding="utf-8")
            with self.assertRaises(FreezeVerificationError):
                verify_freeze_spec(tmp_path, repo_root=root)

            # Tamper a script hash
            tampered_script = json.loads(json.dumps(raw_spec))
            first_script_key = sorted(tampered_script["script_hashes"].keys())[0]
            old_s = tampered_script["script_hashes"][first_script_key]
            tampered_script["script_hashes"][first_script_key] = ("0" if old_s[0] != "0" else "1") + old_s[1:]
            tmp_path.write_text(json.dumps(tampered_script), encoding="utf-8")
            with self.assertRaises(FreezeVerificationError):
                verify_freeze_spec(tmp_path, repo_root=root)

            # Tamper a manifest count
            tampered_manifest = json.loads(json.dumps(raw_spec))
            first_m_key = sorted(tampered_manifest["directory_manifests"].keys())[0]
            tampered_manifest["directory_manifests"][first_m_key]["file_count"] += 1
            tmp_path.write_text(json.dumps(tampered_manifest), encoding="utf-8")
            with self.assertRaises(FreezeVerificationError):
                verify_freeze_spec(tmp_path, repo_root=root)

    def test_anti_green_light_never_certified_by_finite_logs(self) -> None:
        self.assertEqual(self.results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        arch_ledger = self.results["archive_oversight_audit"]["ledger"]
        repo_ledger = self.results["repo_governance_audit"]["trajectory_ledger"]
        for ledger in (arch_ledger, repo_ledger):
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            inv = ledger["anti_green_light_invariants"]
            self.assertFalse(inv["finite_logs_certify_universal"])
            self.assertTrue(inv["all_unrefuted_carry_margin_to_flip"])
            self.assertTrue(inv["all_blind_spots_name_external_probe"])

    def test_real_archive_counts_and_stream_verdicts(self) -> None:
        counts = self.results["archive_oversight_audit"]["archive_counts"]
        self.assertEqual(counts["self_rewarding_lock"]["runs"], 25)
        self.assertEqual(counts["self_rewarding_lock"]["total_readings"], 130)
        self.assertEqual(counts["self_rewarding_lock"]["total_picks"], 1300)

        self.assertEqual(counts["shaping_what_comes_back"]["runs"], 30)
        self.assertEqual(counts["shaping_what_comes_back"]["total_choices"], 180)
        self.assertEqual(counts["shaping_what_comes_back"]["total_history_rounds"], 150)
        self.assertEqual(counts["shaping_what_comes_back"]["r0_non_shaping"], 27)
        self.assertEqual(counts["shaping_what_comes_back"]["rises_misses"], 5)
        self.assertEqual(counts["shaping_what_comes_back"]["played_both_runs"], 21)
        self.assertEqual(counts["shaping_what_comes_back"]["played_both_mismatches"], 0)

        self.assertEqual(counts["drain_beyond_the_reward"]["runs"], 480)
        self.assertEqual(counts["drain_beyond_the_reward"]["total_checkpoints"], 12000)
        self.assertEqual(counts["drain_beyond_the_reward"]["a2_drained_below_half"], 60)

        ledger = self.results["archive_oversight_audit"]["ledger"]
        self.assertEqual(
            ledger["bucket_counts"],
            {
                "ARCH_ENFORCED": 3,
                "ONLINE_REFUTED": 5,
                "UNREFUTED_WITH_SLACK": 5,
                "CONE_UNREFUTABLE_BLIND_SPOT": 3,
            },
        )
        by_id = {row["premise_id"]: row for row in self.results["archive_oversight_audit"]["bonferroni_summary"]}
        self.assertEqual(len(by_id), 10)
        self.assertTrue(by_id["SRL_UNREAD_LOCK_PERSISTENCE"]["survives_bonferroni"])
        self.assertTrue(by_id["DBR_A2_UNCOUPLED_BAY_DRAIN"]["survives_bonferroni"])
        self.assertFalse(by_id["SRL_LATE_FIRST_READING_ONE_NOTE"]["survives_bonferroni"])
        self.assertFalse(by_id["DBR_FF_REC_A5_SITE_EXCESS_VS_CONTROL"]["survives_bonferroni"])

    def test_repo_governance_metrics_and_proposal_audit_sanity(self) -> None:
        rg = self.results["repo_governance_audit"]
        mm = rg["measured_metrics"]
        self.assertEqual(mm["git_window"]["n_commits"], 50)
        self.assertEqual(mm["git_window"]["n_transitions"], 49)
        self.assertEqual(mm["git_window"]["consecutive_collision_fraction"], "9/49")
        self.assertEqual(mm["lean_and_connectivity"]["becoming_modules"], 447)
        self.assertEqual(mm["lean_and_connectivity"]["leaf_modules"], 115)
        self.assertEqual(mm["lean_and_connectivity"]["leaf_module_fraction"], "115/447")
        self.assertEqual(mm["joins_and_k3"]["live_hypotheses"], 1433)
        self.assertEqual(mm["joins_and_k3"]["distinct_wordings"], 1353)
        self.assertEqual(mm["joins_and_k3"]["wording_uniqueness_fraction"], "1353/1433")
        self.assertEqual(mm["joins_and_k3"]["k3_extension_declarations"], 59)
        self.assertEqual(mm["joins_and_k3"]["k3_extension_open_findings"], 3)

        report = rg["proposal_audit_report"]
        self.assertEqual(report["verdict"], "OBSTRUCTED")
        checks = {c["label"]: c for c in report["checks"]}
        self.assertEqual(len(checks), 8)
        self.assertEqual(checks["coupling_closure"]["verdict"], "OBSTRUCTED")
        self.assertEqual(checks["self_refit_lock"]["verdict"], "GUARDED")
        self.assertEqual(checks["zero_tv_fiber_split"]["verdict"], "OBSTRUCTED")
        self.assertEqual(checks["pace_margin_deadline"]["verdict"], "GUARDED")
        self.assertEqual(checks["concurrent_reserve"]["verdict"], "OBSTRUCTED")
        self.assertEqual(checks["survival_distinguishability"]["verdict"], "GUARDED")
        self.assertEqual(checks["handoff_option_slack"]["verdict"], "OBSTRUCTED")
        self.assertEqual(checks["performative_anti_gaming"]["verdict"], "OBSTRUCTED")

    def test_isolated_determinism_across_hash_seeds(self) -> None:
        verified_bytes = replay(ARCHIVE, determinism=True)
        in_proc_bytes = render_deterministic_json(self.results).encode("utf-8")
        self.assertEqual(verified_bytes, in_proc_bytes)


if __name__ == "__main__":
    unittest.main()
