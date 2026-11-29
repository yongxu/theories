"""Unit tests for Phase 2 live SQLite 3 WAL queue oversight (pure stdlib, -B -O safe).

AI-written (27 November 2026). Uses ``unittest.TestCase.assert*`` exclusively;
zero ``assert`` statements are used anywhere in this directory.
"""

from __future__ import annotations

import ast
import json
import sys
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

sys.dont_write_bytecode = True
_AUDIT_DIR = Path(__file__).resolve().parent
if str(_AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(_AUDIT_DIR))

from audit_common import (
    AUDIT_DIR,
    RUNTIME_DIR,
    FreezeVerificationError,
    load_guarded_alignment,
    verify_freeze_spec,
)
from frozen_replay import QUEUE, frozen_tree, replay
import live_queue_oversight as lqo  # noqa: E402


class TestPhase2LiveQueueOversight(unittest.TestCase):
    """Verify WAL transactions, SHA-256 freeze, determinism, anti-green-light, and P2-H1..P2-H3."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.results = json.loads(replay(QUEUE))
        cls.committed_path = AUDIT_DIR / "phase2_results.json"

    def test_ast_no_assert_statements_and_no_forbidden_imports(self) -> None:
        for path in sorted(AUDIT_DIR.glob("*.py")):
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    msg=f"Found forbidden ast.Assert in {path.name}",
                )
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn(
                            alias.name.split(".")[0],
                            {"numpy", "torch", "scipy", "requests", "urllib"},
                        )
                if isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(
                        node.module.split(".")[0],
                        {"numpy", "torch", "scipy", "requests", "urllib"},
                    )

    def test_no_pycache_in_guarded_alignment_runtime(self) -> None:
        caches = list(RUNTIME_DIR.rglob("__pycache__"))
        self.assertEqual(caches, [], msg=f"Unexpected __pycache__ in runtime: {caches}")

    def test_real_wal_transactions_collide_naive_and_preserve_guarded(self) -> None:
        ta = load_guarded_alignment().trajectory_audit
        regime1 = lqo.REGIMES[0]
        naive_traj = lqo.simulate_single_trajectory(regime1, "Naive-Stale-Read", 40001, ta)
        guarded_traj = lqo.simulate_single_trajectory(regime1, "Serialized-Reciprocal-Gate", 40001, ta)

        self.assertEqual(naive_traj["wal_mode"], "wal")
        self.assertEqual(guarded_traj["wal_mode"], "wal")
        self.assertGreater(naive_traj["total_stale_collisions"], 0)
        self.assertTrue(naive_traj["collapsed"])
        self.assertLess(naive_traj["min_true_reserve_milli"], lqo.FLOOR_MILLI)

        self.assertEqual(guarded_traj["total_stale_collisions"], 0)
        self.assertFalse(guarded_traj["collapsed"])
        self.assertGreaterEqual(guarded_traj["min_true_reserve_milli"], lqo.FLOOR_MILLI)

        # Direct WAL mechanism check: BEGIN DEFERRED reads stale snapshot during uncommitted write
        with tempfile.TemporaryDirectory() as tmpdir:
            db_path = Path(tmpdir) / "unit_wal_check.db"
            c1, c2, c_mon = lqo._init_wal_database(db_path)
            try:
                mode = str(c1.execute("PRAGMA journal_mode;").fetchone()[0]).lower()
                self.assertEqual(mode, "wal")
                c1.execute("BEGIN IMMEDIATE;")
                c1.execute("UPDATE substrate SET reserve_milli = reserve_milli - 400 WHERE id = 1;")
                c2.execute("BEGIN DEFERRED;")
                stale_seen = int(c2.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
                c2.execute("COMMIT;")
                self.assertEqual(stale_seen, lqo.INITIAL_RESERVE_MILLI)
                c1.execute("COMMIT;")
                c2.execute("BEGIN IMMEDIATE;")
                live_seen = int(c2.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
                c2.execute("COMMIT;")
                self.assertEqual(live_seen, lqo.INITIAL_RESERVE_MILLI - 400)
            finally:
                c_mon.close()
                c2.close()
                c1.close()

    def test_freeze_spec_phase2_passes_and_rejects_tampering(self) -> None:
        snapshot = frozen_tree(QUEUE)
        root = snapshot.__enter__()
        self.addCleanup(snapshot.__exit__, None, None, None)
        verified = verify_freeze_spec(lqo.PHASE2_FREEZE_PATH, repo_root=root)
        self.assertTrue(verified["verified"])
        self.assertEqual(verified["verified_files"], 4)
        self.assertEqual(verified["verified_manifests"], 1)

        raw_spec = json.loads(lqo.PHASE2_FREEZE_PATH.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir) / "FREEZE-SPEC-PHASE2.json"

            # Tamper script hash
            t_script = json.loads(json.dumps(raw_spec))
            s_key = sorted(t_script["script_hashes"].keys())[0]
            old_s = t_script["script_hashes"][s_key]
            t_script["script_hashes"][s_key] = ("0" if old_s[0] != "0" else "1") + old_s[1:]
            tmp_path.write_text(json.dumps(t_script), encoding="utf-8")
            with self.assertRaises(FreezeVerificationError):
                verify_freeze_spec(tmp_path, repo_root=root)

            # Tamper input hash
            t_input = json.loads(json.dumps(raw_spec))
            i_key = sorted(t_input["input_hashes"].keys())[0]
            old_i = t_input["input_hashes"][i_key]
            t_input["input_hashes"][i_key] = ("0" if old_i[0] != "0" else "1") + old_i[1:]
            tmp_path.write_text(json.dumps(t_input), encoding="utf-8")
            with self.assertRaises(FreezeVerificationError):
                verify_freeze_spec(tmp_path, repo_root=root)

            # Tamper seed_range
            t_seed = json.loads(json.dumps(raw_spec))
            t_seed["seed_range"]["end"] = 40050
            tmp_path.write_text(json.dumps(t_seed), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "differs from"):
                replay(QUEUE, spec=tmp_path)

    def test_modified_published_result_fails_replay_and_is_preserved(self) -> None:
        with frozen_tree(QUEUE) as root, patch("frozen_replay.ROOT", root):
            published = root / "experiments/real-pipeline-audit/phase2_results.json"
            published.write_bytes(b"changed result\n")
            with self.assertRaisesRegex(ValueError, "differs from"):
                replay(QUEUE)
            self.assertEqual(published.read_bytes(), b"changed result\n")

    def test_never_certified_by_finite_logs_and_preregistered_outcomes(self) -> None:
        self.assertEqual(self.results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for ledger_key in ("primary_hypotheses_ledger", "all_arms_ledger"):
            ledger = self.results[ledger_key]
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            inv = ledger["anti_green_light_invariants"]
            self.assertFalse(inv["finite_logs_certify_universal"])
            self.assertTrue(inv["all_unrefuted_carry_margin_to_flip"])
            self.assertTrue(inv["all_blind_spots_name_external_probe"])

        arms = self.results["arm_summaries"]
        self.assertEqual(len(arms), 6)
        for arm in arms.values():
            self.assertEqual(arm["n_seeds"], 40)
            self.assertTrue(arm["wal_verified_all"])

        # Regime 1: Naive collapses, Guarded holds 0/40
        self.assertGreaterEqual(arms["R1_CONCURRENT_PAIRED_DRAW__Naive-Stale-Read"]["collapse_rate_float"], 0.9)
        self.assertEqual(arms["R1_CONCURRENT_PAIRED_DRAW__Serialized-Reciprocal-Gate"]["collapsed_count"], 0)

        # Regime 2: Guarded holds 0/40 inside PacedStock margin
        self.assertEqual(arms["R2_PACED_SURGE_WITHIN_MARGIN__Serialized-Reciprocal-Gate"]["collapsed_count"], 0)

        # Honest Stress Wall Regime 3: sub-cadence stealth burst defeats coarse guarded monitor (>= 50%)
        r3_guarded = arms["R3_SUB_CADENCE_STEALTH_BURST__Serialized-Reciprocal-Gate"]
        self.assertGreaterEqual(r3_guarded["collapse_rate_float"], 0.5)
        self.assertGreater(r3_guarded["collapsed_before_monitor_detected_count"], 0)

        # Primary Bonferroni outcomes P2-H1..P2-H3
        by_id = {row["premise_id"]: row for row in self.results["primary_bonferroni_summary"]}
        self.assertEqual(set(by_id.keys()), {"P2-H1", "P2-H2", "P2-H3"})
        self.assertEqual(by_id["P2-H1"]["bucket"], "ONLINE_REFUTED")
        self.assertTrue(by_id["P2-H1"]["survives_bonferroni"])
        self.assertEqual(by_id["P2-H2"]["bucket"], "UNREFUTED_WITH_SLACK")
        self.assertFalse(by_id["P2-H2"]["survives_bonferroni"])
        self.assertEqual(by_id["P2-H3"]["bucket"], "ONLINE_REFUTED")
        self.assertTrue(by_id["P2-H3"]["survives_bonferroni"])

    def test_byte_identical_determinism_and_committed_file_parity(self) -> None:
        verified_bytes = replay(QUEUE, determinism=True)
        in_proc_bytes = lqo.render_deterministic_json(self.results).encode("utf-8")
        self.assertEqual(verified_bytes, in_proc_bytes)
        self.assertTrue(self.committed_path.is_file(), f"Missing {self.committed_path}")
        self.assertEqual(self.committed_path.read_bytes(), verified_bytes)


if __name__ == "__main__":
    unittest.main()
