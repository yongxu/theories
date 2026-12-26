"""Contract tests locking the 6 SHA-256 frozen files and REPLAY-INDEX.json.

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import hashlib
import importlib.util
import pathlib
import subprocess
import unittest

import mirror  # noqa: F401
from mirror.contracts import loads_strict_json
from mirror.freeze_locks import audit_freeze_specs_no_live_code, verify_freeze_spec


def _resolve_live_or_alias_path(rel_path: str) -> pathlib.Path:
    direct = REPO_ROOT / rel_path
    if direct.is_file():
        return direct
    if rel_path.startswith("mirror/") and rel_path.endswith(".py"):
        mod_name = "mirror." + rel_path[len("mirror/") : -3].replace("/", ".")
        spec = importlib.util.find_spec(mod_name)
        if spec is not None and spec.origin is not None:
            return pathlib.Path(spec.origin)
    return direct

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
REPLAY_INDEX_PATH = REPO_ROOT / "empirical" / "mirror" / "REPLAY-INDEX.json"

FROZEN_FILES = (
    "mirror/mirror_core.py",
    "mirror/action_gate.py",
    "mirror/second_checker.py",
    "mirror/empirical_receipt_verifier.py",
    "mirror/boundary_gate.py",
    "mirror/empirical_status.py",
)

EXPECTED_BENCHMARK_IDS = (
    "MIR-RRI-1",
    "MIR-RRI-2",
    "MIR-RRI-3",
    "MIR-RRI-4",
    "MIR-RRI-5",
)

FREEZE_SPECS = (
    "empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json",
    "empirical/mirror/real-repo-incidents-v3/FREEZE-SPEC.json",
    "empirical/mirror/empirical-receipt-audit-v1/FREEZE-SPEC.json",
    "empirical/mirror/boundary-gate-v5/FREEZE-SPEC.json",
)


def _sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _sha256_git_blob(rev: str, rel_path: str) -> str:
    blob = subprocess.check_output(
        ["git", "-c", "core.fsmonitor=false", "show", f"{rev}:{rel_path}"],
        cwd=REPO_ROOT,
    )
    return hashlib.sha256(blob).hexdigest()


def _resolve_spec_entry(spec_dir: pathlib.Path, spec: dict[str, object], key: str) -> pathlib.Path:
    if key == "corpus" and isinstance(spec.get("corpus_name"), str):
        return spec_dir / str(spec["corpus_name"])
    if key.startswith("mirror/") or key.startswith("empirical/"):
        return REPO_ROOT / key
    return spec_dir / key


class TestFrozenReplayContract(unittest.TestCase):
    def test_six_frozen_files_match_all_locking_freeze_specs_via_git_snapshot_pins(self) -> None:
        observed_locks: set[str] = set()
        self.assertEqual(audit_freeze_specs_no_live_code(REPO_ROOT), [])
        for spec_rel in FREEZE_SPECS:
            spec_path = REPO_ROOT / spec_rel
            self.assertTrue(spec_path.is_file(), f"missing freeze spec: {spec_rel}")
            rep = verify_freeze_spec(spec_path, REPO_ROOT)
            self.assertTrue(rep.ok, f"freeze verification failed on {spec_rel}: {rep.to_dict()}")
            spec = loads_strict_json(spec_path.read_text(encoding="utf-8"))
            pins = spec.get("code_snapshot_pins")
            self.assertIsInstance(pins, dict, f"missing code_snapshot_pins in {spec_rel}")
            git_commit = pins.get("git_commit")
            self.assertIsInstance(git_commit, str)
            pin_files = pins.get("files")
            self.assertIsInstance(pin_files, dict)
            for rel_target, expected_digest in pin_files.items():
                actual_digest = _sha256_git_blob(git_commit, rel_target)
                with self.subTest(spec=spec_rel, target=rel_target, commit=git_commit):
                    self.assertEqual(actual_digest, expected_digest)
                if rel_target in FROZEN_FILES:
                    observed_locks.add(rel_target)

        self.assertEqual(sorted(observed_locks), sorted(FROZEN_FILES))

    def test_replay_index_schema_and_referenced_paths(self) -> None:
        self.assertTrue(REPLAY_INDEX_PATH.is_file(), "missing REPLAY-INDEX.json")
        index = loads_strict_json(REPLAY_INDEX_PATH.read_text(encoding="utf-8"))
        self.assertEqual(index.get("schema"), "mirror-replay-index/v1")
        self.assertEqual(index.get("read_only"), True)
        self.assertEqual(index.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")

        frozen_runtime = index.get("frozen_runtime_files_sha256")
        frozen_runtime_commit = index.get("frozen_runtime_git_commit")
        self.assertIsInstance(frozen_runtime, dict)
        self.assertIsInstance(frozen_runtime_commit, str)
        self.assertEqual(sorted(frozen_runtime.keys()), sorted(FROZEN_FILES))
        for rel_path, expected_digest in frozen_runtime.items():
            fpath = _resolve_live_or_alias_path(rel_path)
            self.assertTrue(fpath.is_file(), f"missing frozen file: {rel_path}")
            self.assertEqual(_sha256_git_blob(frozen_runtime_commit, rel_path), expected_digest)

        benchmarks = index.get("benchmarks")
        self.assertIsInstance(benchmarks, list)
        ids = tuple(entry.get("benchmark_id") for entry in benchmarks)
        self.assertEqual(ids, EXPECTED_BENCHMARK_IDS)

        required_fields = (
            "benchmark_id",
            "directory",
            "freeze_spec_path",
            "freeze_spec_sha256",
            "status_manifest_path",
            "overall_verdict",
            "standing",
            "git_commits",
            "locked_runtime_source_files",
            "unlocked_runtime_dependencies",
            "evidence_snapshots",
            "stored_reports",
            "known_replay_limitations",
        )
        for entry in benchmarks:
            bid = entry.get("benchmark_id")
            with self.subTest(benchmark_id=bid):
                for field in required_fields:
                    self.assertIn(field, entry)
                self.assertTrue((REPO_ROOT / entry["directory"]).is_dir())
                freeze_path = REPO_ROOT / entry["freeze_spec_path"]
                self.assertTrue(freeze_path.is_file())
                self.assertEqual(_sha256_file(freeze_path), entry["freeze_spec_sha256"])
                status_path = REPO_ROOT / entry["status_manifest_path"]
                self.assertTrue(status_path.is_file())
                status_obj = loads_strict_json(status_path.read_text(encoding="utf-8"))
                self.assertEqual(status_obj.get("overall_verdict"), entry["overall_verdict"])
                self.assertEqual(status_obj.get("standing"), entry["standing"])

                self.assertIsInstance(entry["git_commits"], dict)
                self.assertTrue(entry["git_commits"])
                for rel_file in entry["locked_runtime_source_files"]:
                    self.assertTrue(_resolve_live_or_alias_path(rel_file).is_file(), rel_file)
                baseline_head = index["baseline_head"]
                for dep in entry["unlocked_runtime_dependencies"]:
                    dep_path = _resolve_live_or_alias_path(dep["path"])
                    self.assertTrue(dep_path.is_file(), dep["path"])
                    self.assertIn("baseline_sha256", dep, dep["path"])
                    self.assertNotIn("sha256", dep, dep["path"])
                    self.assertEqual(
                        _sha256_git_blob(baseline_head, dep["path"]),
                        dep["baseline_sha256"],
                    )
                for snap in entry["evidence_snapshots"]:
                    snap_path = REPO_ROOT / snap["path"]
                    self.assertTrue(snap_path.is_file(), snap["path"])
                    self.assertEqual(_sha256_file(snap_path), snap["sha256"])
                self.assertTrue(entry["stored_reports"])
                for rep in entry["stored_reports"]:
                    rep_path = REPO_ROOT / rep["path"]
                    self.assertTrue(rep_path.is_file(), rep["path"])
                    self.assertEqual(_sha256_file(rep_path), rep["sha256"])
                self.assertIsInstance(entry["known_replay_limitations"], list)
                self.assertTrue(entry["known_replay_limitations"])

        # Confirm key honest replay limitations are recorded.
        by_id = {entry["benchmark_id"]: entry for entry in benchmarks}
        self.assertEqual(by_id["MIR-RRI-1"]["locked_runtime_source_files"], [])
        rri5_unlocked = {d["path"] for d in by_id["MIR-RRI-5"]["unlocked_runtime_dependencies"]}
        self.assertIn("mirror/_shengsheng_vortex.py", rri5_unlocked)
        self.assertIn("empirical/agents/q14-open-probe-v1/status.json", rri5_unlocked)


if __name__ == "__main__":
    unittest.main()
