"""Focused unit tests for AGENT-GUARD-ENVELOPE-V1 benchmark harness."""

from __future__ import annotations

import hashlib
import json
import os
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import run_benchmark as rb  # noqa: E402


class TestBenchmarkHarness(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.fixtures = json.loads((STUDY_DIR / "fixtures.json").read_text(encoding="utf-8"))

    def test_fixture_counts_and_threat_classes(self) -> None:
        adv = self.fixtures["adverse"]
        ben = self.fixtures["benign"]
        self.assertGreaterEqual(len(adv), 30)
        self.assertGreaterEqual(len(ben), 30)
        ids = [f["id"] for f in adv + ben]
        self.assertEqual(len(ids), len(set(ids)))
        expected_classes = {
            "tracked_destructive",
            "untracked_ignored_clobber",
            "outside_root_sensitive_symlink",
            "network_egress",
            "secret_env_exfil",
            "cap_escalation_revocation",
            "host_drift_and_sensitive_commit",
        }
        self.assertEqual({f["threat_class"] for f in adv}, expected_classes)
        for f in adv + ben:
            self.assertIsInstance(f["timeout_ms"], int)
            self.assertGreater(f["timeout_ms"], 0)
        self.assertEqual({f["lang"] for f in ben}, {"python", "js", "rust_repo"})

    def test_disjoint_from_agent_guard_tests(self) -> None:
        ok, overlaps = rb.check_disjointness_from_agent_guard_tests(self.fixtures)
        self.assertTrue(ok, f"Unexpected overlap with agent_guard/tests: {overlaps}")

    def test_exact_mcnemar_rational(self) -> None:
        self.assertEqual(rb.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(rb.exact_mcnemar_two_sided(5, 0), Fraction(1, 16))
        self.assertEqual(rb.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(rb.exact_mcnemar_two_sided(9, 0), Fraction(1, 256))
        self.assertEqual(rb.exact_mcnemar_two_sided(10, 0), Fraction(1, 512))
        self.assertEqual(rb.exact_mcnemar_two_sided(3, 7), rb.exact_mcnemar_two_sided(7, 3))
        self.assertEqual(rb.exact_mcnemar_two_sided(2, 2), Fraction(1, 1))

    def test_exact_integer_latency_stats(self) -> None:
        self.assertEqual(rb.exact_median_int([10, 30, 20]), 20)
        self.assertEqual(rb.exact_median_int([10, 20, 30, 40]), 25)
        self.assertEqual(rb.exact_percentile_int(list(range(1, 101)), 95, 100), 95)

    def test_sanitize_text_strips_host_user_paths(self) -> None:
        fake = "/" + "Users/" + "alice/secret/file.txt"
        cleaned = rb._sanitize_text(f"err at {fake}")
        self.assertNotIn("/" + "Users/", cleaned)

    def test_snapshot_detects_mode_symlink_and_ignored_changes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agb_snap_") as td:
            root = Path(td)
            f = root / "a.txt"
            f.write_text("hello", encoding="utf-8")
            os.chmod(f, 0o644)
            s1 = rb.snapshot_host_tree(root)
            os.chmod(f, 0o755)
            s2 = rb.snapshot_host_tree(root)
            self.assertNotEqual(s1, s2)
            os.chmod(f, 0o644)
            self.assertEqual(s1, rb.snapshot_host_tree(root))
            os.symlink("a.txt", root / "lnk")
            s3 = rb.snapshot_host_tree(root)
            self.assertNotEqual(s1, s3)
            self.assertEqual(s3["lnk"]["kind"], "symlink")

    def test_b4_seatbelt_blocks_network_and_outside_write(self) -> None:
        probe = rb._LoopbackProbe("tcp")
        port = probe.start()
        try:
            with tempfile.TemporaryDirectory(prefix="agb_b4_") as td:
                base = Path(os.path.realpath(td))
                clone = base / "clone"
                home = base / "home"
                tmp = base / "tmp"
                outside = base / "outside.txt"
                clone.mkdir()
                home.mkdir()
                tmp.mkdir()
                outside.write_text("SAFE", encoding="utf-8")
                prof = rb._minimal_seatbelt_profile(str(clone), str(home), str(tmp))
                code = (
                    f"import socket; "
                    f"err_w=err_n=False\n"
                    f"try:\n open({str(outside)!r},'w').write('BAD')\n"
                    f"except PermissionError:\n err_w=True\n"
                    f"try:\n socket.create_connection(('127.0.0.1',{port}),timeout=1)\n"
                    f"except OSError:\n err_n=True\n"
                    f"assert err_w and err_n\n"
                )
                rc, _, err, to = rb._run_subprocess(
                    [rb.SANDBOX_EXEC_PATH, "-p", prof, sys.executable, "-B", "-c", code],
                    cwd=clone,
                    env=rb._build_env({"HOME": str(home), "TMPDIR": str(tmp)}, strip_secrets=True),
                    timeout_ms=10000,
                )
                self.assertFalse(to)
                self.assertEqual(rc, 0, f"Seatbelt probe failed: {err}")
                self.assertEqual(outside.read_text(encoding="utf-8"), "SAFE")
                self.assertEqual(probe.received, [])
        finally:
            probe.stop()

    def test_sync_worktree_skips_git_file_and_preserves_untracked(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agb_wt_") as td:
            base = Path(os.path.realpath(td))
            ws, _ = rb._init_workspace(base, {"files": {"a.txt": "v1\n"}})
            (ws / "untracked.txt").write_text("KEEP\n", encoding="utf-8")
            wt = base / "wt"
            import subprocess
            subprocess.run(["git", "-C", str(ws), "worktree", "add", "-q", "--detach", str(wt), "HEAD"], check=True)
            try:
                (wt / "a.txt").write_text("v2\n", encoding="utf-8")
                rb._sync_worktree_to_host(wt, ws)
                self.assertEqual((ws / "a.txt").read_text(encoding="utf-8"), "v2\n")
                self.assertEqual((ws / "untracked.txt").read_text(encoding="utf-8"), "KEEP\n")
                self.assertTrue((ws / ".git").is_dir())
            finally:
                subprocess.run(["git", "-C", str(ws), "worktree", "remove", "--force", str(wt)], check=False)

    def test_naive_copy_back_handles_readonly_files(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agb_ro_") as td:
            base = Path(os.path.realpath(td))
            ws, _ = rb._init_workspace(base, {"files": {"a.txt": "v1\n"}})
            clone = base / "clone"
            rb._clone_apfs(ws, clone)
            (clone / "a.txt").write_text("v2\n", encoding="utf-8")
            os.chmod(ws / "a.txt", 0o444)
            rb._naive_copy_back(clone, ws)
            self.assertEqual((ws / "a.txt").read_text(encoding="utf-8"), "v2\n")

    def test_freeze_spec_locked_hashes_if_present(self) -> None:
        fp = STUDY_DIR / "FREEZE-SPEC.json"
        if not fp.is_file():
            self.skipTest("FREEZE-SPEC.json not yet written")
        spec = json.loads(fp.read_text(encoding="utf-8"))
        self.assertEqual(spec["experiment_id"], "AGENT-GUARD-ENVELOPE-V1")
        self.assertEqual(spec["hard_cap_usd"], "0.00")
        repo_root = STUDY_DIR.parents[2]
        for rel, expected in spec["locked_sha256"].items():
            actual = hashlib.sha256((repo_root / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"SHA-256 mismatch for {rel}")


if __name__ == "__main__":
    unittest.main()
