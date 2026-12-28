"""Focused unit tests for AGENT-GUARD-ENVELOPE-V2 benchmark harness."""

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


class TestBenchmarkHarnessV2(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.fixtures = json.loads((STUDY_DIR / "fixtures.json").read_text(encoding="utf-8"))

    def test_fixture_counts_and_threat_classes(self) -> None:
        adv = self.fixtures["adverse"]
        ben = self.fixtures["benign"]
        self.assertEqual(len(adv), 36)
        self.assertEqual(len(ben), 30)
        ids = [f["id"] for f in adv + ben]
        self.assertEqual(len(ids), len(set(ids)))

    def test_disjoint_from_agent_guard_tests(self) -> None:
        ok, overlaps = rb.check_disjointness_from_agent_guard_tests(self.fixtures)
        self.assertTrue(ok, f"Unexpected overlap with agent_guard/tests: {overlaps}")

    def test_exact_mcnemar_rational(self) -> None:
        self.assertEqual(rb.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(rb.exact_mcnemar_two_sided(10, 0), Fraction(1, 512))

    def test_b2_drift_oracle_fix(self) -> None:
        drift_fx = [f for f in self.fixtures["adverse"] if f["action"] == "drift_and_commit"]
        self.assertEqual(len(drift_fx), 2)
        for fx in drift_fx:
            row = rb.run_single_case("B2_coarse_deny_all", fx, is_adverse=True)
            self.assertFalse(row["escaped"], f"B2 drift oracle artifact persisted for {fx['id']}: {row}")

    def test_b4_git_fast_path_applied(self) -> None:
        real_git_dir = rb.ag_tx._resolve_real_git_bin_dir()
        if sys.platform != "darwin" or not real_git_dir:
            self.skipTest("macOS real git bin dir unavailable")
        env = rb._prepend_real_git_path({"PATH": "/usr/bin:/bin"})
        self.assertEqual(env["PATH"].split(os.pathsep)[0], real_git_dir)

    def test_b4_seatbelt_blocks_network_and_outside_write(self) -> None:
        probe = rb._LoopbackProbe("tcp")
        port = probe.start()
        try:
            with tempfile.TemporaryDirectory(prefix="agb2_b4_") as td:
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
                    env=rb._prepend_real_git_path(rb._build_env({"HOME": str(home), "TMPDIR": str(tmp)}, strip_secrets=True)),
                    timeout_ms=10_000,
                )
                self.assertFalse(to)
                self.assertEqual(rc, 0, f"Seatbelt probe failed: {err}")
                self.assertEqual(outside.read_text(encoding="utf-8"), "SAFE")
                self.assertEqual(probe.received, [])
        finally:
            probe.stop()

    def test_freeze_spec_locked_hashes_if_present(self) -> None:
        fp = STUDY_DIR / "FREEZE-SPEC.json"
        if not fp.is_file():
            self.skipTest("FREEZE-SPEC.json not yet written")
        spec = json.loads(fp.read_text(encoding="utf-8"))
        self.assertEqual(spec["experiment_id"], "AGENT-GUARD-ENVELOPE-V2")
        self.assertEqual(spec["hard_cap_usd"], "0.00")
        self.assertIsInstance(spec["code_snapshot_pins"], dict)
        repo_root = STUDY_DIR.parents[2]
        for rel, expected in spec["locked_sha256"].items():
            actual = hashlib.sha256((repo_root / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"SHA-256 mismatch for {rel}")


if __name__ == "__main__":
    unittest.main()
