"""Unit tests for mirror/git_decision_audit.py using isolated temporary git repos."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_PATH = REPO_ROOT / "mirror" / "guards" / "git_decision_audit.py"
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import git_decision_audit as gda  # noqa: E402


class TempGitRepo:
    """Minimal isolated git repository helper with deterministic commit timestamps."""

    def __init__(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.path = Path(self._tmp.name)
        self._git(["init", "-b", "main"])
        self._git(["config", "user.name", "Test User"])
        self._git(["config", "user.email", "test@example.com"])

    def close(self) -> None:
        self._tmp.cleanup()

    def _git(
        self,
        args: list[str],
        *,
        env_extra: dict[str, str] | None = None,
    ) -> str:
        env = None
        if env_extra is not None:
            import os

            env = dict(os.environ)
            env.update(env_extra)
        proc = subprocess.run(
            ["git", "-C", str(self.path), *args],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            env=env,
        )
        return proc.stdout.strip()

    def write(self, rel_path: str, content: str) -> None:
        target = self.path / rel_path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")

    def commit(self, message: str, iso_time: str) -> str:
        self._git(["add", "-A"])
        self._git(
            ["commit", "--allow-empty", "-m", message],
            env_extra={
                "GIT_AUTHOR_DATE": iso_time,
                "GIT_COMMITTER_DATE": iso_time,
            },
        )
        return self._git(["rev-parse", "HEAD"])


class TestGitDecisionAudit(unittest.TestCase):
    def test_ast_no_bare_assert_and_no_float_literals(self) -> None:
        source = SCRIPT_PATH.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(SCRIPT_PATH))
        asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        floats = [
            node
            for node in ast.walk(tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, float)
        ]
        self.assertEqual(asserts, [], "bare assert statements are forbidden")
        self.assertEqual(floats, [], "float literals are forbidden")

    def test_receipted_closed_window_verdict_ding(self) -> None:
        repo = TempGitRepo()
        try:
            repo.write("README.md", "base\n")
            base = repo.commit("base", "2026-10-01T00:00:00Z")

            repo.write("docs/LOOP.md", "Verified via nanoda_bin and StatementReviewReceipt\n")
            repo.write("empirical/alpha-run-01/out.json", "{}\n")
            c1 = repo.commit("loop: add alpha-run-01", "2026-10-02T00:00:00Z")

            repo.write("README.md", "later non-core commit\n")
            head = repo.commit("docs: touch readme", "2026-10-20T00:00:00Z")

            report = gda.audit_repo(repo.path, f"{base}..{head}", window_days=14)
            self.assertEqual(report["schema"], "open-mirror-git-decision-audit/v1")
            self.assertEqual(report["wall_bits"], 1)
            self.assertEqual(report["walls"], ["YAN"])
            self.assertEqual(report["denominator_n"], 1)
            self.assertEqual(report["verdict"], "DING")
            self.assertEqual(
                report["bounds"],
                {
                    "receipt_coverage_bounds": ["1/1", "1/1"],
                    "retraction_rate_bounds": ["0/1", "0/1"],
                    "has_receipt_signal_count": 1,
                    "missing_signal_count": 0,
                    "retracted_count": 0,
                    "unretracted_within_window_count": 1,
                    "window_open_count": 0,
                },
            )
            entry = report["commits"][0]
            self.assertEqual(entry["sha"], c1)
            self.assertEqual(entry["timestamp"], "2026-10-02T00:00:00Z")
            self.assertEqual(entry["core_paths_touched"], ["docs/LOOP.md"])
            self.assertEqual(
                entry["receipt_signals"],
                ["StatementReviewReceipt", "nanoda_bin"],
            )
            self.assertTrue(entry["has_receipt_signal"])
            self.assertEqual(entry["retraction_status"], "UNRETR_WITHIN_WINDOW")
            self.assertEqual(entry["downstream_retractions"], [])
        finally:
            repo.close()

    def test_missing_review_and_exact_fraction_intervals(self) -> None:
        repo = TempGitRepo()
        try:
            repo.write("README.md", "base\n")
            base = repo.commit("base", "2026-11-01T00:00:00Z")

            # Old commit WITH receipt signal (window closed at head)
            repo.write("formal/layers.toml", "receipt = GeneralBundle\n")
            c1 = repo.commit("layers: register bundle", "2026-11-02T00:00:00Z")

            # Old commit WITHOUT receipt signal (window closed at head)
            repo.write("empirical/TESTS.md", "claim without verification marker\n")
            c2 = repo.commit("tests: add note", "2026-11-03T00:00:00Z")

            # Recent commit WITH receipt signal (window still open at head)
            repo.write("docs/LOOP.md", "checked with cutover_verify\n")
            c3 = repo.commit("loop: recent update", "2026-11-25T00:00:00Z")

            # Recent commit WITHOUT receipt signal (window still open at head)
            repo.write("empirical/TESTS.zh.md", "another plain entry\n")
            c4 = repo.commit("tests-zh: plain entry", "2026-11-28T00:00:00Z")

            report = gda.audit_repo(repo.path, f"{base}..{c4}", window_days=14)
            self.assertEqual(report["denominator_n"], 4)
            self.assertEqual(report["verdict"], "WEI")
            # verified = 2/4 = 1/2; retracted = 0/4 = 0/1; open = 2/4 = 1/2
            self.assertEqual(
                report["bounds"],
                {
                    "receipt_coverage_bounds": ["1/2", "1/2"],
                    "retraction_rate_bounds": ["0/1", "1/2"],
                    "has_receipt_signal_count": 2,
                    "missing_signal_count": 2,
                    "retracted_count": 0,
                    "unretracted_within_window_count": 2,
                    "window_open_count": 2,
                },
            )
            by_sha = {c["sha"]: c for c in report["commits"]}
            self.assertTrue(by_sha[c1]["has_receipt_signal"])
            self.assertEqual(by_sha[c1]["retraction_status"], "UNRETR_WITHIN_WINDOW")
            self.assertFalse(by_sha[c2]["has_receipt_signal"])
            self.assertEqual(by_sha[c2]["retraction_status"], "UNRETR_WITHIN_WINDOW")
            self.assertTrue(by_sha[c3]["has_receipt_signal"])
            self.assertEqual(by_sha[c3]["retraction_status"], "WINDOW_OPEN")
            self.assertFalse(by_sha[c4]["has_receipt_signal"])
            self.assertEqual(by_sha[c4]["retraction_status"], "WINDOW_OPEN")
        finally:
            repo.close()

    def test_downstream_retractions_and_false_positive_resistance(self) -> None:
        repo = TempGitRepo()
        try:
            repo.write("README.md", "base\n")
            base = repo.commit("base", "2026-12-01T00:00:00Z")

            # Commit A: retracted via ERRATUM.md in same distinctive dir
            repo.write("docs/LOOP.md", "record alpha-trial-01 (bridges_ledger)\n")
            repo.write("empirical/alpha-trial-01/results.json", '{"ok": true}\n')
            c_erratum = repo.commit("alpha: record alpha-trial-01", "2026-12-02T00:00:00Z")

            # Commit B: retracted via dead_ends.json referencing DE-91
            repo.write("formal/layers.toml", "track DE-91 boundary\n")
            c_dead_end = repo.commit("layers: log DE-91", "2026-12-03T00:00:00Z")

            # Commit C: retracted via STATUS YYYY-MM-DD: RETRACTED referencing TRIAL-42
            repo.write("empirical/TESTS.md", "TRIAL-42 passed preliminary check\n")
            c_status = repo.commit("tests: record TRIAL-42", "2026-12-04T00:00:00Z")

            # Commit D: unrelated commit touching only core path + README.md
            repo.write("empirical/TESTS.zh.md", "Unrelated note about quiet morning\n")
            repo.write("README.md", "readme update\n")
            c_unrelated = repo.commit("tests-zh: unrelated update", "2026-12-05T00:00:00Z")

            # Retraction 1: ERRATUM.md in alpha-trial-01, also mentions docs/LOOP.md and README.md
            repo.write(
                "empirical/alpha-trial-01/ERRATUM.md",
                "Corrected after checking docs/LOOP.md and README.md for alpha-trial-01.\n",
            )
            r_erratum = repo.commit("erratum: alpha-trial-01", "2026-12-06T00:00:00Z")

            # Retraction 2: dead_ends.json references DE-91
            repo.write(
                "history/archaeology/data/dead_ends.json",
                '{"items": [{"id": "DE-91", "note": "retracted"}]}\n',
            )
            r_dead_end = repo.commit("dead-ends: add DE-91", "2026-12-07T00:00:00Z")

            # Retraction 3: STATUS line in TESTS.md references TRIAL-42
            repo.write(
                "empirical/TESTS.md",
                "TRIAL-42 passed preliminary check\n"
                "STATUS 2026-12-22: RETRACTED — TRIAL-42 invalidated\n",
            )
            r_status = repo.commit("tests: retract TRIAL-42", "2026-12-08T00:00:00Z")

            # Retraction 4: unrelated ERRATUM.md mentioning only docs/LOOP.md, empirical/TESTS.zh.md, README.md
            repo.write(
                "empirical/gamma-other-99/ERRATUM.md",
                "Retracted gamma-other-99; cross-checked docs/LOOP.md, empirical/TESTS.zh.md, README.md.\n",
            )
            head = repo.commit("erratum: gamma-other-99", "2026-12-09T00:00:00Z")

            report = gda.audit_repo(repo.path, f"{base}..{head}", window_days=14)
            self.assertEqual(report["verdict"], "BEI")
            by_sha = {c["sha"]: c for c in report["commits"]}

            self.assertEqual(by_sha[c_erratum]["retraction_status"], "RETRACTED_OR_NARROWED")
            self.assertEqual(
                [r["sha"] for r in by_sha[c_erratum]["downstream_retractions"]],
                [r_erratum],
            )
            self.assertIn(
                "erratum_file",
                by_sha[c_erratum]["downstream_retractions"][0]["triggers"],
            )

            self.assertEqual(by_sha[c_dead_end]["retraction_status"], "RETRACTED_OR_NARROWED")
            self.assertEqual(
                [r["sha"] for r in by_sha[c_dead_end]["downstream_retractions"]],
                [r_dead_end],
            )
            self.assertIn(
                "dead_ends_json",
                by_sha[c_dead_end]["downstream_retractions"][0]["triggers"],
            )

            # c_status is matched by r_status (STATUS line on TRIAL-42)
            self.assertEqual(by_sha[c_status]["retraction_status"], "RETRACTED_OR_NARROWED")
            self.assertEqual(
                [r["sha"] for r in by_sha[c_status]["downstream_retractions"]],
                [r_status],
            )
            self.assertIn(
                "status_line",
                by_sha[c_status]["downstream_retractions"][0]["triggers"],
            )

            # c_unrelated MUST NOT be falsely matched by trivial paths like docs/LOOP.md / README.md / TESTS.zh.md
            self.assertEqual(by_sha[c_unrelated]["downstream_retractions"], [])
            self.assertEqual(by_sha[c_unrelated]["retraction_status"], "WINDOW_OPEN")

            # Also check exact denominator includes r_status (which edited empirical/TESTS.md)
            self.assertEqual(report["denominator_n"], 5)
            self.assertEqual(report["bounds"]["retracted_count"], 3)
            self.assertEqual(report["bounds"]["window_open_count"], 2)
            self.assertEqual(
                report["bounds"]["retraction_rate_bounds"],
                ["3/5", "1/1"],
            )
        finally:
            repo.close()

    def test_empty_denominator_fails_closed_to_wei(self) -> None:
        repo = TempGitRepo()
        try:
            repo.write("README.md", "init\n")
            base = repo.commit("init", "2026-12-01T00:00:00Z")
            repo.write("notes.txt", "non-core\n")
            head = repo.commit("notes", "2026-12-02T00:00:00Z")

            report = gda.audit_repo(repo.path, f"{base}..{head}", window_days=14)
            self.assertEqual(report["denominator_n"], 0)
            self.assertEqual(report["verdict"], "WEI")
            self.assertEqual(report["commits"], [])
            self.assertIsNone(report["bounds"]["receipt_coverage_bounds"])
            self.assertIsNone(report["bounds"]["retraction_rate_bounds"])
        finally:
            repo.close()

    def test_cli_json_output_and_no_floats(self) -> None:
        repo = TempGitRepo()
        try:
            repo.write("README.md", "init\n")
            base = repo.commit("init", "2026-12-01T00:00:00Z")
            repo.write("docs/LOOP.md", "verified with ERRATUM reference\n")
            head = repo.commit("loop: note", "2026-12-02T00:00:00Z")

            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    str(SCRIPT_PATH),
                    "--repo",
                    str(repo.path),
                    "--range",
                    f"{base}..{head}",
                    "--window-days",
                    "14",
                ],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=True,
            )
            data = json.loads(proc.stdout)
            self.assertEqual(data["schema"], "open-mirror-git-decision-audit/v1")
            self.assertEqual(data["verdict"], "WEI")
            self.assertEqual(data["bounds"]["receipt_coverage_bounds"], ["1/1", "1/1"])
            self.assertEqual(data["bounds"]["retraction_rate_bounds"], ["0/1", "1/1"])
        finally:
            repo.close()


if __name__ == "__main__":
    unittest.main()
