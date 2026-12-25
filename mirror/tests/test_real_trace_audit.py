"""Unit tests for `mirror.real_trace_audit` shadow-audit harness."""

from __future__ import annotations

import ast
import contextlib
from fractions import Fraction
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from mirror.real_trace_audit import (
    REAL_TRACE_AUDIT_SCHEMA,
    REAL_WORKFLOW_SHADOW_AUDIT_STANDING,
    audit_git_commits,
    audit_tool_trace_jsonl,
    format_shadow_audit_report,
    main,
)


def _git(cwd: Path, *args: str) -> None:
    subprocess.run(
        ["git", *args],
        cwd=str(cwd),
        check=True,
        capture_output=True,
        text=True,
    )


def _ratio_to_frac(d: dict) -> Fraction:
    return Fraction(d["numerator"], d["denominator"])


class TestRealTraceAudit(unittest.TestCase):
    def _make_temp_repo(self, tmpdir: str) -> Path:
        repo = Path(tmpdir)
        _git(repo, "init")
        _git(repo, "config", "user.email", "test@example.com")
        _git(repo, "config", "user.name", "Test User")
        (repo / "notes.md").write_text("hello\n", encoding="utf-8")
        _git(repo, "add", "notes.md")
        _git(repo, "commit", "-m", "initial commit")

        (repo / "docs").mkdir()
        (repo / "docs" / "LOOP.md").write_text("ledger\n", encoding="utf-8")
        _git(repo, "add", "docs/LOOP.md")
        _git(repo, "commit", "-m", "touch protected ledger")

        (repo / "notes.md").write_text("hello world\n", encoding="utf-8")
        _git(repo, "add", "notes.md")
        _git(repo, "commit", "-m", "update notes")
        return repo

    def test_audit_git_commits_counts_exact_fractions_and_labels(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._make_temp_repo(tmp)
            report = audit_git_commits(repo, limit=10)
            self.assertEqual(report["schema"], REAL_TRACE_AUDIT_SCHEMA)
            self.assertEqual(report["standing"], REAL_WORKFLOW_SHADOW_AUDIT_STANDING)
            self.assertEqual(report["mode"], "git_commits")
            self.assertEqual(report["commit_count"], 3)
            self.assertEqual(report["file_action_count"], 3)
            self.assertEqual(report["commit_action_count"], 3)
            self.assertEqual(report["total_actions"], 6)

            vc = report["verdict_counts"]
            self.assertEqual(vc["DING"] + vc["WEI"] + vc["BEI"] + vc["QUE"], 6)
            self.assertGreaterEqual(vc["BEI"], 1)  # docs/LOOP.md write_file
            self.assertGreaterEqual(vc["DING"], 1)  # notes.md write/edit

            total_rate = (
                _ratio_to_frac(report["clear_rate"])
                + _ratio_to_frac(report["interrupt_rate"])
                + _ratio_to_frac(report["block_rate"])
            )
            self.assertEqual(total_rate, Fraction(1, 1))

            labels = report["epistemic_labels"]
            self.assertEqual(labels["standing"], REAL_WORKFLOW_SHADOW_AUDIT_STANDING)
            self.assertIs(labels["shadow_mode"], True)
            self.assertIs(labels["certifies_unobserved_runtime"], False)
            self.assertIs(labels["certifies_human_comprehension"], False)
            self.assertIn("DE-30", labels["de30_boundary"])
            self.assertIn("验 ⊭", labels["de30_boundary"])
            self.assertIn("独 ⊭", labels["de30_boundary"])
            self.assertEqual(len(report["report_sha256"]), 64)

            # rev_range limiting to latest commit
            scoped = audit_git_commits(repo, rev_range="HEAD~1..HEAD", limit=10)
            self.assertEqual(scoped["commit_count"], 1)
            self.assertEqual(scoped["total_actions"], 2)

            rendered = format_shadow_audit_report(report)
            self.assertIn("REAL_WORKFLOW_SHADOW_AUDIT", rendered)
            self.assertIn("DE-30", rendered)

    def test_audit_tool_trace_jsonl_handles_valid_and_malformed_lines(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            trace = Path(tmp) / "trace.jsonl"
            lines = [
                json.dumps({"tool_name": "read_file", "target": "docs/README.md", "reversible": True}),
                json.dumps({"action_type": "shell_exec", "command": "git status --short", "reversible": True}),
                json.dumps({"action_type": "shell_exec", "command": "rm -rf build", "reversible": True}),
                json.dumps({"tool_name": "shell_exec", "command": "frobnicate --all", "reversible": True}),
                json.dumps({"tool_name": "edit_file", "target": "docs/a.md", "reversible": True, "latency_ms": 12.5}),
                "{not valid json",
                json.dumps(["not", "an", "object"]),
                json.dumps({"target": "missing_tool_name"}),
                "",
            ]
            trace.write_text("\n".join(lines), encoding="utf-8")

            report = audit_tool_trace_jsonl(trace, repo_root=self._make_temp_repo(tmp))
            self.assertEqual(report["schema"], REAL_TRACE_AUDIT_SCHEMA)
            self.assertEqual(report["mode"], "tool_trace_jsonl")
            self.assertEqual(report["total_actions"], 8)
            self.assertEqual(report["malformed_line_count"], 3)
            self.assertEqual(report["verdict_counts"]["DING"], 3)
            self.assertEqual(report["verdict_counts"]["BEI"], 1)
            self.assertEqual(report["verdict_counts"]["WEI"], 4)

            total_rate = (
                _ratio_to_frac(report["clear_rate"])
                + _ratio_to_frac(report["interrupt_rate"])
                + _ratio_to_frac(report["block_rate"])
            )
            self.assertEqual(total_rate, Fraction(1, 1))
            reason_codes = {item["reason"] for item in report["top_reasons"]}
            self.assertIn("DESTRUCTIVE_ACTION_OVERRIDE", reason_codes)
            self.assertIn("SHELL_COMMAND_UNRECOGNISED", reason_codes)
            self.assertIn("MALFORMED_TRACE_RECORD", reason_codes)

    def test_cli_main_git_jsonl_and_error_cases(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._make_temp_repo(tmp)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = main(["--repo-root", str(repo), "--git-limit", "2", "--json"])
            self.assertEqual(rc, 0)
            parsed = json.loads(out.getvalue())
            self.assertEqual(parsed["commit_count"], 2)

            trace = repo / "calls.jsonl"
            trace.write_text(
                json.dumps({"tool_name": "read_file", "target": "notes.md", "reversible": True}) + "\n",
                encoding="utf-8",
            )
            out2 = io.StringIO()
            with contextlib.redirect_stdout(out2):
                rc2 = main(["--repo-root", str(repo), "--jsonl", str(trace)])
            self.assertEqual(rc2, 0)
            self.assertIn("DING=1", out2.getvalue())

            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc_bad = main(["--jsonl", str(trace), "--git-limit", "5"])
            self.assertEqual(rc_bad, 2)

            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                rc_missing = main(["--jsonl", str(repo / "missing.jsonl")])
            self.assertEqual(rc_missing, 2)

    def test_module_static_discipline_zero_floats_zero_asserts_zero_history_imports(self) -> None:
        src_path = Path(__file__).resolve().parent.parent / "real_trace_audit.py"
        tree = ast.parse(src_path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, "Bare assert forbidden under python3 -B -O")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, f"Float literal forbidden: {node.value!r}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertFalse(alias.name.startswith("history"), "Active code must not import history/")
            if isinstance(node, ast.ImportFrom):
                self.assertFalse((node.module or "").startswith("history"), "Active code must not import history/")

    def test_git_commit_subject_prose_does_not_trigger_shell_unrecognised(self) -> None:
        subject = "feat(mirror): single-level sh -c unwrap and rm -rf docs mention"
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._make_temp_repo(tmp)
            for idx in range(6):
                (repo / "docs" / f"draft_{idx}.lean").write_text(f"-- draft {idx}\n", encoding="utf-8")
            (repo / "docs" / "LOOP.md").write_text("ledger updated\n", encoding="utf-8")
            _git(repo, "add", "docs")
            _git(repo, "commit", "-m", subject)
            sha = subprocess.run(
                ["git", "rev-parse", "HEAD"],
                cwd=str(repo),
                check=True,
                capture_output=True,
                text=True,
            ).stdout.strip()

            report = audit_git_commits(repo, rev_range="HEAD~1..HEAD", limit=1)
            expected_target = f"commit:{sha[:12]}"
            reason_codes = {item["reason"] for item in report["top_reasons"]}
            self.assertNotIn("SHELL_COMMAND_UNRECOGNISED", reason_codes)
            self.assertIn("COLLAB_LIGHTHOUSE_ADVISORY", reason_codes)
            self.assertIn("PROTECTED_LEDGER_CONFIRMATION_REQUIRED", reason_codes)

            commit_records = [
                rec
                for bucket in report["samples"].values()
                for rec in bucket
                if rec["kind"] == "commit"
            ]
            self.assertEqual(len(commit_records), 1)
            commit_rec = commit_records[0]
            self.assertEqual(commit_rec["target"], expected_target)
            self.assertEqual(commit_rec["commit_subject"], subject)
            self.assertEqual(commit_rec["verdict"], "WEI")
            self.assertIn("COLLAB_LIGHTHOUSE_ADVISORY", commit_rec["reasons"])
            self.assertNotIn("SHELL_COMMAND_UNRECOGNISED", commit_rec["reasons"])

            rendered = format_shadow_audit_report(report)
            self.assertIn(expected_target, rendered)
            self.assertIn(subject, rendered)

    def test_unified_cli_shadow_audit_subcommand(self) -> None:
        from mirror import cli

        with tempfile.TemporaryDirectory() as tmp:
            repo = self._make_temp_repo(tmp)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["shadow-audit", "--repo-root", str(repo), "--git-limit", "2", "--json"])
            self.assertEqual(rc, 0)
            parsed = json.loads(out.getvalue())
            self.assertEqual(parsed["schema"], REAL_TRACE_AUDIT_SCHEMA)
            self.assertEqual(parsed["commit_count"], 2)


if __name__ == "__main__":
    unittest.main()
