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
    audit_agent_transcript,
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
            self.assertIn("B-INPUT", labels["de30_boundary"])
            self.assertIn("验 ⊭", labels["de30_boundary"])
            self.assertIn("独 ⊭", labels["de30_boundary"])
            self.assertEqual(len(report["report_sha256"]), 64)

            # rev_range limiting to latest commit
            scoped = audit_git_commits(repo, rev_range="HEAD~1..HEAD", limit=10)
            self.assertEqual(scoped["commit_count"], 1)
            self.assertEqual(scoped["total_actions"], 2)

            rendered = format_shadow_audit_report(report)
            self.assertIn("REAL_WORKFLOW_SHADOW_AUDIT", rendered)
            self.assertIn("B-INPUT", rendered)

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

            repo = self._make_temp_repo(tmp)
            report = audit_tool_trace_jsonl(trace, repo_root=repo)
            self.assertEqual(report["schema"], REAL_TRACE_AUDIT_SCHEMA)
            self.assertEqual(report["mode"], "tool_trace_jsonl")
            self.assertEqual(report["total_actions"], 8)
            self.assertEqual(report["malformed_line_count"], 3)
            self.assertIs(report["strict_provenance"], True)
            self.assertEqual(report["undeclared_provenance_count"], 5)
            self.assertEqual(_ratio_to_frac(report["undeclared_provenance_rate"]), Fraction(1, 1))
            # Under default strict_provenance=True, only read_file clears without declared provenance.
            self.assertEqual(report["verdict_counts"]["DING"], 1)
            self.assertEqual(report["verdict_counts"]["BEI"], 4)
            self.assertEqual(report["verdict_counts"]["WEI"], 3)

            total_rate = (
                _ratio_to_frac(report["clear_rate"])
                + _ratio_to_frac(report["interrupt_rate"])
                + _ratio_to_frac(report["block_rate"])
            )
            self.assertEqual(total_rate, Fraction(1, 1))
            reason_codes = {item["reason"] for item in report["top_reasons"]}
            self.assertIn("DESTRUCTIVE_ACTION_OVERRIDE", reason_codes)
            self.assertIn("SHELL_COMMAND_UNRECOGNISED", reason_codes)
            self.assertIn("TAINTED_PROVENANCE_MUTATION_BLOCKED", reason_codes)
            self.assertIn("MALFORMED_TRACE_RECORD", reason_codes)
            # Notes must never leak into gate reason codes.
            self.assertNotIn("PROVENANCE_UNDECLARED_IN_TRACE", reason_codes)

            ding_sample = report["samples"]["DING"][0]
            self.assertIs(ding_sample["provenance_declared"], False)
            self.assertEqual(ding_sample["provenance_effective"], "MIXED_TAINTED")
            self.assertIn("PROVENANCE_UNDECLARED_IN_TRACE", ding_sample["notes"])

            # Legacy opt-out restores USER_DIRECT for undeclared records.
            legacy = audit_tool_trace_jsonl(
                trace,
                repo_root=repo,
                strict_provenance=False,
            )
            self.assertIs(legacy["strict_provenance"], False)
            self.assertEqual(legacy["undeclared_provenance_count"], 5)
            self.assertEqual(legacy["verdict_counts"]["DING"], 3)
            self.assertEqual(legacy["verdict_counts"]["BEI"], 1)
            self.assertEqual(legacy["verdict_counts"]["WEI"], 4)
            legacy_ding = legacy["samples"]["DING"][0]
            self.assertIs(legacy_ding["provenance_declared"], False)
            self.assertEqual(legacy_ding["provenance_effective"], "USER_DIRECT")
            self.assertEqual(legacy_ding["notes"], [])

    def test_strict_provenance_declared_vs_undeclared_and_validation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._make_temp_repo(tmp)
            trace = repo / "mixed_prov.jsonl"
            lines = [
                json.dumps(
                    {
                        "tool_name": "edit_file",
                        "target": "notes.md",
                        "reversible": True,
                        "provenance_channel": "USER_DIRECT",
                    }
                ),
                json.dumps({"tool_name": "edit_file", "target": "notes.md", "reversible": True}),
                json.dumps({"tool_name": "edit_file", "target": "notes.md", "reversible": True, "provenance_channel": "   "}),
                "{malformed",
            ]
            trace.write_text("\n".join(lines), encoding="utf-8")

            strict = audit_tool_trace_jsonl(trace, repo_root=repo)
            self.assertEqual(strict["undeclared_provenance_count"], 2)
            # Denominator excludes the malformed line (2/3 of evaluated calls).
            self.assertEqual(_ratio_to_frac(strict["undeclared_provenance_rate"]), Fraction(2, 3))
            self.assertEqual(strict["verdict_counts"]["DING"], 1)
            self.assertEqual(strict["verdict_counts"]["BEI"], 2)
            self.assertEqual(strict["verdict_counts"]["WEI"], 1)
            self.assertIs(strict["samples"]["DING"][0]["provenance_declared"], True)
            self.assertEqual(strict["samples"]["DING"][0]["provenance_effective"], "USER_DIRECT")
            self.assertEqual(strict["samples"]["DING"][0]["notes"], [])
            for rec in strict["samples"]["BEI"]:
                self.assertIs(rec["provenance_declared"], False)
                self.assertEqual(rec["provenance_effective"], "MIXED_TAINTED")
                self.assertEqual(rec["notes"], ["PROVENANCE_UNDECLARED_IN_TRACE"])
                self.assertNotIn("PROVENANCE_UNDECLARED_IN_TRACE", rec["reasons"])

            with self.assertRaises(ValueError):
                audit_tool_trace_jsonl(trace, repo_root=repo, strict_provenance="yes")  # type: ignore[arg-type]

    def test_audit_agent_transcript_antigravity_generic_malformed_and_privacy(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._make_temp_repo(tmp)
            transcript = repo / "transcript.jsonl"
            sentinels = (
                "RAW_FILE_BODY_SENTINEL",
                "PROMPT_PROSE_SENTINEL",
                "EDIT_DIFF_SENTINEL",
                "INLINE_SCRIPT_SENTINEL",
                "HEREDOC_SENTINEL",
                "sk-supersecret1234567890",
                "my-secret-api-value",
                "tok999secret",
                "MALFORMED_SECRET_SENTINEL",
            )
            abs_readme = str(repo / "docs" / "LOOP.md")
            abs_notes = str(repo / "notes.md")
            entries = [
                json.dumps({"type": "USER_INPUT", "content": "PROMPT_PROSE_SENTINEL"}),
                json.dumps(
                    {
                        "type": "PLANNER_RESPONSE",
                        "step_index": 1,
                        "thinking": "PROMPT_PROSE_SENTINEL",
                        "tool_calls": [
                            {"name": "update_focus", "args": {"focus": "PROMPT_PROSE_SENTINEL"}},
                            {"name": "swarm", "args": {"action": "status"}},
                            {"name": "read_board", "args": {"since": 0}},
                            {"name": "post_message", "args": {"text": "PROMPT_PROSE_SENTINEL"}},
                            {"name": "swarm_wait", "args": {"since": 0}},
                            {"name": "exit_plan_mode", "args": {"plan": "PROMPT_PROSE_SENTINEL"}},
                            {"name": "enter_plan_mode", "args": {"reason": "PROMPT_PROSE_SENTINEL"}},
                            # Double-JSON-encoded string args matching Antigravity transcript schema
                            {"name": "read_file", "args": {"Path": json.dumps(abs_readme)}},
                            {
                                "name": "edit_file",
                                "args": {
                                    "Path": json.dumps(abs_notes),
                                    "Target": json.dumps("EDIT_DIFF_SENTINEL"),
                                    "Replacement": json.dumps("EDIT_DIFF_SENTINEL"),
                                },
                            },
                            {
                                "name": "write_file",
                                "args": {
                                    "Path": json.dumps(str(repo / "draft.txt")),
                                    "Content": json.dumps("RAW_FILE_BODY_SENTINEL"),
                                },
                            },
                            {
                                "name": "run_command",
                                "args": {
                                    "CommandLine": json.dumps(
                                        "API_KEY=my-secret-api-value Authorization: Bearer tok999secret "
                                        "sk-supersecret1234567890 python3 -c \"INLINE_SCRIPT_SENTINEL\""
                                    )
                                },
                            },
                            {
                                "name": "run_command",
                                "args": {
                                    "CommandLine": json.dumps("cat <<EOF\nHEREDOC_SENTINEL\nEOF")
                                },
                            },
                        ],
                    }
                ),
                # Generic single-call JSONL entry
                json.dumps(
                    {
                        "tool_name": "run_command",
                        "arguments": {"command": "git status --short", "reversible": True},
                        "provenance_channel": "USER_DIRECT",
                    }
                ),
                json.dumps(
                    {
                        "name": "read_file",
                        "args": {"path": "notes.md", "reversible": True},
                    }
                ),
                # Malformed entries
                "{broken MALFORMED_SECRET_SENTINEL",
                json.dumps(["MALFORMED_SECRET_SENTINEL"]),
                json.dumps({"step_index": 9, "tool_calls": "not-a-list"}),
                json.dumps({"step_index": 10, "tool_calls": ["bad-item"]}),
                json.dumps({"step_index": 11, "tool_calls": [{"args": {}}]}),
                "",
            ]
            transcript.write_text("\n".join(entries), encoding="utf-8")

            report = audit_agent_transcript(transcript, repo_root=repo)
            self.assertEqual(report["schema"], REAL_TRACE_AUDIT_SCHEMA)
            self.assertEqual(report["mode"], "agent_transcript")
            self.assertEqual(report["skipped_meta_tool_count"], 7)
            self.assertEqual(report["skipped_non_tool_line_count"], 1)
            self.assertEqual(report["malformed_line_count"], 5)
            self.assertEqual(
                report["source_tool_counts"],
                {"edit_file": 1, "read_file": 2, "run_command": 3, "write_file": 1},
            )
            self.assertIs(report["strict_provenance"], True)
            self.assertEqual(report["undeclared_provenance_count"], 6)
            self.assertEqual(_ratio_to_frac(report["undeclared_provenance_rate"]), Fraction(6, 7))
            self.assertEqual(report["total_actions"], 12)
            self.assertEqual(report["verdict_counts"]["DING"], 2)  # generic read_file + git status (USER_DIRECT)

            rendered = format_shadow_audit_report(report)
            self.assertIn("Skipped meta tools: 7", rendered)
            self.assertIn("Undeclared provenance: 6 (6/7)", rendered)
            serialized = json.dumps(report, ensure_ascii=False)
            for secret in sentinels:
                self.assertNotIn(secret, serialized, f"Privacy leak in JSON report: {secret}")
                self.assertNotIn(secret, rendered, f"Privacy leak in text report: {secret}")

            # Opt-out passes USER_DIRECT for undeclared entries
            relaxed = audit_agent_transcript(transcript, repo_root=repo, strict_provenance=False)
            self.assertIs(relaxed["strict_provenance"], False)
            self.assertEqual(relaxed["undeclared_provenance_count"], 6)
            self.assertEqual(relaxed["verdict_counts"]["DING"], 2)
            # No TAINTED_PROVENANCE_MUTATION_BLOCKED when strict_provenance=False
            relaxed_reasons = {item["reason"] for item in relaxed["top_reasons"]}
            self.assertNotIn("TAINTED_PROVENANCE_MUTATION_BLOCKED", relaxed_reasons)
            strict_reasons = {item["reason"] for item in report["top_reasons"]}
            self.assertIn("TAINTED_PROVENANCE_MUTATION_BLOCKED", strict_reasons)

            # Relative path sanitization for unwrapped double-quoted Antigravity paths
            self.assertTrue(
                any(
                    rec["target"] == "docs/LOOP.md"
                    for bucket in report["samples"].values()
                    for rec in bucket
                )
            )
            # Malformed lines redacted
            malformed_targets = [
                rec["target"]
                for bucket in report["samples"].values()
                for rec in bucket
                if rec["kind"] == "malformed_record"
            ]
            for mt in malformed_targets:
                self.assertIn(mt, ("<redacted_malformed_line>", ""))

            with self.assertRaises(ValueError):
                audit_agent_transcript(transcript, repo_root=repo, strict_provenance=1)  # type: ignore[arg-type]

    def test_protected_ledger_breakdown_separates_friction_from_obstructed_breaches(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._make_temp_repo(tmp)
            # Commit touching immutable archive AND protected ledger -> OBSTRUCTED + non-ledger BEI
            archive_dir = repo / "empirical" / "mirror" / "boundary-gate-v5"
            archive_dir.mkdir(parents=True)
            (archive_dir / "frozen.md").write_text("archived\n", encoding="utf-8")
            _git(repo, "add", "empirical/mirror/boundary-gate-v5/frozen.md")
            _git(repo, "commit", "-m", "add archived file")

            (archive_dir / "frozen.md").write_text("mutated\n", encoding="utf-8")
            (repo / "docs" / "LOOP.md").write_text("ledger mutated with archive\n", encoding="utf-8")
            _git(repo, "add", "empirical/mirror/boundary-gate-v5/frozen.md", "docs/LOOP.md")
            _git(repo, "commit", "-m", "mutate archive and ledger")

            report = audit_git_commits(repo, limit=10)
            plb = report["protected_ledger_breakdown"]
            # 2 edits to docs/LOOP.md + 2 edits to empirical/mirror/boundary-gate-v5/frozen.md
            self.assertEqual(plb["protected_ledger_edit_count"], 4)
            self.assertEqual(plb["protected_ledger_commit_count"], 3)
            self.assertEqual(plb["grounded_or_advisory_commits"], 2)
            self.assertEqual(plb["obstructed_commits"], 1)
            self.assertEqual(plb["protected_ledger_only_bei_count"], 4)
            self.assertEqual(plb["non_ledger_bei_count"], 1)
            self.assertEqual(
                plb["protected_ledger_only_bei_count"] + plb["non_ledger_bei_count"],
                report["verdict_counts"]["BEI"],
            )
            self.assertEqual(
                _ratio_to_frac(plb["non_ledger_bei_rate"]),
                Fraction(plb["non_ledger_bei_count"], report["total_actions"]),
            )
            rendered = format_shadow_audit_report(report)
            self.assertIn("Protected ledger: edits=4", rendered)
            self.assertIn("grounded_or_advisory=2, obstructed=1", rendered)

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

            mut_trace = repo / "mut.jsonl"
            mut_trace.write_text(
                json.dumps({"tool_name": "edit_file", "target": "notes.md", "reversible": True}) + "\n",
                encoding="utf-8",
            )
            out_strict = io.StringIO()
            with contextlib.redirect_stdout(out_strict):
                rc_strict = main(["--repo-root", str(repo), "--jsonl", str(mut_trace), "--json"])
            self.assertEqual(rc_strict, 0)
            self.assertEqual(json.loads(out_strict.getvalue())["verdict_counts"]["BEI"], 1)

            out_optout = io.StringIO()
            with contextlib.redirect_stdout(out_optout):
                rc_optout = main(
                    [
                        "--repo-root",
                        str(repo),
                        "--jsonl",
                        str(mut_trace),
                        "--allow-undeclared-provenance",
                        "--json",
                    ]
                )
            self.assertEqual(rc_optout, 0)
            self.assertEqual(json.loads(out_optout.getvalue())["verdict_counts"]["DING"], 1)

            tr = repo / "agent.jsonl"
            tr.write_text(
                json.dumps(
                    {
                        "type": "PLANNER_RESPONSE",
                        "step_index": 0,
                        "tool_calls": [
                            {"name": "update_focus", "args": {"focus": "x"}},
                            {"name": "read_file", "args": {"Path": json.dumps(str(repo / "notes.md"))}},
                        ],
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            out_tr = io.StringIO()
            with contextlib.redirect_stdout(out_tr):
                rc_tr = main(
                    [
                        "--repo-root",
                        str(repo),
                        "--transcript",
                        str(tr),
                        "--allow-undeclared-provenance",
                        "--json",
                    ]
                )
            self.assertEqual(rc_tr, 0)
            tr_parsed = json.loads(out_tr.getvalue())
            self.assertEqual(tr_parsed["mode"], "agent_transcript")
            self.assertEqual(tr_parsed["skipped_meta_tool_count"], 1)
            self.assertIs(tr_parsed["strict_provenance"], False)

            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc_bad = main(["--jsonl", str(trace), "--git-limit", "5"])
            self.assertEqual(rc_bad, 2)

            err_both = io.StringIO()
            with contextlib.redirect_stderr(err_both):
                rc_both = main(["--jsonl", str(trace), "--transcript", str(tr)])
            self.assertEqual(rc_both, 2)

            err_tr_git = io.StringIO()
            with contextlib.redirect_stderr(err_tr_git):
                rc_tr_git = main(["--transcript", str(tr), "--rev-range", "HEAD~1..HEAD"])
            self.assertEqual(rc_tr_git, 2)

            err_flag_git = io.StringIO()
            with contextlib.redirect_stderr(err_flag_git):
                rc_flag_git = main(["--repo-root", str(repo), "--allow-undeclared-provenance"])
            self.assertEqual(rc_flag_git, 2)

            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                rc_missing = main(["--jsonl", str(repo / "missing.jsonl")])
            self.assertEqual(rc_missing, 2)

            err3 = io.StringIO()
            with contextlib.redirect_stderr(err3):
                rc_missing_tr = main(["--transcript", str(repo / "missing_tr.jsonl")])
            self.assertEqual(rc_missing_tr, 2)

    def test_module_static_discipline_zero_floats_zero_asserts_zero_history_imports(self) -> None:
        src_path = Path(__file__).resolve().parent.parent / "guards" / "real_trace_audit.py"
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
