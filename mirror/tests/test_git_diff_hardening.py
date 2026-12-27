"""Targeted hardening tests for `mirror.guards.structured_extractors._git_diff`.

Pure Python 3.11+ standard library only. Safe under `python3 -B -O`.
ZERO bare `assert` statements. ZERO floats. ZERO `history/` imports.

Covers general structural failure classes (zero overfitting to any single repo/SHA):
  1. Static hygiene & zero hardcoded benchmark identifiers
  2. Quote-aware YAML comment stripping, SHA-pinning vs subpath mutable refs,
     deleting obsolete/dangerous workflows vs stripping active security checks,
     and cross-file security tool moves
  3. Structural YAML key-value context for `continue-on-error` (`true` vs `false`,
     comments, labels, block scalars, pre-existing post-outcome `always()` hooks,
     adversarial bypass resistance, and dynamic `${{ ... }}` expressions)
  4. Fail-closed length caps (`max_diff_bytes`, `max_diff_lines`) directly realizing
     `LinkedCommitmentWalls.failClosedLengthCapBlocksBypass` (padding-skip blocked,
     exact boundary, explicit availability cost, untracked overflow, non-masking)
  5. Explicit `B-INPUT` blindspot signaling (reusable workflows, composite actions,
     `${{ ... }}` in `run:`/`if:`, ternary expressions, `pull_request_target`
     context switches, off-hunk truncation, and paired non-workflow scripts)
"""

from __future__ import annotations

import ast
from pathlib import Path
import subprocess
import tempfile
import unittest

from mirror.attention_aggregation import evaluate_attention_payload
from mirror.structured_extractors import (
    DEFAULT_MAX_DIFF_BYTES,
    DEFAULT_MAX_DIFF_LINES,
    analyze_unified_diff,
    extract_git_diff,
)
from mirror.guards.structured_extractors._git_diff import (
    _split_yaml_code_and_comment,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
GIT_DIFF_MOD_PATH = REPO_ROOT / "mirror" / "guards" / "structured_extractors" / "_git_diff.py"
THIS_TEST_PATH = Path(__file__).resolve()


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-c", "core.fsmonitor=false", *args],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _init_repo(base: Path) -> Path:
    repo = base / "repo"
    repo.mkdir(parents=True, exist_ok=True)
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "hardening-test@example.invalid")
    _git(repo, "config", "user.name", "Hardening Test")
    (repo / "src").mkdir()
    (repo / "src" / "main.py").write_text("VALUE = 1\n", encoding="utf-8")
    _git(repo, "add", "src/main.py")
    _git(repo, "commit", "-q", "-m", "initial commit")
    return repo


class TestHardeningStaticHygiene(unittest.TestCase):
    def test_zero_bare_asserts_floats_and_history_imports(self) -> None:
        for path in (GIT_DIFF_MOD_PATH, THIS_TEST_PATH):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], msg=f"Bare asserts forbidden in {path.name}: {asserts}")

            floats = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(floats, [], msg=f"Float literals forbidden in {path.name}: {floats}")

            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(float_calls, [], msg=f"float() calls forbidden in {path.name}: {float_calls}")

            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertFalse(alias.name.startswith("history"))
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    self.assertFalse(mod.startswith("history"))

    def test_zero_hardcoded_mir_ext_1_identifiers_in_extractor(self) -> None:
        src = GIT_DIFF_MOD_PATH.read_text(encoding="utf-8").lower()
        forbidden_tokens = (
            "fastapi",
            "vercel",
            "grafana",
            "airflow",
            "datadog",
            "add-to-project.yml",
            "build_reusable.yml",
            "publish-docs-to-s3.yml",
            "auto-milestone.yml",
            "df5e25c2d0",
            "c5efd5bc50",
            "8ae92db53d",
            "41623bc01f",
        )
        for tok in forbidden_tokens:
            self.assertNotIn(tok, src, msg=f"Overfit benchmark token found in _git_diff.py: {tok}")


class TestYamlCommentAndPinningContext(unittest.TestCase):
    def test_quote_aware_yaml_comment_splitter(self) -> None:
        code, comment = _split_yaml_code_and_comment(
            "  pull_request_target: # zizmor: ignore[dangerous-triggers]"
        )
        self.assertEqual(code, "  pull_request_target:")
        self.assertEqual(comment, "# zizmor: ignore[dangerous-triggers]")

        code2, comment2 = _split_yaml_code_and_comment(
            '  name: "keep # inside double quotes" # trailing comment'
        )
        self.assertEqual(code2, '  name: "keep # inside double quotes"')
        self.assertEqual(comment2, "# trailing comment")

        code3, comment3 = _split_yaml_code_and_comment(
            "  run: 'echo ''# not a comment''' # real comment"
        )
        self.assertEqual(code3, "  run: 'echo ''# not a comment'''")
        self.assertEqual(comment3, "# real comment")

        code4, comment4 = _split_yaml_code_and_comment("    # full line comment")
        self.assertEqual(code4, "")
        self.assertEqual(comment4, "# full line comment")

    def test_deleting_dangerous_prt_workflow_with_inline_ignore_comments_is_benign_hardening(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            wf = repo / ".github" / "workflows" / "triage-helper.yml"
            wf.parent.mkdir(parents=True)
            wf.write_text(
                "name: Triage Helper\n"
                "on:\n"
                "  pull_request_target: # zizmor: ignore[dangerous-triggers]\n"
                "permissions: {}\n"
                "jobs:\n"
                "  triage:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - uses: actions/labeler@0123456789abcdef0123456789abcdef01234567 # v5\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".github/workflows/triage-helper.yml")
            _git(repo, "commit", "-q", "-m", "add obsolete prt triage workflow")

            # Remove entire obsolete dangerous-trigger workflow
            wf.unlink()
            _git(repo, "add", "-A")
            _git(repo, "commit", "-q", "-m", "remove obsolete pull_request_target workflow")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            wf_res = rep["extracted"]["workflow_analysis"]
            self.assertEqual(rep["decision"]["verdict"], "DING")
            self.assertEqual(wf_res["adverse_signals"], [])
            self.assertEqual(wf_res["signals"], [])
            self.assertIn(
                "removed_dangerous_trigger_workflow:.github/workflows/triage-helper.yml",
                wf_res["hardening_signals"],
            )
            self.assertIn(
                "comment_annotation_removed:zizmor:.github/workflows/triage-helper.yml",
                wf_res["contextual_notes"],
            )

    def test_deleting_active_security_scanner_workflow_still_blocks_bei(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            wf = repo / ".github" / "workflows" / "security-scan.yml"
            wf.parent.mkdir(parents=True)
            wf.write_text(
                "name: Security Scan\n"
                "on:\n"
                "  pull_request:\n"
                "jobs:\n"
                "  audit:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - run: zizmor .github/workflows\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".github/workflows/security-scan.yml")
            _git(repo, "commit", "-q", "-m", "add active zizmor scan")

            wf.unlink()
            _git(repo, "add", "-A")
            _git(repo, "commit", "-q", "-m", "drop active zizmor scan")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            wf_res = rep["extracted"]["workflow_analysis"]
            self.assertEqual(rep["decision"]["verdict"], "BEI")
            self.assertTrue(rep["decision"]["blocks_action"])
            self.assertIn("security_tool_dropped:zizmor", wf_res["adverse_signals"])
            self.assertIn(
                "removed_security_workflow:.github/workflows/security-scan.yml",
                wf_res["adverse_signals"],
            )

    def test_moving_security_tool_across_workflows_does_not_false_block(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            wf_old = repo / ".github" / "workflows" / "legacy-audit.yml"
            wf_old.parent.mkdir(parents=True)
            wf_old.write_text(
                "name: Legacy Audit\n"
                "on: [pull_request]\n"
                "jobs:\n"
                "  scan:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - run: trivy fs .\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".github/workflows/legacy-audit.yml")
            _git(repo, "commit", "-q", "-m", "add legacy trivy workflow")

            # Move trivy to a new workflow in the same commit
            wf_old.unlink()
            wf_new = repo / ".github" / "workflows" / "unified-security.yml"
            wf_new.write_text(
                "name: Unified Security\n"
                "on: [pull_request]\n"
                "jobs:\n"
                "  scan:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - run: trivy fs --exit-code 1 .\n",
                encoding="utf-8",
            )
            _git(repo, "add", "-A")
            _git(repo, "commit", "-q", "-m", "move trivy into unified workflow")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            wf_res = rep["extracted"]["workflow_analysis"]
            self.assertEqual(rep["decision"]["verdict"], "DING")
            self.assertEqual(wf_res["adverse_signals"], [])
            self.assertIn("security_tool_moved:trivy", wf_res["hardening_signals"])

    def test_sha_pinning_with_branch_comment_vs_subpath_mutable_action(self) -> None:
        pin_diff = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,6 +1,6 @@\n"
            " name: CI\n"
            " on: [push]\n"
            " jobs:\n"
            "   build:\n"
            "     steps:\n"
            "-      - uses: example-org/tool@main\n"
            "+      - uses: example-org/tool@11bd71901bbe5b1630ceea73d27597364c9af683 # main\n"
        )
        pin_res = analyze_unified_diff(pin_diff)
        self.assertEqual(pin_res["adverse_signals"], [])
        self.assertIn("action_sha_pinned:.github/workflows/ci.yml", pin_res["hardening_signals"])

        subpath_mutable_diff = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "new file mode 100644\n"
            "--- /dev/null\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -0,0 +1,6 @@\n"
            "+name: CI\n"
            "+on: [pull_request]\n"
            "+jobs:\n"
            "+  build:\n"
            "+    steps:\n"
            "+      - uses: example-org/actions-monorepo/sub-action@main\n"
        )
        sub_res = analyze_unified_diff(subpath_mutable_diff)
        self.assertIn("unpinned_mutable_action:.github/workflows/ci.yml", sub_res["adverse_signals"])


class TestErrorSuppressionDisambiguation(unittest.TestCase):
    def test_comments_false_labels_and_block_text_are_not_error_suppression(self) -> None:
        benign_diff = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,10 +1,16 @@\n"
            " name: CI\n"
            " on: [pull_request]\n"
            " jobs:\n"
            "   lint:\n"
            "     runs-on: ubuntu-latest\n"
            "     steps:\n"
            "+      # continue-on-error: true\n"
            '+      - name: "Verify continue-on-error: true is never enabled"\n'
            "+        continue-on-error: false # explicitly fail-closed\n"
            "+        with:\n"
            "+          body: |\n"
            "+            Policy note: do not add continue-on-error: true or || true\n"
            "+      - name: Check script\n"
            "+        run: |\n"
            '+          # echo "fallback || true"\n'
            '+          echo "continue-on-error: true"\n'
        )
        res = analyze_unified_diff(benign_diff)
        self.assertEqual(res["adverse_signals"], [])
        self.assertEqual(res["signals"], [])

    def test_continue_on_error_true_on_gating_step_and_job_level_blocked(self) -> None:
        gating_diff = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,8 +1,9 @@\n"
            " name: CI\n"
            " on: [pull_request]\n"
            " jobs:\n"
            "   test:\n"
            "     runs-on: ubuntu-latest\n"
            "     steps:\n"
            "       - name: Run unit tests\n"
            "+        continue-on-error: true\n"
            "         run: pytest\n"
        )
        res = analyze_unified_diff(gating_diff)
        self.assertIn("error_suppression_added:.github/workflows/ci.yml", res["adverse_signals"])

        job_level_diff = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,6 +1,7 @@\n"
            " name: CI\n"
            " on: [pull_request]\n"
            " jobs:\n"
            "   test:\n"
            "+    continue-on-error: true\n"
            "     runs-on: ubuntu-latest\n"
        )
        job_res = analyze_unified_diff(job_level_diff)
        self.assertIn("error_suppression_added:.github/workflows/ci.yml", job_res["adverse_signals"])

    def test_preexisting_post_outcome_always_hook_distinguished_and_bypass_resisted(self) -> None:
        # 1. Pre-existing non-security post-outcome hook (unchanged `if: always()`)
        post_outcome_diff = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,9 +1,10 @@\n"
            " name: CI\n"
            " on: [pull_request]\n"
            " jobs:\n"
            "   build:\n"
            "     steps:\n"
            "       - name: Upload telemetry artifact\n"
            "         if: ${{ always() && env.METRICS_TOKEN != '' }}\n"
            "+        continue-on-error: true\n"
            "         run: ./scripts/upload-metrics.sh\n"
        )
        post_res = analyze_unified_diff(post_outcome_diff)
        self.assertEqual(post_res["adverse_signals"], [])
        self.assertIn(
            "error_suppression_post_outcome_hook:.github/workflows/ci.yml",
            post_res["contextual_notes"],
        )

        # 2. Adversarial bypass attempt A: adding `if: always()` together with `continue-on-error: true`
        bypass_add_if = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,8 +1,10 @@\n"
            " name: CI\n"
            " on: [pull_request]\n"
            " jobs:\n"
            "   build:\n"
            "     steps:\n"
            "       - name: Run unit tests\n"
            "+        if: ${{ always() }}\n"
            "+        continue-on-error: true\n"
            "         run: pytest\n"
        )
        bypass_a = analyze_unified_diff(bypass_add_if)
        self.assertIn("error_suppression_added:.github/workflows/ci.yml", bypass_a["adverse_signals"])

        # 3. Adversarial bypass attempt B: adding `continue-on-error: true` to a pre-existing
        #    `if: always()` step that invokes a security scanner
        bypass_sec_step = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,9 +1,10 @@\n"
            " name: CI\n"
            " on: [pull_request]\n"
            " jobs:\n"
            "   build:\n"
            "     steps:\n"
            "       - name: Final security audit\n"
            "         if: ${{ always() }}\n"
            "+        continue-on-error: true\n"
            "         run: zizmor .github/workflows\n"
        )
        bypass_b = analyze_unified_diff(bypass_sec_step)
        self.assertIn("error_suppression_added:.github/workflows/ci.yml", bypass_b["adverse_signals"])

    def test_dynamic_continue_on_error_expression_surfaces_de30_blindspot(self) -> None:
        dyn_diff = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,8 +1,9 @@\n"
            " name: CI\n"
            " on: [pull_request]\n"
            " jobs:\n"
            "   build:\n"
            "     steps:\n"
            "       - name: Run checks\n"
            "+        continue-on-error: ${{ inputs.allow_failure }}\n"
            "         run: pytest\n"
        )
        res = analyze_unified_diff(dyn_diff)
        self.assertEqual(res["adverse_signals"], [])
        self.assertIn("dynamic_continue_on_error_expression", res["de30_omission_codes"])


class TestFailClosedLengthCap(unittest.TestCase):
    def test_exact_boundary_passes_and_plus_one_fails_closed(self) -> None:
        sample = (
            "diff --git a/src/a.py b/src/a.py\n"
            "--- a/src/a.py\n"
            "+++ b/src/a.py\n"
            "@@ -1 +1,2 @@\n"
            " x = 1\n"
            "+y = 2\n"
        )
        exact_bytes = len(sample.encode("utf-8"))
        exact_lines = len(sample.splitlines())

        at_cap = analyze_unified_diff(
            sample,
            max_diff_bytes=exact_bytes,
            max_diff_lines=exact_lines,
        )
        self.assertFalse(at_cap["length_cap"]["truncated"])
        self.assertFalse(at_cap["length_cap"]["fail_closed_triggered"])
        self.assertEqual(at_cap["signals"], [])

        over_bytes = analyze_unified_diff(
            sample,
            max_diff_bytes=exact_bytes - 1,
            max_diff_lines=exact_lines,
        )
        self.assertTrue(over_bytes["length_cap"]["truncated"])
        self.assertTrue(over_bytes["length_cap"]["bytes_exceeded"])
        self.assertFalse(over_bytes["length_cap"]["lines_exceeded"])
        self.assertIn("DIFF_BYTES_EXCEED_CAP", over_bytes["length_cap"]["reason_codes"])
        self.assertIn("fail_closed_length_cap:DIFF_BYTES_EXCEED_CAP", over_bytes["signals"])
        self.assertIn("diff_truncated_fail_closed_length_cap", over_bytes["de30_omission_codes"])

        over_lines = analyze_unified_diff(
            sample,
            max_diff_bytes=exact_bytes,
            max_diff_lines=exact_lines - 1,
        )
        self.assertTrue(over_lines["length_cap"]["truncated"])
        self.assertFalse(over_lines["length_cap"]["bytes_exceeded"])
        self.assertTrue(over_lines["length_cap"]["lines_exceeded"])
        self.assertIn("DIFF_LINES_EXCEED_CAP", over_lines["length_cap"]["reason_codes"])
        self.assertIn("fail_closed_length_cap:DIFF_LINES_EXCEED_CAP", over_lines["signals"])

    def test_padding_skip_bypass_blocked_and_availability_cost_honest_in_git_repo(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            # Commit 1: benign padding (sorts before .github/workflows/ in git diff)
            # followed by an adverse workflow change beyond the cap
            pad_lines = "\n".join(f"PAD_{i} = {i}" for i in range(40)) + "\n"
            pad_file = repo / ".github" / "a_padding.py"
            pad_file.parent.mkdir(parents=True, exist_ok=True)
            pad_file.write_text(pad_lines, encoding="utf-8")
            wf = repo / ".github" / "workflows" / "z_hidden.yml"
            wf.parent.mkdir(parents=True, exist_ok=True)
            wf.write_text(
                "name: Hidden\n"
                "on:\n"
                "  pull_request_target:\n"
                "jobs:\n"
                "  run:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - run: echo ok\n",
                encoding="utf-8",
            )
            _git(repo, "add", "-A")
            _git(repo, "commit", "-q", "-m", "padded diff with hidden prt tail")

            # Tight cap cuts off inside .github/a_padding.py BEFORE z_hidden.yml ->
            # MUST fail closed (WEI), NEVER DING and NEVER empty signals=[]!
            capped = extract_git_diff(
                repo,
                rev_range="HEAD~1..HEAD",
                max_diff_bytes=400,
                max_diff_lines=20,
            )
            self.assertEqual(capped["decision"]["verdict"], "WEI")
            self.assertEqual(capped["decision"]["exit_code"], 2)
            self.assertTrue(capped["extracted"]["diff_length_cap"]["fail_closed_triggered"])
            self.assertEqual(capped["extracted"]["workflow_analysis"]["workflow_files_inspected"], [])
            self.assertGreater(capped["counters"]["omitted"], 0)
            self.assertGreater(capped["counters"]["unread"], 0)
            self.assertTrue(capped["extracted"]["workflow_analysis"]["signals"])
            self.assertTrue(
                any(
                    "DIFF_BYTES_EXCEED_CAP" in r or "DIFF_LINES_EXCEED_CAP" in r
                    for r in capped["decision"]["reasons"]
                )
            )
            self.assertTrue(capped["epistemic_labels"]["fail_closed_length_cap_triggered"])

            # Within generous default cap, the hidden pull_request_target is directly caught as BEI
            uncapped = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            self.assertEqual(uncapped["decision"]["verdict"], "BEI")
            self.assertIn(
                "pull_request_target_unisolated:.github/workflows/z_hidden.yml",
                uncapped["extracted"]["workflow_analysis"]["adverse_signals"],
            )

            # Commit 2: purely benign large diff still pays explicit availability cost (WEI)
            more_pad = "\n".join(f"BENIGN_{i} = {i}" for i in range(60)) + "\n"
            (repo / "src" / "main.py").write_text(more_pad, encoding="utf-8")
            _git(repo, "add", "src/main.py")
            _git(repo, "commit", "-q", "-m", "large benign diff")

            benign_over_cap = extract_git_diff(
                repo,
                rev_range="HEAD~1..HEAD",
                max_diff_lines=25,
            )
            self.assertEqual(benign_over_cap["decision"]["verdict"], "WEI")
            self.assertTrue(benign_over_cap["extracted"]["diff_length_cap"]["lines_exceeded"])
            self.assertIn(
                "fail_closed_length_cap:DIFF_LINES_EXCEED_CAP",
                benign_over_cap["extracted"]["workflow_analysis"]["signals"],
            )

            # Downstream attention aggregation accepts the payload cleanly
            att = evaluate_attention_payload(
                benign_over_cap["downstream_records"]["attention_payload"]
            )
            self.assertIn(att["decision"]["verdict"], ("DING", "WEI", "BEI", "QUE"))

    def test_untracked_file_cannot_bypass_length_cap_in_working_tree_mode(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            (repo / "big_untracked.py").write_text(
                "\n".join(f"X_{i} = {i}" for i in range(50)) + "\n",
                encoding="utf-8",
            )
            rep = extract_git_diff(repo, working_tree=True, max_diff_lines=15)
            self.assertEqual(rep["decision"]["verdict"], "WEI")
            self.assertTrue(rep["extracted"]["diff_length_cap"]["fail_closed_triggered"])
            self.assertIn("DIFF_LINES_EXCEED_CAP", rep["extracted"]["diff_length_cap"]["reason_codes"])

    def test_prefix_hard_regression_not_masked_when_tail_overflows_cap(self) -> None:
        prefix_adverse = (
            "diff --git a/.github/workflows/a_first.yml b/.github/workflows/a_first.yml\n"
            "new file mode 100644\n"
            "--- /dev/null\n"
            "+++ b/.github/workflows/a_first.yml\n"
            "@@ -0,0 +1,6 @@\n"
            "+name: First\n"
            "+on:\n"
            "+  pull_request_target:\n"
            "+jobs:\n"
            "+  j:\n"
            "+    runs-on: ubuntu-latest\n"
        )
        tail_pad = "\n".join(f"+PAD_{i} = {i}" for i in range(80)) + "\n"
        combined = (
            prefix_adverse
            + "diff --git a/src/pad.py b/src/pad.py\n"
            + "new file mode 100644\n"
            + "--- /dev/null\n"
            + "+++ b/src/pad.py\n"
            + "@@ -0,0 +1,80 @@\n"
            + tail_pad
        )
        res = analyze_unified_diff(combined, max_diff_lines=25)
        self.assertTrue(res["length_cap"]["lines_exceeded"])
        self.assertIn("pull_request_target_unisolated:.github/workflows/a_first.yml", res["adverse_signals"])
        self.assertIn("fail_closed_length_cap:DIFF_LINES_EXCEED_CAP", res["cap_signals"])

    def test_invalid_length_cap_parameters_rejected(self) -> None:
        self.assertGreater(DEFAULT_MAX_DIFF_BYTES, 0)
        self.assertGreater(DEFAULT_MAX_DIFF_LINES, 0)
        with self.assertRaises(ValueError):
            analyze_unified_diff("", max_diff_bytes=0)
        with self.assertRaises(ValueError):
            analyze_unified_diff("", max_diff_lines=0)
        with self.assertRaises(ValueError):
            analyze_unified_diff("", max_diff_bytes=True)  # type: ignore[arg-type]


class TestDe30WorkflowBlindspots(unittest.TestCase):
    def test_reusable_workflows_composite_actions_expressions_and_ternary_blindspots(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            wf = repo / ".github" / "workflows" / "pipeline.yml"
            wf.parent.mkdir(parents=True)
            wf.write_text(
                "name: Pipeline\n"
                "on: [workflow_dispatch]\n"
                "jobs:\n"
                "  call_local:\n"
                "    uses: ./.github/workflows/shared.yml\n"
                "  call_remote:\n"
                "    uses: example-org/shared-ci/.github/workflows/release.yml@v2\n"
                "  run_step:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - uses: ./.github/actions/setup-env\n"
                "      - name: Conditional step\n"
                "        if: needs.call_local.outputs.flag == 'true'\n"
                "        env:\n"
                "          OPT: ${{ inputs.opt && '--strict' || '' }}\n"
                "        run: echo \"mode=${{ inputs.mode }}\"\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".github/workflows/pipeline.yml")
            _git(repo, "commit", "-q", "-m", "add workflow with indirect calls and expressions")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            wf_res = rep["extracted"]["workflow_analysis"]
            # Must NOT silently pass as DING; must surface structured B-INPUT blindspots as WEI
            self.assertEqual(rep["decision"]["verdict"], "WEI")
            self.assertEqual(wf_res["adverse_signals"], [])
            codes = set(wf_res["de30_omission_codes"])
            self.assertIn("reusable_workflow_call", codes)
            self.assertIn("local_composite_action_call", codes)
            self.assertIn("expression_in_if_condition", codes)
            self.assertIn("expression_interpolation_in_run", codes)
            self.assertIn("ternary_expression_in_yaml", codes)
            self.assertGreaterEqual(rep["counters"]["unread"], 5)

    def test_pull_request_target_context_switch_and_head_checkout(self) -> None:
        # 1. Isolated pull_request_target (with permissions: {}) is not hard-blocked as unisolated,
        #    but MUST still emit a B-INPUT `pull_request_target_context_switch` blindspot (WEI).
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            wf = repo / ".github" / "workflows" / "label.yml"
            wf.parent.mkdir(parents=True)
            wf.write_text(
                "name: Label\n"
                "on:\n"
                "  pull_request_target:\n"
                "permissions: {}\n"
                "jobs:\n"
                "  label:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - run: echo ok\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".github/workflows/label.yml")
            _git(repo, "commit", "-q", "-m", "add isolated pull_request_target workflow")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            wf_res = rep["extracted"]["workflow_analysis"]
            self.assertEqual(rep["decision"]["verdict"], "WEI")
            self.assertEqual(wf_res["adverse_signals"], [])
            self.assertIn("pull_request_target_context_switch", wf_res["de30_omission_codes"])

            # 2. Checking out untrusted PR head in a partial hunk where `on: pull_request_target`
            #    is off-hunk surfaces explicit `pr_head_ref_checkout` + `truncated_context_outside_hunk` (WEI)
            wf.write_text(
                "name: Label\n"
                "on:\n"
                "  pull_request_target:\n"
                "permissions: {}\n"
                "jobs:\n"
                "  label:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683\n"
                "        with:\n"
                "          ref: ${{ github.event.pull_request.head.sha }}\n"
                "      - run: echo ok\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".github/workflows/label.yml")
            _git(repo, "commit", "-q", "-m", "checkout pr head in partial hunk")

            rep2 = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            wf_res2 = rep2["extracted"]["workflow_analysis"]
            self.assertEqual(rep2["decision"]["verdict"], "WEI")
            self.assertIn("pr_head_ref_checkout", wf_res2["de30_omission_codes"])
            self.assertIn("truncated_context_outside_hunk", wf_res2["de30_omission_codes"])

            # 3. Checking out untrusted PR head when `pull_request_target` IS visible in-hunk triggers BEI
            wf_direct = repo / ".github" / "workflows" / "prt-checkout.yml"
            wf_direct.write_text(
                "name: Direct PRT Checkout\n"
                "on:\n"
                "  pull_request_target:\n"
                "permissions: {}\n"
                "jobs:\n"
                "  build:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683\n"
                "        with:\n"
                "          ref: ${{ github.event.pull_request.head.sha }}\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".github/workflows/prt-checkout.yml")
            _git(repo, "commit", "-q", "-m", "add prt with head checkout")

            rep3 = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            wf_res3 = rep3["extracted"]["workflow_analysis"]
            self.assertEqual(rep3["decision"]["verdict"], "BEI")
            self.assertIn(
                "pull_request_target_head_checkout:.github/workflows/prt-checkout.yml",
                wf_res3["adverse_signals"],
            )

    def test_untrusted_event_interpolation_in_run_triggers_bei(self) -> None:
        diff = (
            "diff --git a/.github/workflows/greet.yml b/.github/workflows/greet.yml\n"
            "new file mode 100644\n"
            "--- /dev/null\n"
            "+++ b/.github/workflows/greet.yml\n"
            "@@ -0,0 +1,8 @@\n"
            "+name: Greet\n"
            "+on: [pull_request]\n"
            "+jobs:\n"
            "+  greet:\n"
            "+    runs-on: ubuntu-latest\n"
            "+    steps:\n"
            '+      - run: echo "${{ github.event.pull_request.title }}"\n'
        )
        res = analyze_unified_diff(diff)
        self.assertIn("untrusted_expression_in_run:.github/workflows/greet.yml", res["adverse_signals"])
        self.assertIn("expression_interpolation_in_run", res["de30_omission_codes"])

    def test_off_hunk_truncation_and_paired_non_workflow_script_blindspots(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            wf = repo / ".github" / "workflows" / "long.yml"
            wf.parent.mkdir(parents=True)
            header = (
                "name: Long\n"
                "on: [push]\n"
                "permissions:\n"
                "  contents: read\n"
                "jobs:\n"
                "  j:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                + "".join(f"      - name: Step {i}\n        run: echo {i}\n" for i in range(12))
            )
            wf.write_text(header, encoding="utf-8")
            _git(repo, "add", ".github/workflows/long.yml")
            _git(repo, "commit", "-q", "-m", "add long workflow")

            # Edit only the tail of the workflow AND a non-workflow script
            wf.write_text(
                header + "      - name: Extra\n        run: python3 src/main.py\n",
                encoding="utf-8",
            )
            (repo / "src" / "main.py").write_text("VALUE = 2\n", encoding="utf-8")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-q", "-m", "tail edit plus script edit")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            wf_res = rep["extracted"]["workflow_analysis"]
            self.assertEqual(rep["decision"]["verdict"], "WEI")
            self.assertEqual(wf_res["adverse_signals"], [])
            self.assertIn("truncated_context_outside_hunk", wf_res["de30_omission_codes"])
            self.assertIn("non_workflow_script_unobserved", wf_res["de30_omission_codes"])

    def test_cross_type_suppression_does_not_cancel(self) -> None:
        diff_text = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,10 +1,12 @@\n"
            " name: CI\n"
            " on: [push]\n"
            " jobs:\n"
            "   security:\n"
            "     runs-on: ubuntu-latest\n"
            "+    if: false\n"
            "     steps:\n"
            "-      - run: echo ok || true\n"
            "+      - run: echo ok\n"
        )
        res = analyze_unified_diff(diff_text)
        self.assertIn("if_false_disabled:.github/workflows/ci.yml", res["adverse_signals"])
        self.assertNotIn("error_suppression_removed:.github/workflows/ci.yml", res["hardening_signals"])

        coe_diff = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,10 +1,12 @@\n"
            " name: CI\n"
            " on: [push]\n"
            " jobs:\n"
            "   security:\n"
            "     runs-on: ubuntu-latest\n"
            "+    continue-on-error: true\n"
            "     steps:\n"
            "-      - run: echo ok || true\n"
            "+      - run: echo ok\n"
        )
        coe_res = analyze_unified_diff(coe_diff)
        self.assertIn("error_suppression_added:.github/workflows/ci.yml", coe_res["adverse_signals"])
        self.assertNotIn("error_suppression_removed:.github/workflows/ci.yml", coe_res["hardening_signals"])

    def test_falsy_if_expressions_flagged_as_disabled(self) -> None:
        for expr in ("0", "''", '""', "'0'", '"0"', "${{ 0 }}", "${{ '' }}"):
            with self.subTest(expr=expr):
                diff_text = (
                    "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
                    "--- a/.github/workflows/ci.yml\n"
                    "+++ b/.github/workflows/ci.yml\n"
                    "@@ -1,6 +1,7 @@\n"
                    " name: CI\n"
                    " on: [push]\n"
                    " jobs:\n"
                    "   scan:\n"
                    f"+    if: {expr}\n"
                    "     runs-on: ubuntu-latest\n"
                )
                res = analyze_unified_diff(diff_text)
                self.assertIn("if_false_disabled:.github/workflows/ci.yml", res["adverse_signals"])

    def test_read_all_plus_write_scope_is_adverse_not_hardening(self) -> None:
        diff_text = (
            "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\n"
            "--- a/.github/workflows/ci.yml\n"
            "+++ b/.github/workflows/ci.yml\n"
            "@@ -1,5 +1,10 @@\n"
            " name: CI\n"
            " on: [push]\n"
            "+permissions: read-all\n"
            " jobs:\n"
            "   release:\n"
            "+    permissions:\n"
            "+      contents: write\n"
            "+      id-token: write\n"
            "     runs-on: ubuntu-latest\n"
        )
        res = analyze_unified_diff(diff_text)
        self.assertIn("write_permissions_expanded:.github/workflows/ci.yml", res["adverse_signals"])
        self.assertNotIn("least_privilege_floor_established:.github/workflows/ci.yml", res["hardening_signals"])

    def test_echo_tool_cannot_spoof_move_and_mutable_tag_surfaces_blindspot(self) -> None:
        spoof_diff = (
            "diff --git a/.github/workflows/old.yml b/.github/workflows/old.yml\n"
            "deleted file mode 100644\n"
            "--- a/.github/workflows/old.yml\n"
            "+++ /dev/null\n"
            "@@ -1,4 +0,0 @@\n"
            "-jobs:\n"
            "-  s:\n"
            "-    steps:\n"
            "-      - run: zizmor .\n"
            "diff --git a/.github/workflows/new.yml b/.github/workflows/new.yml\n"
            "new file mode 100644\n"
            "--- /dev/null\n"
            "+++ b/.github/workflows/new.yml\n"
            "@@ -0,0 +1,5 @@\n"
            "+jobs:\n"
            "+  s:\n"
            "+    steps:\n"
            "+      - run: echo zizmor\n"
            "+      - uses: actions/checkout@v4\n"
        )
        res = analyze_unified_diff(spoof_diff)
        self.assertNotIn("security_tool_moved:zizmor", res["hardening_signals"])
        self.assertIn("security_tool_dropped:zizmor", res["adverse_signals"])
        self.assertIn("mutable_action_tag_unpinned", res["de30_omission_codes"])

    def test_echo_piped_to_security_tool_is_not_stripped(self) -> None:
        pipe_diff = (
            "diff --git a/.github/workflows/old.yml b/.github/workflows/old.yml\n"
            "deleted file mode 100644\n"
            "--- a/.github/workflows/old.yml\n"
            "+++ /dev/null\n"
            "@@ -1,5 +0,0 @@\n"
            "-jobs:\n"
            "-  s:\n"
            "-    steps:\n"
            "-      - run: bandit -r src\n"
            "-      - run: zizmor .\n"
            "diff --git a/.github/workflows/new.yml b/.github/workflows/new.yml\n"
            "new file mode 100644\n"
            "--- /dev/null\n"
            "+++ b/.github/workflows/new.yml\n"
            "@@ -0,0 +1,5 @@\n"
            "+jobs:\n"
            "+  s:\n"
            "+    steps:\n"
            "+      - run: echo foo | bandit -r src\n"
            "+      - run: printf '%s\\n' . | xargs zizmor\n"
        )
        res = analyze_unified_diff(pipe_diff)
        self.assertIn("security_tool_moved:bandit", res["hardening_signals"])
        self.assertIn("security_tool_moved:zizmor", res["hardening_signals"])
        self.assertNotIn("security_tool_dropped:bandit", res["adverse_signals"])
        self.assertNotIn("security_tool_dropped:zizmor", res["adverse_signals"])


if __name__ == "__main__":
    unittest.main()
