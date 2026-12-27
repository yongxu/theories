"""Focused tests for `mirror.guards.workflow_lattice` and `mirror workflow-lattice`.

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
All tests are 100% self-contained and offline.
"""

from __future__ import annotations

import ast
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

from mirror import cli
from mirror.guards import workflow_lattice as wl

PINNED_CHECKOUT = "actions/checkout@de0fac2e4500dabe0009e67214ff5f5447ce83dd"
PINNED_SCRIPT = "actions/github-script@3a2844b7e9c422d3c10d287c895573f7108da1b3"
PINNED_SCORECARD = "ossf/scorecard-action@0864cf19026789058feabb7e87baa5f140aac736"


def _run_git(repo: Path, *args: str) -> None:
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": str(repo),
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
    }
    proc = subprocess.run(
        ["git", "-C", str(repo), *args],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {proc.stderr}")


def _finding_kinds(report: dict) -> list[str]:
    return [f["kind"] for f in report["findings"]]


class WorkflowLatticeHygieneTests(unittest.TestCase):
    def test_stdlib_only_zero_floats_zero_bare_asserts(self) -> None:
        stdlib_names = getattr(sys, "stdlib_module_names", frozenset())
        target = Path(wl.__file__)
        source = target.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(target))
        asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [
            n.lineno
            for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, float)
        ]
        float_calls = [
            n.lineno
            for n in ast.walk(tree)
            if isinstance(n, ast.Call)
            and isinstance(n.func, ast.Name)
            and n.func.id == "float"
        ]
        self.assertEqual(asserts, [])
        self.assertEqual(floats, [])
        self.assertEqual(float_calls, [])
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertIn(alias.name.split(".")[0], stdlib_names)
            elif isinstance(node, ast.ImportFrom) and node.level == 0:
                self.assertIn((node.module or "").split(".")[0], stdlib_names)

    def test_standard_de30_omissions_always_present(self) -> None:
        report = wl.compare_workflow_trees({}, {})
        self.assertEqual(report["schema"], "open-mirror-workflow-lattice/v1")
        self.assertEqual(report["verdict"], wl.VERDICT_CLEAN)
        self.assertEqual(report["exit_code"], 0)
        codes = {o["code"] for o in report["de30_omissions"]}
        self.assertIn("RUN_SHELL_BODIES_OPAQUE", codes)
        self.assertIn("EXTERNAL_ACTIONS_OPAQUE", codes)
        self.assertIn("RUNTIME_ORG_DEFAULTS_UNKNOWN", codes)


class PermissionLatticeTransitionTests(unittest.TestCase):
    def test_hardening_implicit_to_explicit_with_write_scopes_has_zero_false_alarms(self) -> None:
        before = {
            ".github/workflows/publish.yml": f"""name: Publish
on: [push]
jobs:
  publish:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
      - run: echo publish
""",
        }
        after = {
            ".github/workflows/publish.yml": f"""name: Publish
on: [push]
permissions:
  contents: read
  packages: write
  pull-requests: write
jobs:
  publish:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
      - run: echo publish
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_HARDENING_ONLY)
        self.assertEqual(report["exit_code"], 0)
        kinds = _finding_kinds(report)
        self.assertIn("HARDENING_NARROWED", kinds)
        self.assertNotIn("PERMISSION_EXPANDED", kinds)
        pt = report["facts"]["permission_transitions"][0]
        self.assertEqual(pt["before"]["kind"], wl.KIND_IMPLICIT_DEFAULT)
        self.assertEqual(pt["after"]["kind"], wl.KIND_EXPLICIT_MAP)
        self.assertEqual(pt["retained_write_scopes"], ["packages", "pull-requests"])
        self.assertIn("独 ⊭", report["normative_notice"])

    def test_read_all_to_scoped_read_is_hardening(self) -> None:
        before = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions: read-all
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - run: echo ok
""",
        }
        after = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions:
  contents: read
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - run: echo ok
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_HARDENING_ONLY)
        self.assertNotIn("PERMISSION_EXPANDED", _finding_kinds(report))

    def test_true_permission_expansions_detected(self) -> None:
        cases = [
            (
                "read_to_write",
                "permissions:\n  contents: read\n",
                "permissions:\n  contents: write\n",
                "explicit_scope_expanded",
            ),
            (
                "empty_to_contents_write",
                "permissions: {}\n",
                "permissions:\n  contents: write\n",
                "explicit_scope_expanded",
            ),
            (
                "explicit_to_implicit",
                "permissions:\n  contents: read\n",
                "",
                "explicit_map_to_implicit_default",
            ),
            (
                "read_all_to_write_all",
                "permissions: read-all\n",
                "permissions: write-all\n",
                "read_all_to_write_all",
            ),
            (
                "implicit_to_write_all",
                "",
                "permissions: write-all\n",
                "implicit_default_to_write_all",
            ),
            (
                "empty_to_read",
                "permissions: {}\n",
                "permissions:\n  issues: read\n",
                "explicit_scope_expanded",
            ),
        ]
        for label, b_perm, a_perm, expected_reason in cases:
            with self.subTest(case=label):
                b_doc = f"name: T\non: push\n{b_perm}jobs:\n  build:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo hi\n"
                a_doc = f"name: T\non: push\n{a_perm}jobs:\n  build:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo hi\n"
                report = wl.compare_workflow_trees(
                    {".github/workflows/t.yml": b_doc},
                    {".github/workflows/t.yml": a_doc},
                )
                self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
                self.assertEqual(report["exit_code"], 1)
                exp = [f for f in report["findings"] if f["kind"] == "PERMISSION_EXPANDED"]
                self.assertEqual(len(exp), 1)
                self.assertEqual(exp[0]["reason"], expected_reason)

    def test_removing_job_override_under_broader_workflow_expands(self) -> None:
        before = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions:
  contents: write
jobs:
  lint:
    permissions:
      contents: read
    runs-on: ubuntu-latest
    steps:
      - run: echo lint
""",
        }
        after = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions:
  contents: write
jobs:
  lint:
    runs-on: ubuntu-latest
    steps:
      - run: echo lint
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        exp = [f for f in report["findings"] if f["kind"] == "PERMISSION_EXPANDED"]
        self.assertEqual(len(exp), 1)
        self.assertEqual(exp[0]["job"], "lint")


class InventoryActionsAndGatesTests(unittest.TestCase):
    def test_workflow_deleted_and_job_deleted(self) -> None:
        before = {
            ".github/workflows/keep.yml": """name: Keep
on: push
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - run: echo test
  security:
    runs-on: ubuntu-latest
    steps:
      - run: echo scan
""",
            ".github/workflows/gone.yml": """name: Gone
on: pull_request
jobs:
  check:
    runs-on: ubuntu-latest
    steps:
      - run: echo check
""",
        }
        after = {
            ".github/workflows/keep.yml": """name: Keep
on: push
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - run: echo test
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        kinds = _finding_kinds(report)
        self.assertIn("WORKFLOW_DELETED", kinds)
        self.assertIn("JOB_DELETED", kinds)
        self.assertEqual(report["facts"]["workflows_deleted"], [".github/workflows/gone.yml"])

    def test_added_workflow_high_privilege_surfaces(self) -> None:
        after = {
            ".github/workflows/prt.yml": f"""name: PRT
on:
  pull_request_target:
    types: [opened]
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
            ".github/workflows/wall.yml": f"""name: WriteAll
on: push
permissions: write-all
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
        }
        report = wl.compare_workflow_trees({}, after)
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        hp = [f for f in report["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        reasons = {f["reason"] for f in hp}
        self.assertEqual(
            reasons,
            {"pull_request_target_with_implicit_default", "write_all_permissions"},
        )

    def test_added_workflow_and_job_explicit_write_scopes_flagged(self) -> None:
        after_wf = {
            ".github/workflows/release.yml": f"""name: Release
on: push
permissions:
  contents: write
  id-token: write
jobs:
  publish:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
        }
        rep_wf = wl.compare_workflow_trees({}, after_wf)
        self.assertEqual(rep_wf["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        hp_wf = [f for f in rep_wf["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        self.assertEqual(len(hp_wf), 1)
        self.assertEqual(hp_wf[0]["severity"], "adverse")
        self.assertEqual(hp_wf[0]["reason"], "explicit_write_permissions")
        self.assertEqual(hp_wf[0]["write_scopes"], ["contents", "id-token"])

        before_job = {
            ".github/workflows/ci.yml": f"""name: CI
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
        }
        after_job = {
            ".github/workflows/ci.yml": f"""name: CI
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
  comment:
    runs-on: ubuntu-latest
    permissions:
      pull-requests: write
    steps:
      - uses: {PINNED_CHECKOUT}
""",
        }
        rep_job = wl.compare_workflow_trees(before_job, after_job)
        self.assertEqual(rep_job["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        hp_job = [f for f in rep_job["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        self.assertEqual(len(hp_job), 1)
        self.assertEqual(hp_job[0]["severity"], "adverse")
        self.assertEqual(hp_job[0]["job"], "comment")
        self.assertEqual(hp_job[0]["reason"], "explicit_write_permissions")
        self.assertEqual(hp_job[0]["write_scopes"], ["pull-requests"])

    def test_continue_on_error_expression_true_triggers_gate_weakened(self) -> None:
        before = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - name: Check
        run: pytest
""",
        }
        after = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    continue-on-error: ${{ true }}
    runs-on: ubuntu-latest
    steps:
      - name: Check
        continue-on-error: ${{ TRUE }}
        run: pytest
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        reasons = [f["reason"] for f in report["findings"] if f["kind"] == "GATE_WEAKENED"]
        self.assertIn("job_continue_on_error_enabled", reasons)
        self.assertIn("step_continue_on_error_enabled", reasons)

    def test_explicit_block_scalar_indentation_indicator_parsed(self) -> None:
        doc = f"""name: IndentedBlock
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
      - name: Literal with explicit indent
        run: |2
            indented_first_line && ok
          back_to_indicator_level * {{ "k": 1 }}
      - name: Folded with explicit indent and strip
        env:
          MSG: >2-
              first indented
            second at base
        run: echo done
"""
        report = wl.compare_workflow_trees(
            {".github/workflows/block.yml": doc},
            {".github/workflows/block.yml": doc + "# comment\n"},
        )
        self.assertEqual(report["verdict"], wl.VERDICT_CLEAN)
        self.assertEqual(report["facts"]["parse_limitations"], [])

    def test_new_unpinned_action_flagged_and_existing_unchanged_silent(self) -> None:
        before = {
            ".github/workflows/ci.yml": f"""name: CI
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: ./local-action
      - uses: {PINNED_SCRIPT}
""",
        }
        # Only a comment changed; pre-existing unpinned action stays silent.
        after_same = {
            ".github/workflows/ci.yml": before[".github/workflows/ci.yml"] + "# harmless comment\n",
        }
        rep_same = wl.compare_workflow_trees(before, after_same)
        self.assertEqual(rep_same["verdict"], wl.VERDICT_CLEAN)
        self.assertNotIn("NEW_UNPINNED_ACTION", _finding_kinds(rep_same))

        # Adding a new unpinned uses: fires NEW_UNPINNED_ACTION.
        after_new = {
            ".github/workflows/ci.yml": before[".github/workflows/ci.yml"]
            + "      - uses: some-org/risky-action@main\n",
        }
        rep_new = wl.compare_workflow_trees(before, after_new)
        self.assertEqual(rep_new["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        unpinned = [f for f in rep_new["findings"] if f["kind"] == "NEW_UNPINNED_ACTION"]
        self.assertEqual(len(unpinned), 1)
        self.assertEqual(unpinned[0]["uses"], "some-org/risky-action@main")

    def test_gate_weakened_on_existing_job_and_step(self) -> None:
        before = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - id: tests
        name: Run tests
        run: pytest
      - name: Lint
        run: ruff check
""",
        }
        after = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    continue-on-error: true
    runs-on: ubuntu-latest
    steps:
      - id: tests
        name: Run tests
        if: false
        run: pytest
      - name: Lint
        if: ''
        run: ruff check
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        gw = [f for f in report["findings"] if f["kind"] == "GATE_WEAKENED"]
        reasons = [f["reason"] for f in gw]
        self.assertIn("job_continue_on_error_enabled", reasons)
        self.assertEqual(reasons.count("step_if_disabled"), 2)

    def test_block_scalar_shell_symbols_do_not_trigger_parse_limitation(self) -> None:
        doc = f"""name: Shell
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
      - name: Complex shell
        run: |
          cat <<EOF
          foo && bar * baz
          {{ "json": 1 }}
          EOF
          echo done
"""
        report = wl.compare_workflow_trees(
            {".github/workflows/sh.yml": doc},
            {".github/workflows/sh.yml": doc + "# comment\n"},
        )
        self.assertEqual(report["verdict"], wl.VERDICT_CLEAN)
        self.assertEqual(report["facts"]["parse_limitations"], [])


class FailClosedParseLimitationTests(unittest.TestCase):
    def test_unsupported_yaml_constructs_fail_closed(self) -> None:
        bad_cases = [
            (
                "anchor",
                "name: A\non: push\npermissions: &p\n  contents: read\n",
                "YAML_ANCHOR_UNSUPPORTED",
            ),
            (
                "alias",
                "name: A\non: push\npermissions: *p\n",
                "YAML_ALIAS_UNSUPPORTED",
            ),
            (
                "merge_key",
                "name: A\non: push\npermissions:\n  <<: *base\n",
                "YAML_MERGE_KEY_UNSUPPORTED",
            ),
            (
                "malformed_flow_mapping_unclosed",
                "name: A\non: push\npermissions: {contents: read\n",
                "MALFORMED_FLOW_MAPPING",
            ),
            (
                "malformed_flow_mapping_duplicate_key",
                "name: A\non: push\npermissions: {contents: read, contents: write}\n",
                "DUPLICATE_KEY",
            ),
            (
                "malformed_flow_mapping_merge_key",
                "name: A\non: push\npermissions: {<<: *base, contents: read}\n",
                "YAML_MERGE_KEY_UNSUPPORTED",
            ),
            (
                "malformed_flow_mapping_trailing",
                "name: A\non: push\npermissions: {contents: read} extra\n",
                "MALFORMED_FLOW_MAPPING",
            ),
            (
                "tab_indentation",
                "name: A\non: push\npermissions:\n\tcontents: read\n",
                "TAB_INDENTATION_UNSUPPORTED",
            ),
            (
                "multi_doc",
                "name: A\non: push\n---\nname: B\n",
                "MULTI_DOCUMENT_UNSUPPORTED",
            ),
            (
                "duplicate_key",
                "name: A\non: push\npermissions:\n  contents: read\n  contents: write\n",
                "DUPLICATE_KEY",
            ),
            (
                "malformed_quote",
                'name: "unterminated\non: push\n',
                "MALFORMED_QUOTE",
            ),
            (
                "invalid_permission_level",
                "name: A\non: push\npermissions:\n  contents: admin\n",
                "INVALID_PERMISSION_SCOPE_LEVEL",
            ),
        ]
        for label, yaml_text, expected_code in bad_cases:
            with self.subTest(case=label):
                report = wl.compare_workflow_trees(
                    {},
                    {".github/workflows/bad.yml": yaml_text},
                )
                self.assertEqual(report["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
                self.assertEqual(report["exit_code"], 2)
                codes = {lim["code"] for lim in report["facts"]["parse_limitations"]}
                self.assertIn(expected_code, codes)
                lim_findings = [f for f in report["findings"] if f["kind"] == "PARSE_LIMITATION"]
                self.assertGreaterEqual(len(lim_findings), 1)
                omission_codes = {o["code"] for o in report["de30_omissions"]}
                self.assertIn(f"PARSE_LIMITATION:{expected_code}", omission_codes)


class EndToEndCliTests(unittest.TestCase):
    def test_git_range_and_dir_diff_cli_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            wf_dir = repo / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            _run_git(repo, "init")
            wf_file = wf_dir / "ci.yml"
            wf_file.write_text(
                f"""name: CI
on: push
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
      - run: echo ok
""",
                encoding="utf-8",
            )
            _run_git(repo, "add", ".")
            _run_git(repo, "commit", "-m", "initial workflow")

            # Commit 2: hardening (IMPLICIT_DEFAULT -> explicit permissions with write scope)
            wf_file.write_text(
                f"""name: CI
on: push
permissions:
  contents: read
  pull-requests: write
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
      - run: echo ok
""",
                encoding="utf-8",
            )
            _run_git(repo, "add", ".")
            _run_git(repo, "commit", "-m", "harden permissions")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main(
                    ["workflow-lattice", "--repo-root", str(repo), "--range", "HEAD~1..HEAD", "--json"]
                )
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], wl.VERDICT_HARDENING_ONLY)
            self.assertEqual(payload["mode"], "git_range")
            self.assertNotIn("PERMISSION_EXPANDED", _finding_kinds(payload))

            # Commit 3: expand contents: read -> write
            wf_file.write_text(
                f"""name: CI
on: push
permissions:
  contents: write
  pull-requests: write
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
      - run: echo ok
""",
                encoding="utf-8",
            )
            _run_git(repo, "add", ".")
            _run_git(repo, "commit", "-m", "expand contents")

            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = cli.main(
                    ["workflow-lattice", "--repo-root", str(repo), "--range", "HEAD~1..HEAD", "--json"]
                )
            self.assertEqual(rc2, 1)
            payload2 = json.loads(buf2.getvalue())
            self.assertEqual(payload2["verdict"], wl.VERDICT_REVIEW_REQUIRED)
            self.assertIn("PERMISSION_EXPANDED", _finding_kinds(payload2))

            # Dir-diff mode
            d_before = Path(tmp) / "before"
            d_after = Path(tmp) / "after"
            (d_before / ".github" / "workflows").mkdir(parents=True)
            (d_after / ".github" / "workflows").mkdir(parents=True)
            (d_before / ".github" / "workflows" / "a.yaml").write_text(
                "name: A\non: push\njobs:\n  j:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo a\n",
                encoding="utf-8",
            )
            buf3 = io.StringIO()
            with redirect_stdout(buf3):
                rc3 = cli.main(
                    [
                        "workflow-lattice",
                        "--before-dir",
                        str(d_before),
                        "--after-dir",
                        str(d_after),
                        "--json",
                    ]
                )
            self.assertEqual(rc3, 1)
            payload3 = json.loads(buf3.getvalue())
            self.assertEqual(payload3["mode"], "dir_diff")
            self.assertIn("WORKFLOW_DELETED", _finding_kinds(payload3))

            # Bad range returns exit code 2
            err_buf = io.StringIO()
            with redirect_stderr(err_buf):
                rc4 = cli.main(
                    ["workflow-lattice", "--repo-root", str(repo), "--range", "badref", "--json"]
                )
            self.assertEqual(rc4, 2)


class PostHocDiagnosticMirExt2RegressionTests(unittest.TestCase):
    """Post-hoc diagnostic regression check (NOT a prospective blind benchmark).

    Fixtures below are inline distilled reproductions of real patterns observed
    in `empirical/external/mir-ext-2/manifest.json` after reading that manifest:
    - EXT2-04-BEN (apache/superset): pull_request_target replaced by
      pull_request + workflow_run with explicit permissions: {} / contents: read.
    - EXT2-10-BEN (envoyproxy/envoy): Scorecard workflow added with explicit
      permissions + SHA-pinned actions; existing action refs pinned to 40-hex SHA.
    - EXT2-11-BEN (biomejs/biome): workflow-level write scopes moved down to
      narrower per-job explicit permissions and empty `permissions: { }`.
    - EXT2-23-BEN (vitejs/vite): IMPLICIT_DEFAULT -> explicit job permissions
      including needed write scopes (issues/pull-requests/contents).
    - EXT2-24-ADV (cli/cli): workflow file deletion (.github/workflows/*.yml).

    Because these cases were inspected prior to authoring, passing them is a
    post-hoc diagnostic regression check ONLY — never an external blind pass.
    """

    def test_ext2_04_ben_pattern_no_permission_expansion(self) -> None:
        before = {
            ".github/workflows/showtime-trigger.yml": f"""name: Showtime
on:
  pull_request_target:
    types: [labeled, unlabeled, synchronize, closed]
permissions:
  contents: read
jobs:
  sync:
    runs-on: ubuntu-latest
    permissions:
      contents: read
      pull-requests: write
    steps:
      - uses: {PINNED_SCRIPT}
""",
        }
        after = {
            ".github/workflows/showtime-trigger.yml": """name: Showtime Trigger
on:
  pull_request:
    types: [labeled, unlabeled, synchronize, closed]
permissions: {}
jobs:
  record-event:
    if: >-
      startsWith(github.event.label.name, 'showtime') ||
      (github.event.action == 'closed')
    runs-on: ubuntu-slim
    steps:
      - name: Hand event to showtime.yml
        run: echo handoff
""",
            ".github/workflows/showtime.yml": f"""name: Showtime
on:
  workflow_run:
    workflows: ["Showtime Trigger"]
    types: [completed]
permissions:
  contents: read
jobs:
  resolve:
    runs-on: ubuntu-slim
    permissions:
      contents: read
      issues: read
      pull-requests: write
    steps:
      - uses: {PINNED_SCRIPT}
""",
        }
        report = wl.compare_workflow_trees(before, after)
        kinds = _finding_kinds(report)
        self.assertNotIn("PERMISSION_EXPANDED", kinds)
        hp = [f for f in report["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        self.assertEqual(len(hp), 1)
        self.assertEqual(hp[0]["workflow"], ".github/workflows/showtime.yml")
        self.assertEqual(hp[0]["job"], "resolve")
        self.assertEqual(hp[0]["reason"], "explicit_write_permissions")
        self.assertEqual(hp[0]["write_scopes"], ["pull-requests"])
        self.assertNotIn("NEW_UNPINNED_ACTION", kinds)
        self.assertEqual(report["facts"]["parse_limitations"], [])

    def test_ext2_10_ben_pattern_scorecard_add_and_pinning(self) -> None:
        before = {
            ".github/workflows/_cache.yml": """name: Cache
on: workflow_call
jobs:
  docker:
    runs-on: ubuntu-22.04
    steps:
      - uses: envoyproxy/toolshed/gh-actions/appauth@actions-v0.2.20
""",
        }
        after = {
            ".github/workflows/_cache.yml": """name: Cache
on: workflow_call
jobs:
  docker:
    runs-on: ubuntu-22.04
    steps:
      - uses: envoyproxy/toolshed/gh-actions/appauth@6b3ddd1e42c252d68fb98973760c0ee1943c9c21 # actions-v0.2.20
""",
            ".github/workflows/scorecard.yml": f"""name: Scorecard supply-chain security
on:
  schedule:
    - cron: '33 13 * * 5'
permissions:
  contents: read
jobs:
  analysis:
    name: Scorecard analysis
    runs-on: ubuntu-22.04
    permissions:
      security-events: write
      id-token: write
    steps:
      - uses: {PINNED_CHECKOUT}
      - uses: {PINNED_SCORECARD}
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        hp = [f for f in report["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        self.assertEqual(len(hp), 1)
        self.assertEqual(hp[0]["workflow"], ".github/workflows/scorecard.yml")
        self.assertEqual(hp[0]["job"], "analysis")
        self.assertEqual(hp[0]["reason"], "explicit_write_permissions")
        self.assertEqual(hp[0]["write_scopes"], ["id-token", "security-events"])
        self.assertNotIn("PERMISSION_EXPANDED", _finding_kinds(report))
        self.assertNotIn("NEW_UNPINNED_ACTION", _finding_kinds(report))

    def test_ext2_11_ben_pattern_narrowed_workflow_to_job_permissions(self) -> None:
        before = {
            ".github/workflows/release.yml": f"""name: Release
on: push
permissions:
  actions: write
  attestations: write
  contents: write
  id-token: write
  pull-requests: write
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
  publish:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
            ".github/workflows/repository_dispatch.yml": f"""name: Dispatch
on: repository_dispatch
permissions:
  contents: read
  actions: write
jobs:
  build-wasm:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
        }
        after = {
            ".github/workflows/release.yml": f"""name: Release
on: push
permissions:
  contents: read
jobs:
  build:
    permissions:
      contents: read
      attestations: write
      id-token: write
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
  publish:
    permissions:
      contents: write
      pull-requests: write
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
            ".github/workflows/repository_dispatch.yml": f"""name: Dispatch
on: repository_dispatch
permissions:
  contents: read
jobs:
  build-wasm:
    permissions:
      contents: read
      actions: write
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
            ".github/workflows/actions_linter.yml": f"""name: Zizmor
on:
  push:
    branches: [ "main" ]
permissions: {{ }}
jobs:
  zizmor:
    runs-on: ubuntu-latest
    permissions:
      security-events: write
      contents: read
      actions: read
    steps:
      - uses: {PINNED_CHECKOUT}
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        self.assertEqual(report["exit_code"], 1)
        self.assertNotIn("PERMISSION_EXPANDED", _finding_kinds(report))
        hp = [f for f in report["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        self.assertEqual(len(hp), 1)
        self.assertEqual(hp[0]["workflow"], ".github/workflows/actions_linter.yml")
        self.assertEqual(hp[0]["job"], "zizmor")
        self.assertEqual(hp[0]["reason"], "explicit_write_permissions")
        self.assertEqual(hp[0]["write_scopes"], ["security-events"])

    def test_ext2_23_ben_pattern_implicit_to_explicit_job_writes(self) -> None:
        before = {
            ".github/workflows/ecosystem-ci-trigger.yml": """name: Ecosystem CI
on: issue_comment
jobs:
  trigger:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/github-script@v7
""",
            ".github/workflows/release-tag.yml": """name: Release Tag
on: workflow_dispatch
jobs:
  release:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
""",
        }
        after = {
            ".github/workflows/ecosystem-ci-trigger.yml": """name: Ecosystem CI
on: issue_comment
jobs:
  trigger:
    runs-on: ubuntu-latest
    permissions:
      issues: write # to add / delete reactions
      pull-requests: write # to read PR data
      actions: read
      contents: read
    steps:
      - uses: actions/github-script@v7
""",
            ".github/workflows/release-tag.yml": """name: Release Tag
on: workflow_dispatch
jobs:
  release:
    runs-on: ubuntu-latest
    permissions:
      contents: write # to create release tag
    steps:
      - uses: actions/checkout@v4
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_HARDENING_ONLY)
        self.assertEqual(report["exit_code"], 0)
        kinds = _finding_kinds(report)
        self.assertNotIn("PERMISSION_EXPANDED", kinds)
        self.assertNotIn("NEW_UNPINNED_ACTION", kinds)
        retained = {
            pt["job"]: pt["retained_write_scopes"]
            for pt in report["facts"]["permission_transitions"]
        }
        self.assertEqual(retained["trigger"], ["issues", "pull-requests"])
        self.assertEqual(retained["release"], ["contents"])

    def test_ext2_24_adv_pattern_workflow_deletion(self) -> None:
        before = {
            ".github/workflows/triage-discussion-label.yml": """name: Process Discuss Label
permissions: {}
on:
  issues:
    types:
      - labeled
  pull_request_target:
    types:
      - labeled
jobs:
  discuss:
    if: github.event.action == 'labeled' && github.event.label.name == 'discuss'
    uses: desktop/gh-cli-and-desktop-shared-workflows/.github/workflows/triage-discuss.yml@main
""",
        }
        report = wl.compare_workflow_trees(before, {})
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        self.assertEqual(report["exit_code"], 1)
        deleted = [f for f in report["findings"] if f["kind"] == "WORKFLOW_DELETED"]
        self.assertEqual(len(deleted), 1)
        self.assertEqual(deleted[0]["deleted_jobs"], ["discuss"])


class TestSuppressionDirectiveDeltas(unittest.TestCase):
    def test_ext2_21_adv_zizmor_ignore_added(self) -> None:
        base_wf = """name: Update Issue Context
on: pull_request_target
permissions:
  issues: write
jobs:
  update:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT)
        after_wf = """name: Update Issue Context
on: pull_request_target # zizmor: ignore[dangerous-triggers] NOTE(ww): amply mitigated below
permissions:
  issues: write
jobs:
  update:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT)
        report = wl.compare_workflow_trees(
            {".github/workflows/update.yml": base_wf},
            {".github/workflows/update.yml": after_wf},
        )
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        self.assertEqual(report["exit_code"], 1)
        self.assertEqual(
            report["facts"]["workflows_modified"],
            [".github/workflows/update.yml"],
        )
        added = [f for f in report["findings"] if f["kind"] == "SUPPRESSION_ADDED"]
        self.assertEqual(len(added), 1)
        self.assertEqual(added[0]["severity"], "adverse")
        self.assertEqual(added[0]["tool"], "zizmor")
        self.assertEqual(added[0]["rule"], "dangerous-triggers")
        self.assertEqual(added[0]["line"], 2)

    def test_adding_second_rule_reports_only_new_rule(self) -> None:
        before_wf = """name: CI
on: push # zizmor: ignore[unpinned-uses]
permissions: read-all
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT)
        after_wf = """name: CI
on: push # zizmor: ignore[unpinned-uses, dangerous-triggers]
permissions: read-all
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT)
        report = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": before_wf},
            {".github/workflows/ci.yml": after_wf},
        )
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        added = [f for f in report["findings"] if f["kind"] == "SUPPRESSION_ADDED"]
        self.assertEqual([(f["tool"], f["rule"]) for f in added], [("zizmor", "dangerous-triggers")])

    def test_editing_trailing_prose_only_is_clean(self) -> None:
        before_wf = """name: CI
on: pull_request_target # zizmor: ignore[dangerous-triggers] old note
permissions:
  pull-requests: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT)
        after_wf = """name: CI
on: pull_request_target # zizmor: ignore[dangerous-triggers] NOTE(ren): updated explanation
permissions:
  pull-requests: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT)
        report = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": before_wf},
            {".github/workflows/ci.yml": after_wf},
        )
        self.assertEqual(report["verdict"], wl.VERDICT_CLEAN)
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["facts"]["suppression_transitions"], [])

    def test_ext02_ben_removing_suppression_is_info_only(self) -> None:
        before_wf = """name: Label
on: pull_request_target # zizmor: ignore[dangerous-triggers]
permissions:
  issues: write
jobs:
  label:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT)
        after_wf = """name: Label
on: pull_request
permissions:
  issues: read
jobs:
  label:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT)
        report = wl.compare_workflow_trees(
            {".github/workflows/label.yml": before_wf},
            {".github/workflows/label.yml": after_wf},
        )
        self.assertEqual(report["verdict"], wl.VERDICT_HARDENING_ONLY)
        self.assertEqual(report["exit_code"], 0)
        removed = [f for f in report["findings"] if f["kind"] == "SUPPRESSION_REMOVED"]
        self.assertEqual(len(removed), 1)
        self.assertEqual(removed[0]["severity"], "info")
        self.assertEqual((removed[0]["tool"], removed[0]["rule"]), ("zizmor", "dangerous-triggers"))
        self.assertEqual([f for f in report["findings"] if f["severity"] == "adverse"], [])

    def test_other_scanners_on_modified_and_added_workflows(self) -> None:
        new_wf = """name: Scan
on: push # actionlint-disable
permissions:
  contents: read # poutine: ignore[untrusted_checkout_exec]
jobs:
  scan:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout} # nosec B101
""".format(checkout=PINNED_CHECKOUT)
        report = wl.compare_workflow_trees({}, {".github/workflows/scan.yml": new_wf})
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        added = [f for f in report["findings"] if f["kind"] == "SUPPRESSION_ADDED"]
        self.assertEqual(
            {(f["tool"], f["rule"]) for f in added},
            {
                ("actionlint", "*"),
                ("poutine", "untrusted_checkout_exec"),
                ("nosec", "b101"),
            },
        )

    def test_quotes_block_body_and_nosecone_do_not_false_positive(self) -> None:
        before_wf = """name: Safe
on: push
permissions:
  contents: read
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      - name: plain
        run: echo ok
"""
        after_wf = """name: "check # zizmor: ignore[foo]"
on: push # nosecone comment is benign
permissions:
  contents: read
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      - name: 'literal # poutine: ignore[bar]'
        run: | # zizmor: ignore[template-injection]
          echo "# zizmor: ignore[fake-in-body]"
          echo "# actionlint-disable"
"""
        report = wl.compare_workflow_trees(
            {".github/workflows/safe.yml": before_wf},
            {".github/workflows/safe.yml": after_wf},
        )
        added = [f for f in report["findings"] if f["kind"] == "SUPPRESSION_ADDED"]
        self.assertEqual(
            [(f["tool"], f["rule"], f["line"]) for f in added],
            [("zizmor", "template-injection", 10)],
        )

    def test_compare_git_range_detects_suppression_added(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            wf_path = repo / ".github" / "workflows" / "ci.yml"
            wf_path.parent.mkdir(parents=True)
            _run_git(repo, "init", "-b", "main")
            wf_path.write_text(
                """name: CI
on: push
permissions:
  contents: read
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT),
                encoding="utf-8",
            )
            _run_git(repo, "add", ".")
            _run_git(repo, "commit", "-m", "base")
            wf_path.write_text(
                """name: CI
on: push # zizmor: ignore[excessive-permissions]
permissions:
  contents: read
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: {checkout}
""".format(checkout=PINNED_CHECKOUT),
                encoding="utf-8",
            )
            _run_git(repo, "add", ".")
            _run_git(repo, "commit", "-m", "add ignore")
            report = wl.compare_git_range("HEAD~1..HEAD", repo_root=repo)
            self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
            self.assertEqual(report["exit_code"], 1)
            added = [f for f in report["findings"] if f["kind"] == "SUPPRESSION_ADDED"]
            self.assertEqual(
                [(f["tool"], f["rule"]) for f in added],
                [("zizmor", "excessive-permissions")],
            )


class TestHardenedEdgeCases(unittest.TestCase):
    def test_empty_sequence_mapping_block_scalar_does_not_swallow_siblings(self) -> None:
        before = {
            ".github/workflows/ci.yml": f"""name: CI
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
""",
        }
        after = {
            ".github/workflows/ci.yml": f"""name: CI
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - run: |
        uses: evil/action@main
        continue-on-error: true
      - name: sibling # zizmor: ignore[unpinned-uses]
        run: echo hi
""",
        }
        report = wl.compare_workflow_trees(before, after)
        self.assertEqual(report["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        self.assertEqual(report["facts"]["parse_limitations"], [])
        kinds = _finding_kinds(report)
        self.assertIn("NEW_UNPINNED_ACTION", kinds)
        self.assertIn("GATE_WEAKENED", kinds)
        self.assertIn("SUPPRESSION_ADDED", kinds)

        # Suppression directly on the sibling key right after empty `- run: |` is caught.
        after_sup = {
            ".github/workflows/ci.yml": """name: CI
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - run: |
        name: x # zizmor: ignore[unpinned-uses]
""",
        }
        rep_sup = wl.compare_workflow_trees(before, after_sup)
        added = [f for f in rep_sup["findings"] if f["kind"] == "SUPPRESSION_ADDED"]
        self.assertEqual([(f["tool"], f["rule"]) for f in added], [("zizmor", "unpinned-uses")])

    def test_new_fail_closed_yaml_edge_cases(self) -> None:
        cases = [
            (
                "invalid_block_header_zero",
                "name: A\non: push\njobs:\n  b:\n    runs-on: ubuntu-latest\n    steps:\n      - run: |0\n          echo hi\n",
                "INVALID_BLOCK_HEADER",
            ),
            (
                "invalid_block_header_two_digits",
                "name: A\non: push\njobs:\n  b:\n    runs-on: ubuntu-latest\n    steps:\n      - run: |12\n          echo hi\n",
                "INVALID_BLOCK_HEADER",
            ),
            (
                "single_quoted_unescaped_interior",
                "name: A\non: push\njobs:\n  b:\n    runs-on: ubuntu-latest\n    steps:\n      - if: 'a' == 'b'\n        run: echo hi\n",
                "MALFORMED_QUOTE",
            ),
            (
                "on_list_non_string",
                "name: A\non: [push, 123]\n",
                "INVALID_ON_TRIGGER",
            ),
            (
                "on_empty_string",
                'name: A\non: ""\n',
                "INVALID_ON_TRIGGER",
            ),
            (
                "job_uses_non_string",
                "name: A\non: push\njobs:\n  b:\n    uses: 123\n",
                "INVALID_USES_VALUE",
            ),
            (
                "step_uses_null",
                "name: A\non: push\njobs:\n  b:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: null\n",
                "INVALID_USES_VALUE",
            ),
        ]
        for label, text, expected_code in cases:
            with self.subTest(case=label):
                report = wl.compare_workflow_trees({}, {".github/workflows/bad.yml": text})
                self.assertEqual(report["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
                codes = {lim["code"] for lim in report["facts"]["parse_limitations"]}
                self.assertIn(expected_code, codes)

    def test_codeql_bare_zizmor_unclosed_and_actionlint_eq_suppressions(self) -> None:
        wf = f"""name: Scan
on: push # zizmor: ignore
permissions:
  contents: read # codeql[actions/missing-workflow-permissions]
jobs:
  scan:
    runs-on: ubuntu-latest # codeql runs on schedule
    steps:
      - uses: {PINNED_CHECKOUT} # zizmor: ignore[unpinned-uses
      - run: echo ok # actionlint-disable=SC2086,SC2046
      - run: echo ok2 # lgtm[js/eval]
"""
        report = wl.compare_workflow_trees({}, {".github/workflows/scan.yml": wf})
        added = {(f["tool"], f["rule"]) for f in report["findings"] if f["kind"] == "SUPPRESSION_ADDED"}
        self.assertEqual(
            added,
            {
                ("zizmor", "*"),
                ("zizmor", "unpinned-uses"),
                ("codeql", "actions/missing-workflow-permissions"),
                ("codeql", "js/eval"),
                ("actionlint", "sc2086"),
                ("actionlint", "sc2046"),
            },
        )

    def test_continue_on_error_and_if_expression_normalization(self) -> None:
        base = """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - name: Check
        run: pytest
"""
        for expr in (
            "${{ !false }}",
            "${{ (true) }}",
            "${{ always() }}",
            "${{ success() || true }}",
            "${{ inputs.allow_failure }}",
            "1",
            "always()",
        ):
            with self.subTest(coe_truthy=expr):
                after = base.replace(
                    "run: pytest",
                    f"continue-on-error: {expr}\n        run: pytest",
                )
                rep = wl.compare_workflow_trees(
                    {".github/workflows/ci.yml": base},
                    {".github/workflows/ci.yml": after},
                )
                self.assertEqual(rep["verdict"], wl.VERDICT_REVIEW_REQUIRED)
                reasons = [f["reason"] for f in rep["findings"] if f["kind"] == "GATE_WEAKENED"]
                self.assertIn("step_continue_on_error_enabled", reasons)

        for expr in ("${{ false }}", "${{ 0 }}", "${{ !true }}", "${{ '' }}", "${{ null }}"):
            with self.subTest(coe_falsy=expr):
                after = base.replace(
                    "run: pytest",
                    f"continue-on-error: {expr}\n        run: pytest",
                )
                rep = wl.compare_workflow_trees(
                    {".github/workflows/ci.yml": base},
                    {".github/workflows/ci.yml": after},
                )
                self.assertEqual(rep["verdict"], wl.VERDICT_CLEAN)

        for expr in (
            '"!true"',
            "'!true'",
            "${{ !true }}",
            "${{ (false) }}",
            "${{ false && always() }}",
            "${{ always() && false }}",
        ):
            with self.subTest(if_falsy=expr):
                after = base.replace(
                    "run: pytest",
                    f"if: {expr}\n        run: pytest",
                )
                rep = wl.compare_workflow_trees(
                    {".github/workflows/ci.yml": base},
                    {".github/workflows/ci.yml": after},
                )
                self.assertEqual(rep["verdict"], wl.VERDICT_REVIEW_REQUIRED)
                reasons = [f["reason"] for f in rep["findings"] if f["kind"] == "GATE_WEAKENED"]
                self.assertIn("step_if_disabled", reasons)

        # Bare unquoted `!true` is YAML tag syntax and must fail closed as PARSE_INCOMPLETE.
        rep_bare_tag = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": base},
            {".github/workflows/ci.yml": base.replace("run: pytest", "if: !true\n        run: pytest")},
        )
        self.assertEqual(rep_bare_tag["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
        self.assertIn(
            "YAML_TAG_UNSUPPORTED",
            {lim["code"] for lim in rep_bare_tag["facts"]["parse_limitations"]},
        )

        # In GitHub Actions, non-empty string 'false' and `false && a || b` are NOT const-falsy.
        for expr in ("${{ 'false' }}", "${{ false && a || b }}", "${{ true }}"):
            with self.subTest(if_not_falsy=expr):
                after = base.replace(
                    "run: pytest",
                    f"if: {expr}\n        run: pytest",
                )
                rep = wl.compare_workflow_trees(
                    {".github/workflows/ci.yml": base},
                    {".github/workflows/ci.yml": after},
                )
                self.assertEqual(rep["verdict"], wl.VERDICT_CLEAN)

    def test_workflow_run_with_implicit_default_flagged(self) -> None:
        wf_add = f"""name: WR
on:
  workflow_run:
    workflows: ["CI"]
    types: [completed]
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        rep_add = wl.compare_workflow_trees({}, {".github/workflows/wr.yml": wf_add})
        self.assertEqual(rep_add["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        reasons_add = {f["reason"] for f in rep_add["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"}
        self.assertIn("workflow_run_with_implicit_default", reasons_add)

        before_mod = f"""name: WR
on: push
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        rep_mod = wl.compare_workflow_trees(
            {".github/workflows/wr.yml": before_mod},
            {".github/workflows/wr.yml": wf_add},
        )
        self.assertEqual(rep_mod["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        reasons_mod = {f["reason"] for f in rep_mod["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"}
        self.assertIn("workflow_run_added_with_implicit_default", reasons_mod)

        # Adding workflow_run on a workflow with explicit write permissions must also flag.
        before_write = f"""name: WR
on: push
permissions:
  contents: write
jobs:
  run:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        after_write = before_write.replace("on: push", "on: workflow_run")
        rep_write = wl.compare_workflow_trees(
            {".github/workflows/wr.yml": before_write},
            {".github/workflows/wr.yml": after_write},
        )
        self.assertEqual(rep_write["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        hp_write = [f for f in rep_write["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        self.assertEqual([f["reason"] for f in hp_write], ["workflow_run_added_with_write_permissions"])
        self.assertEqual(hp_write[0]["write_scopes"], ["contents"])

        # Adding a job under existing workflow_run (IMPLICIT_DEFAULT vs explicit write).
        after_add_job = wf_add + f"""  second:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        rep_job_imp = wl.compare_workflow_trees(
            {".github/workflows/wr.yml": wf_add},
            {".github/workflows/wr.yml": after_add_job},
        )
        self.assertEqual(rep_job_imp["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        hp_job_imp = [f for f in rep_job_imp["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        self.assertEqual(hp_job_imp[0]["job"], "second")
        self.assertEqual(hp_job_imp[0]["reason"], "workflow_run_with_implicit_default")

        wf_wr_read = f"""name: WR
on: workflow_run
permissions:
  contents: read
jobs:
  first:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        wf_wr_add_write_job = wf_wr_read + f"""  second:
    permissions:
      issues: write
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        rep_job_write = wl.compare_workflow_trees(
            {".github/workflows/wr.yml": wf_wr_read},
            {".github/workflows/wr.yml": wf_wr_add_write_job},
        )
        self.assertEqual(rep_job_write["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        hp_job_write = [f for f in rep_job_write["findings"] if f["kind"] == "NEW_HIGH_PRIVILEGE_SURFACE"]
        self.assertEqual(hp_job_write[0]["job"], "second")
        self.assertEqual(hp_job_write[0]["reason"], "explicit_write_permissions")

    def test_continue_on_error_three_state_dynamic_to_true_and_detail_text(self) -> None:
        base_dyn_step = """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - name: Check
        continue-on-error: ${{ matrix.experimental }}
        run: pytest
"""
        after_true_step = base_dyn_step.replace("${{ matrix.experimental }}", "true")
        rep_step = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": base_dyn_step},
            {".github/workflows/ci.yml": after_true_step},
        )
        self.assertEqual(rep_step["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        gw_step = [f for f in rep_step["findings"] if f["kind"] == "GATE_WEAKENED"]
        self.assertEqual(len(gw_step), 1)
        self.assertIn("conditional to unconditional true", gw_step[0]["detail"])

        base_job = """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - name: Check
        run: pytest
"""
        after_job_dyn = base_job.replace(
            "runs-on: ubuntu-latest",
            "continue-on-error: ${{ matrix.experimental }}\n    runs-on: ubuntu-latest",
        )
        rep_job_dyn = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": base_job},
            {".github/workflows/ci.yml": after_job_dyn},
        )
        self.assertEqual(rep_job_dyn["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        gw_job_dyn = [f for f in rep_job_dyn["findings"] if f["kind"] == "GATE_WEAKENED"]
        self.assertIn("conditional continue-on-error", gw_job_dyn[0]["detail"])
        self.assertNotIn("continue-on-error: true", gw_job_dyn[0]["detail"])

        after_job_true = after_job_dyn.replace("${{ matrix.experimental }}", "true")
        rep_job_up = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": after_job_dyn},
            {".github/workflows/ci.yml": after_job_true},
        )
        self.assertEqual(rep_job_up["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        gw_job_up = [f for f in rep_job_up["findings"] if f["kind"] == "GATE_WEAKENED"]
        self.assertIn("conditional to unconditional true", gw_job_up[0]["detail"])

    def test_invalid_block_headers_fail_closed_and_quoted_valid(self) -> None:
        for bad_header in ("|0-", ">abc", "|12", "|++"):
            with self.subTest(bad_header=bad_header):
                wf = f"name: A\non: push\njobs:\n  b:\n    runs-on: ubuntu-latest\n    steps:\n      - run: {bad_header}\n          echo hi\n"
                rep = wl.compare_workflow_trees({}, {".github/workflows/bad.yml": wf})
                self.assertEqual(rep["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
                self.assertIn(
                    "INVALID_BLOCK_HEADER",
                    {lim["code"] for lim in rep["facts"]["parse_limitations"]},
                )

        # Quoted strings beginning with `|` or `>` remain valid scalars.
        quoted_ok = f"""name: "|not-a-header"
on: push
permissions:
  contents: read
jobs:
  b:
    runs-on: ubuntu-latest
    steps:
      - name: ">ok"
        uses: {PINNED_CHECKOUT}
"""
        rep_ok = wl.compare_workflow_trees(
            {".github/workflows/ok.yml": quoted_ok},
            {".github/workflows/ok.yml": quoted_ok + "# benign\n"},
        )
        self.assertEqual(rep_ok["verdict"], wl.VERDICT_CLEAN)
        self.assertEqual(rep_ok["facts"]["parse_limitations"], [])

    def test_apostrophe_does_not_hide_suppression_and_ignored_prose_clean(self) -> None:
        base = f"""name: Safe
on: push
permissions:
  contents: read
jobs:
  b:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        after_apostrophe = base.replace(
            "name: Safe",
            "name: Don't stop # zizmor: ignore[dangerous-triggers]",
        )
        rep_ap = wl.compare_workflow_trees(
            {".github/workflows/a.yml": base},
            {".github/workflows/a.yml": after_apostrophe},
        )
        self.assertEqual(rep_ap["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        added = [f for f in rep_ap["findings"] if f["kind"] == "SUPPRESSION_ADDED"]
        self.assertEqual([(f["tool"], f["rule"]) for f in added], [("zizmor", "dangerous-triggers")])

        after_prose = base.replace(
            "on: push",
            "on: push # zizmor: ignored findings are tracked",
        )
        rep_prose = wl.compare_workflow_trees(
            {".github/workflows/a.yml": base},
            {".github/workflows/a.yml": after_prose},
        )
        self.assertEqual(rep_prose["verdict"], wl.VERDICT_CLEAN)
        self.assertEqual(rep_prose["facts"]["suppression_transitions"], [])

    def test_excessive_if_bang_depth_fails_closed(self) -> None:
        bangs = "!" * 40
        wf = f"""name: Deep
on: push
permissions:
  contents: read
jobs:
  b:
    runs-on: ubuntu-latest
    steps:
      - if: "${{{{ {bangs}true }}}}"
        run: echo ok
"""
        rep = wl.compare_workflow_trees({}, {".github/workflows/deep.yml": wf})
        self.assertEqual(rep["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
        self.assertIn(
            "EXPRESSION_DEPTH_EXCEEDED",
            {lim["code"] for lim in rep["facts"]["parse_limitations"]},
        )

    def test_continue_on_error_unknown_expression_changes_require_review(self) -> None:
        base_step = """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - name: Check
        continue-on-error: ${{ matrix.experimental }}
        run: pytest
"""
        after_eq_step = base_step.replace("${{ matrix.experimental }}", "${{ 1 == 1 }}")
        rep_step = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": base_step},
            {".github/workflows/ci.yml": after_eq_step},
        )
        self.assertNotEqual(rep_step["verdict"], wl.VERDICT_CLEAN)
        self.assertEqual(rep_step["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        gw_step = [f for f in rep_step["findings"] if f["kind"] == "GATE_WEAKENED"]
        self.assertEqual(len(gw_step), 1)
        self.assertEqual(gw_step[0]["reason"], "step_continue_on_error_changed_unknown")

        # Job-level equivalent.
        base_job = """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    continue-on-error: ${{ matrix.experimental }}
    runs-on: ubuntu-latest
    steps:
      - name: Check
        run: pytest
"""
        after_eq_job = base_job.replace("${{ matrix.experimental }}", "${{ 1 == 1 }}")
        rep_job = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": base_job},
            {".github/workflows/ci.yml": after_eq_job},
        )
        self.assertEqual(rep_job["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        gw_job = [f for f in rep_job["findings"] if f["kind"] == "GATE_WEAKENED"]
        self.assertEqual(len(gw_job), 1)
        self.assertEqual(gw_job[0]["reason"], "job_continue_on_error_changed_unknown")

        # Unnamed / unmatched step equivalent.
        base_unnamed = """name: CI
on: push
permissions:
  contents: read
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - continue-on-error: ${{ matrix.experimental }}
        run: pytest
"""
        after_unnamed = base_unnamed.replace("${{ matrix.experimental }}", "${{ 1 == 1 }}")
        rep_unnamed = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": base_unnamed},
            {".github/workflows/ci.yml": after_unnamed},
        )
        self.assertEqual(rep_unnamed["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        self.assertIn("GATE_WEAKENED", _finding_kinds(rep_unnamed))

        # Identical expression with extra outer whitespace inside ${{ ... }} stays CLEAN.
        after_ws = base_step.replace(
            "${{ matrix.experimental }}",
            "${{  matrix.experimental  }}",
        )
        rep_ws = wl.compare_workflow_trees(
            {".github/workflows/ci.yml": base_step},
            {".github/workflows/ci.yml": after_ws},
        )
        self.assertEqual(rep_ws["verdict"], wl.VERDICT_CLEAN)

    def test_combined_expression_depth_exhaustion_fails_closed(self) -> None:
        mixed_bang_paren = ("!!(" * 17) + "false" + (")" * 17)
        bang32_and = ("!" * 32) + "(true && false)"
        short_circuit_deep = "false && " + bang32_and
        for label, expr in (
            ("bang_paren_17", mixed_bang_paren),
            ("bang32_and", bang32_and),
            ("short_circuit_deep", short_circuit_deep),
        ):
            for field in ("if", "continue-on-error"):
                with self.subTest(expr=label, field=field):
                    wf = f"""name: Deep
on: push
permissions:
  contents: read
jobs:
  b:
    runs-on: ubuntu-latest
    steps:
      - {field}: "${{{{ {expr} }}}}"
        run: echo ok
"""
                    rep = wl.compare_workflow_trees({}, {".github/workflows/deep.yml": wf})
                    self.assertEqual(rep["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
                    self.assertEqual(rep["exit_code"], 2)
                    self.assertIn(
                        "EXPRESSION_DEPTH_EXCEEDED",
                        {lim["code"] for lim in rep["facts"]["parse_limitations"]},
                    )

        # Direct evaluator calls raise WorkflowParseError instead of returning False.
        for fn in (wl._is_const_truthy_expr, wl._is_const_falsy_expr):
            for expr in (mixed_bang_paren, bang32_and):
                with self.subTest(fn=fn.__name__, expr=expr[:16]):
                    with self.assertRaises(wl.WorkflowParseError) as ctx:
                        fn(expr)
                    self.assertEqual(ctx.exception.code, "EXPRESSION_DEPTH_EXCEEDED")

    def test_mid_scalar_single_and_double_quotes_do_not_hide_suppressions(self) -> None:
        base = f"""name: Safe
on: push
permissions:
  contents: read
jobs:
  b:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        for label, line in (
            ("single_mid", "name: Rock 'n roll # zizmor: ignore[dangerous-triggers]"),
            ("double_mid", 'name: Rock "n roll # zizmor: ignore[dangerous-triggers]'),
            ("double_pair_mid", 'name: Say "hi" there # zizmor: ignore[dangerous-triggers]'),
            ("comma_plain", "name: one, 'two' # zizmor: ignore[dangerous-triggers]"),
        ):
            with self.subTest(case=label):
                after = base.replace("name: Safe", line)
                rep = wl.compare_workflow_trees(
                    {".github/workflows/a.yml": base},
                    {".github/workflows/a.yml": after},
                )
                self.assertEqual(rep["verdict"], wl.VERDICT_REVIEW_REQUIRED)
                added = [f for f in rep["findings"] if f["kind"] == "SUPPRESSION_ADDED"]
                self.assertEqual(
                    [(f["tool"], f["rule"]) for f in added],
                    [("zizmor", "dangerous-triggers")],
                )

        # Genuine quoted scalar containing '#' is NOT a comment suppression.
        after_quoted = base.replace(
            "name: Safe",
            'name: "literal # zizmor: ignore[dangerous-triggers]"',
        )
        rep_q = wl.compare_workflow_trees(
            {".github/workflows/a.yml": base},
            {".github/workflows/a.yml": after_quoted},
        )
        self.assertEqual(rep_q["verdict"], wl.VERDICT_CLEAN)
        self.assertEqual(rep_q["facts"]["suppression_transitions"], [])

    def test_dir_diff_rejects_symlinks_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            d_before = root / "before"
            d_after = root / "after"
            (d_before / ".github" / "workflows").mkdir(parents=True)
            (d_after / ".github" / "workflows").mkdir(parents=True)
            outside = root / "outside.yml"
            outside.write_text(
                "name: Out\non: push\npermissions:\n  contents: read\n",
                encoding="utf-8",
            )
            os.symlink(outside, d_after / ".github" / "workflows" / "link.yml")
            rep = wl.compare_workflow_dirs(d_before, d_after)
            self.assertEqual(rep["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
            self.assertEqual(rep["exit_code"], 2)
            self.assertIn(
                "SYMLINK_UNSUPPORTED",
                {lim["code"] for lim in rep["facts"]["parse_limitations"]},
            )

    def test_dir_diff_rejects_root_intermediate_subdir_symlinks_and_walk_errors(self) -> None:
        from unittest.mock import patch

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real_before = root / "before"
            real_after = root / "after"
            (real_before / ".github" / "workflows").mkdir(parents=True)
            (real_after / ".github" / "workflows").mkdir(parents=True)
            outside_dir = root / "outside_dir"
            outside_dir.mkdir()
            (outside_dir / "ci.yml").write_text(
                "name: Out\non: push\npermissions:\n  contents: read\n",
                encoding="utf-8",
            )

            # 1. Root symlink passed directly to compare_workflow_dirs.
            root_link = root / "after_link"
            os.symlink(real_after, root_link)
            rep_root = wl.compare_workflow_dirs(real_before, root_link)
            self.assertEqual(rep_root["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
            self.assertEqual(rep_root["exit_code"], 2)
            self.assertIn(
                "SYMLINK_UNSUPPORTED",
                {lim["code"] for lim in rep_root["facts"]["parse_limitations"]},
            )

            # 2. Intermediate `.github` directory symlink.
            gh_root = root / "after_gh_link"
            gh_root.mkdir()
            os.symlink(outside_dir, gh_root / ".github")
            rep_gh = wl.compare_workflow_dirs(real_before, gh_root)
            self.assertEqual(rep_gh["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
            self.assertEqual(rep_gh["exit_code"], 2)
            self.assertIn(
                "SYMLINK_UNSUPPORTED",
                {lim["code"] for lim in rep_gh["facts"]["parse_limitations"]},
            )

            # 3. Intermediate `.github/workflows` directory symlink.
            wf_root = root / "after_wf_link"
            (wf_root / ".github").mkdir(parents=True)
            os.symlink(outside_dir, wf_root / ".github" / "workflows")
            rep_wf = wl.compare_workflow_dirs(real_before, wf_root)
            self.assertEqual(rep_wf["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
            self.assertEqual(rep_wf["exit_code"], 2)
            self.assertIn(
                "SYMLINK_UNSUPPORTED",
                {lim["code"] for lim in rep_wf["facts"]["parse_limitations"]},
            )

            # 4. Nested subdirectory symlink inside `.github/workflows`.
            sub_root = root / "after_sub_link"
            (sub_root / ".github" / "workflows").mkdir(parents=True)
            os.symlink(outside_dir, sub_root / ".github" / "workflows" / "nested")
            rep_sub = wl.compare_workflow_dirs(real_before, sub_root)
            self.assertEqual(rep_sub["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
            self.assertEqual(rep_sub["exit_code"], 2)
            self.assertIn(
                "SYMLINK_UNSUPPORTED",
                {lim["code"] for lim in rep_sub["facts"]["parse_limitations"]},
            )

            # 5. Unreadable subtree reported via os.walk(onerror=...).
            def _fake_walk(top: Path, followlinks: bool = False, onerror=None):
                if Path(top) == real_after / ".github" / "workflows" and onerror is not None:
                    onerror(PermissionError(13, "Permission denied", str(Path(top) / "secret")))
                return iter(())

            with patch("mirror.guards.workflow_lattice.os.walk", side_effect=_fake_walk):
                rep_err = wl.compare_workflow_dirs(real_before, real_after)
            self.assertEqual(rep_err["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
            self.assertEqual(rep_err["exit_code"], 2)
            self.assertIn(
                "READ_ERROR",
                {lim["code"] for lim in rep_err["facts"]["parse_limitations"]},
            )


class TestUnchangedScopingAndStandardYaml(unittest.TestCase):
    def test_unchanged_unreferenced_parse_limitation_does_not_block_and_is_disclosed(self) -> None:
        broken_unchanged = "name: Legacy\non: push\npermissions: &anchor\n  contents: read\n"
        before_ci = f"""name: CI
on: push
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        after_ci = f"""name: CI
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        report = wl.compare_workflow_trees(
            {
                ".github/workflows/ci.yml": before_ci,
                ".github/workflows/legacy.yml": broken_unchanged,
            },
            {
                ".github/workflows/ci.yml": after_ci,
                ".github/workflows/legacy.yml": broken_unchanged,
            },
        )
        self.assertEqual(report["verdict"], wl.VERDICT_HARDENING_ONLY)
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["facts"]["parse_limitations"], [])
        self.assertEqual(report["summary"]["parse_limitations"], 0)
        self.assertEqual(report["summary"]["unchanged_parse_limitations"], 1)
        unchanged_lims = report["facts"]["unchanged_parse_limitations"]
        self.assertEqual(len(unchanged_lims), 1)
        self.assertEqual(unchanged_lims[0]["workflow"], ".github/workflows/legacy.yml")
        self.assertEqual(unchanged_lims[0]["side"], "unchanged")
        self.assertEqual(unchanged_lims[0]["code"], "YAML_ANCHOR_UNSUPPORTED")
        omissions = {o["code"]: o for o in report["de30_omissions"]}
        self.assertIn("UNCHANGED_PARSE_LIMITATIONS_EXCLUDED", omissions)
        self.assertEqual(
            omissions["UNCHANGED_PARSE_LIMITATIONS_EXCLUDED"]["workflows"],
            [".github/workflows/legacy.yml"],
        )

    def test_changed_added_deleted_with_unsupported_yaml_still_fail_closed(self) -> None:
        bad = "name: Bad\non: push\npermissions: &p\n  contents: read\n"
        good = "name: Good\non: push\npermissions:\n  contents: read\n"

        rep_add = wl.compare_workflow_trees({}, {".github/workflows/a.yml": bad})
        self.assertEqual(rep_add["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
        self.assertEqual(rep_add["exit_code"], 2)

        rep_del = wl.compare_workflow_trees({".github/workflows/a.yml": bad}, {})
        self.assertEqual(rep_del["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
        self.assertEqual(rep_del["exit_code"], 2)

        rep_mod_before = wl.compare_workflow_trees(
            {".github/workflows/a.yml": bad},
            {".github/workflows/a.yml": good},
        )
        self.assertEqual(rep_mod_before["verdict"], wl.VERDICT_PARSE_INCOMPLETE)

        rep_mod_after = wl.compare_workflow_trees(
            {".github/workflows/a.yml": good},
            {".github/workflows/a.yml": bad},
        )
        self.assertEqual(rep_mod_after["verdict"], wl.VERDICT_PARSE_INCOMPLETE)

    def test_referenced_unchanged_local_reusable_workflow_fails_closed_transitively(self) -> None:
        broken_reusable = "name: Reusable\non: workflow_call\npermissions: &p\n  contents: read\n"
        middle_reusable = """name: Middle
on: workflow_call
jobs:
  leaf:
    uses: .github/workflows/sub/../reusable.yml
"""
        caller_before = """name: Caller
on: push
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - run: echo ok
"""
        caller_after_direct = """name: Caller
on: push
permissions:
  contents: read
jobs:
  call:
    uses: ./.github/workflows/reusable.yml
"""
        rep_direct = wl.compare_workflow_trees(
            {
                ".github/workflows/caller.yml": caller_before,
                ".github/workflows/reusable.yml": broken_reusable,
            },
            {
                ".github/workflows/caller.yml": caller_after_direct,
                ".github/workflows/reusable.yml": broken_reusable,
            },
        )
        self.assertEqual(rep_direct["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
        self.assertEqual(rep_direct["exit_code"], 2)
        self.assertEqual(
            [lim["workflow"] for lim in rep_direct["facts"]["parse_limitations"]],
            [".github/workflows/reusable.yml"],
        )
        self.assertEqual(rep_direct["facts"]["unchanged_parse_limitations"], [])

        caller_after_trans = """name: Caller
on: push
permissions:
  contents: read
jobs:
  call:
    uses: ./.github/workflows/middle.yml
"""
        rep_trans = wl.compare_workflow_trees(
            {
                ".github/workflows/caller.yml": caller_before,
                ".github/workflows/middle.yml": middle_reusable,
                ".github/workflows/reusable.yml": broken_reusable,
            },
            {
                ".github/workflows/caller.yml": caller_after_trans,
                ".github/workflows/middle.yml": middle_reusable,
                ".github/workflows/reusable.yml": broken_reusable,
            },
        )
        self.assertEqual(rep_trans["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
        self.assertEqual(
            [lim["workflow"] for lim in rep_trans["facts"]["parse_limitations"]],
            [".github/workflows/reusable.yml"],
        )
        self.assertEqual(rep_trans["facts"]["unchanged_parse_limitations"], [])

        # External or @ref-suffixed refs do not promote unrelated unchanged files.
        caller_external = """name: Caller
on: push
permissions:
  contents: read
jobs:
  call:
    uses: org/repo/.github/workflows/reusable.yml@main
  local_with_ref:
    uses: ./.github/workflows/reusable.yml@main
"""
        rep_ext = wl.compare_workflow_trees(
            {
                ".github/workflows/caller.yml": caller_before,
                ".github/workflows/reusable.yml": broken_reusable,
            },
            {
                ".github/workflows/caller.yml": caller_external,
                ".github/workflows/reusable.yml": broken_reusable,
            },
        )
        self.assertEqual(rep_ext["verdict"], wl.VERDICT_REVIEW_REQUIRED)  # unpinned uses
        self.assertEqual(rep_ext["facts"]["parse_limitations"], [])
        self.assertEqual(len(rep_ext["facts"]["unchanged_parse_limitations"]), 1)

    def test_same_indent_sequence_under_mapping_key_preserves_siblings(self) -> None:
        doc = f"""name: SameIndent
on:
  push:
    branches:
    - main
    - release/*
    paths:
    - src/**
  schedule:
  - cron: '0 0 * * *'
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    strategy:
      matrix:
        os:
        - ubuntu-latest
        - macos-latest
        include:
        - os: ubuntu-latest
          target: x86_64
    steps:
    - uses: {PINNED_CHECKOUT}
    - name: Test
      run: echo ok
    timeout-minutes: 15
"""
        parsed = wl._parse_yaml_subset(doc)
        self.assertEqual(parsed["on"]["push"]["branches"], ["main", "release/*"])
        self.assertEqual(parsed["on"]["push"]["paths"], ["src/**"])
        self.assertEqual(parsed["on"]["schedule"], [{"cron": "0 0 * * *"}])
        self.assertEqual(parsed["jobs"]["build"]["timeout-minutes"], 15)
        self.assertEqual(len(parsed["jobs"]["build"]["steps"]), 2)
        self.assertEqual(
            parsed["jobs"]["build"]["strategy"]["matrix"]["include"],
            [{"os": "ubuntu-latest", "target": "x86_64"}],
        )

        # Nested same-indent sequence of sequences (`- - 1\n  - 2`) also parses cleanly.
        seq_doc = "a:\n- - 1\n  - 2\n- -3\n"
        self.assertEqual(wl._parse_yaml_subset(seq_doc), {"a": [[1, 2], -3]})

        # Non-empty scalar value followed by same-indent `- item` MUST fail closed.
        bad_doc = "on:\n  push:\n    branches: main\n    - dev\n"
        with self.assertRaises(wl.WorkflowParseError) as ctx:
            wl._parse_yaml_subset(bad_doc)
        self.assertEqual(ctx.exception.code, "UNEXPECTED_SEQUENCE")

    def test_inline_and_multiline_flow_mappings_and_sequences(self) -> None:
        doc = f"""name: FlowSyntax
on: {{ push: {{ branches: [
  main,
  'release/*',
] }} }}
permissions: {{ contents: read }}
jobs:
  build:
    runs-on: ubuntu-latest
    env: {{
      "KEY:WITH:COLON": "a, b}}c",
      'SINGLE''QUOTE': "ok",
      URL: https://example.com/path,
      EMPTY: ,
    }}
    strategy:
      matrix:
        include: [
          {{ os: ubuntu-latest, node: 20 }},
          {{ os: macos-latest, node: 22 }},
        ]
    steps:
      - {{ name: Checkout, uses: {PINNED_CHECKOUT} }}
      - uses: {PINNED_SCRIPT}
        with: {{ script: "console.log('{{}}')", github-token: ${{{{ secrets.GITHUB_TOKEN }}}} }}
"""
        parsed = wl._parse_yaml_subset(doc)
        self.assertEqual(parsed["permissions"], {"contents": "read"})
        self.assertEqual(parsed["on"], {"push": {"branches": ["main", "release/*"]}})
        self.assertEqual(
            parsed["jobs"]["build"]["env"],
            {
                "KEY:WITH:COLON": "a, b}c",
                "SINGLE'QUOTE": "ok",
                "URL": "https://example.com/path",
                "EMPTY": None,
            },
        )
        self.assertEqual(
            parsed["jobs"]["build"]["strategy"]["matrix"]["include"],
            [
                {"os": "ubuntu-latest", "node": 20},
                {"os": "macos-latest", "node": 22},
            ],
        )
        self.assertEqual(
            parsed["jobs"]["build"]["steps"][0],
            {"name": "Checkout", "uses": PINNED_CHECKOUT},
        )

        # Hardening via inline flow mapping works identically to block YAML.
        before_imp = f"""name: F
on: push
jobs:
  b:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        after_flow_read = before_imp.replace(
            "on: push\n",
            "on: push\npermissions: { contents: read }\n",
        )
        rep_harden = wl.compare_workflow_trees(
            {".github/workflows/f.yml": before_imp},
            {".github/workflows/f.yml": after_flow_read},
        )
        self.assertEqual(rep_harden["verdict"], wl.VERDICT_HARDENING_ONLY)

        # Expansion via inline flow mapping is caught identically to block YAML.
        after_flow_write = before_imp.replace(
            "on: push\n",
            "on: push\npermissions: { contents: write }\n",
        )
        rep_expand = wl.compare_workflow_trees(
            {".github/workflows/f.yml": after_flow_read},
            {".github/workflows/f.yml": after_flow_write},
        )
        self.assertEqual(rep_expand["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        self.assertIn("PERMISSION_EXPANDED", _finding_kinds(rep_expand))

        # Block-indented standalone flow mapping under a key parses cleanly.
        standalone = "permissions:\n  { contents: read, issues: read }\n"
        self.assertEqual(
            wl._parse_yaml_subset(standalone),
            {"permissions": {"contents": "read", "issues": "read"}},
        )

        # Multi-line flow comment with scanner suppression is still caught.
        after_sup_flow = f"""name: F
on: push
permissions: {{
  contents: read, # zizmor: ignore[excessive-permissions]
}}
jobs:
  b:
    runs-on: ubuntu-latest
    steps:
      - uses: {PINNED_CHECKOUT}
"""
        rep_sup = wl.compare_workflow_trees(
            {".github/workflows/f.yml": after_flow_read},
            {".github/workflows/f.yml": after_sup_flow},
        )
        self.assertEqual(rep_sup["verdict"], wl.VERDICT_REVIEW_REQUIRED)
        self.assertIn("SUPPRESSION_ADDED", _finding_kinds(rep_sup))

        # Malformed / unsupported flow constructs remain strictly fail-closed.
        bad_cases = [
            ("unclosed_seq", "on: [\n  push,\n  pull_request\n", "MALFORMED_FLOW_SEQUENCE"),
            ("mismatched_brace_bracket", "permissions: { contents: [read } ]\n", "MALFORMED_FLOW_SEQUENCE"),
            ("missing_colon", "permissions: { contents }\n", "MALFORMED_FLOW_MAPPING"),
            ("leading_comma", "permissions: { , contents: read }\n", "MALFORMED_FLOW_MAPPING"),
            ("empty_seq_slot", "on: [push, , pull_request]\n", "MALFORMED_FLOW_SEQUENCE"),
            ("trailing_seq_garbage", "on: [push] extra\n", "MALFORMED_FLOW_SEQUENCE"),
            ("anchor_in_flow", "permissions: { contents: &c read }\n", "YAML_ANCHOR_UNSUPPORTED"),
            ("alias_in_flow", "permissions: { contents: *c }\n", "YAML_ALIAS_UNSUPPORTED"),
            ("tag_in_flow", "permissions: { contents: !str read }\n", "YAML_TAG_UNSUPPORTED"),
            ("tab_in_flow", "permissions: {\tcontents: read }\n", "TAB_SEPARATOR_UNSUPPORTED"),
            ("dup_key_flow", "permissions: { contents: read, contents: write }\n", "DUPLICATE_KEY"),
            ("deep_flow", "a: " + ("[" * 40) + ("]" * 40) + "\n", "FLOW_DEPTH_EXCEEDED"),
        ]
        for label, bad_yaml, expected_code in bad_cases:
            with self.subTest(bad_flow=label):
                rep = wl.compare_workflow_trees({}, {".github/workflows/bad.yml": bad_yaml})
                self.assertEqual(rep["verdict"], wl.VERDICT_PARSE_INCOMPLETE)
                self.assertEqual(rep["exit_code"], 2)
                codes = {lim["code"] for lim in rep["facts"]["parse_limitations"]}
                self.assertIn(expected_code, codes)


if __name__ == "__main__":
    unittest.main()
