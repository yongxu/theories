#!/usr/bin/env python3
"""Planted faults for registry.py. Run as a script: `python3 -B -O .github/ci/test_registry.py`."""
from __future__ import annotations

import contextlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import registry  # noqa: E402

CI = """\
name: x
on:
  push:
jobs:
  pages:
    name: Pages
    steps:
      - run: python3 -B -O .github/ci/registry.py run --job pages
      # old_test: wen/test_gone.py
      - run: |
          cargo test \\
            -p alpha
          cargo build -p gamma
  release:
    if: github.event_name == 'workflow_dispatch'
    steps:
      - run: node wen/all.mjs
"""
RUNNER = """\
const steps = ["wen/test_slow.py"];
// const old = ["wen/test_gone.py"];
"""
TESTS = """\
[[group]]
id = "quick"
lane = "push"
job = "pages"
kind = "unittest"
files = ["wen/test_quick.py"]

[[group]]
id = "slow"
lane = "release"
by = "wen/all.mjs"
reason = "long"
files = ["wen/test_slow.py"]

[[group]]
id = "rust"
lane = "push"
by = ".github/workflows/ci.yml"
in_job = "pages"
crates = ["alpha"]

[[unrun]]
reason = "finished study"
files = ["study/verify_once.py"]
"""
PASSING = "import unittest\nclass T(unittest.TestCase):\n    def test_x(self): self.assertTrue(True)\n"


class RegistryTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        for rel, text in {
            ".github/workflows/ci.yml": CI, ".github/ci/tests.toml": TESTS, "wen/all.mjs": RUNNER,
            "wen/test_quick.py": PASSING, "wen/test_slow.py": PASSING, "study/verify_once.py": "",
            "history/old/test_archived.py": "", "wen/alpha/Cargo.toml": '[package]\nname = "alpha"\n',
            "wen/alpha/tests/a.rs": "#[test]\nfn a() {}\n",
        }.items():
            self.write(rel, text)
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def edit(self, rel: str, old: str, new: str) -> None:
        text = (self.root / rel).read_text(encoding="utf-8")
        self.assertIn(old, text)
        self.write(rel, text.replace(old, new))

    def errors(self) -> str:
        subprocess.run(["git", "add", "-A"], cwd=self.root, check=True)
        return "\n".join(registry.check(self.root))

    def run_job(self, job: str = "pages") -> str:
        with contextlib.redirect_stdout(io.StringIO()):
            return "\n".join(registry.run(self.root, job))

    def test_clean_registry_passes(self) -> None:
        self.assertEqual(self.errors(), "")
        self.assertEqual(self.run_job(), "")

    def test_new_test_file_or_crate_must_be_registered(self) -> None:
        for name in ("wen/test_new.py", "study/verify_new.mjs", "wen/page.test.mjs"):
            self.write(name, "")
        self.write("wen/beta/Cargo.toml", '[package]\nname = "beta"\n')
        self.write("wen/beta/src/lib.rs", "#[cfg(test)]\nmod tests {\n    #[test]\n    fn b() {}\n}\n")
        said = self.errors()
        for name in ("wen/test_new.py", "study/verify_new.mjs", "wen/page.test.mjs", "beta"):
            self.assertRegex(said, f"unregistered .*: {name}")
        self.assertNotIn("archived", said)

    def test_a_deleted_file_must_leave_the_registry(self) -> None:
        (self.root / "wen/test_quick.py").unlink()
        self.assertIn("not there: wen/test_quick.py", self.errors())

    def test_a_job_that_stops_calling_the_runner_is_red(self) -> None:
        for old, new in (("run --job pages", "run --job other"), ("  pages:", "  page:"),
                         ("- run: python3", "# - run: python3"), ("    name: Pages", "    if: false")):
            with self.subTest(new=new):
                self.write(".github/workflows/ci.yml", CI.replace(old, new))
                self.assertIn("quick:", self.errors())

    def test_a_runner_that_names_the_test_only_in_a_comment_is_red(self) -> None:
        self.edit(".github/ci/tests.toml", '"wen/test_slow.py"', '"wen/test_gone.py"')
        self.write("wen/test_gone.py", PASSING)
        self.assertIn("wen/all.mjs does not name wen/test_gone.py", self.errors())
        self.edit(".github/workflows/ci.yml", "node wen/all.mjs", "true")
        self.assertIn("no workflow calls `wen/all.mjs`", self.errors())

    def test_a_crate_dropped_from_the_command_is_red(self) -> None:
        self.edit(".github/workflows/ci.yml", "-p alpha", "-p alpha-two")
        self.assertIn("does not test crate alpha", self.errors())

    def test_naming_a_test_in_another_job_or_a_build_is_not_enough(self) -> None:
        self.edit(".github/ci/tests.toml", 'crates = ["alpha"]', 'crates = ["gamma"]')
        self.assertIn("does not test crate gamma", self.errors())
        self.edit(".github/ci/tests.toml", 'in_job = "pages"', 'in_job = "release"')
        self.assertIn("job release of .github/workflows/ci.yml does not run on every push", self.errors())

    def test_discover_allows_only_the_listed_skip_reasons(self) -> None:
        self.edit(".github/ci/tests.toml", 'kind = "unittest"\nfiles = ["wen/test_quick.py"]',
                  'kind = "discover"\nfolder = "wen"\nallowed_skip_reasons = ["needs Lean"]')
        self.write("wen/test_slow.py", PASSING.replace("    def", "    @unittest.skip('needs Lean: absent')\n    def"))
        self.assertEqual(self.run_job(), "")
        self.write("wen/test_quick.py", PASSING.replace("    def", "    @unittest.skip('file gone')\n    def"))
        self.assertIn("does not allow: file gone", self.run_job())

    def test_unittest_allows_only_the_listed_skip_reasons(self) -> None:
        self.edit(
            ".github/ci/tests.toml",
            'kind = "unittest"\nfiles = ["wen/test_quick.py"]',
            'kind = "unittest"\nallowed_skip_reasons = ["macOS sandbox-exec required"]\nfiles = ["wen/test_quick.py"]',
        )
        self.write(
            "wen/test_quick.py",
            PASSING.replace("    def", "    @unittest.skip('macOS sandbox-exec required for Seatbelt')\n    def"),
        )
        self.assertEqual(self.run_job(), "")
        self.write(
            "wen/test_quick.py",
            PASSING.replace("    def", "    @unittest.skip('unexpected reason')\n    def"),
        )
        self.assertIn("does not allow: unexpected reason", self.run_job())

    def test_allowed_skip_reasons_fails_closed_when_reasons_unparseable(self) -> None:
        from unittest import mock

        self.edit(
            ".github/ci/tests.toml",
            'kind = "unittest"\nfiles = ["wen/test_quick.py"]',
            'kind = "unittest"\nallowed_skip_reasons = ["ok reason"]\nfiles = ["wen/test_quick.py"]',
        )
        self.write(
            "wen/test_quick.py",
            PASSING.replace("    def", "    @unittest.skip('ok reason')\n    def"),
        )
        # 1) Non-verbose runner: 1 skip, 0 parseable reasons -> fail closed.
        with mock.patch.object(
            registry,
            "commands",
            return_value=[[sys.executable, "-B", "-m", "unittest", "wen/test_quick.py"]],
        ):
            said = self.run_job()
        self.assertIn("reported 1 skipped test(s) but only 0 had parseable skip reasons", said)

        # 2) Mixed skips: 1 allowed string skip + 1 non-string skip (`None`, unquoted) -> fail closed.
        mixed = (
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    @unittest.skip('ok reason')\n"
            "    def test_allowed(self): pass\n"
            "    @unittest.skip(None)\n"
            "    def test_none(self): pass\n"
        )
        self.write("wen/test_quick.py", mixed)
        said_mixed = self.run_job()
        self.assertIn("reported 2 skipped test(s) but only 1 had parseable skip reasons", said_mixed)

    def test_allowed_skip_reasons_static_validation(self) -> None:
        cases = (
            ('kind = "python"\nallowed_skip_reasons = ["ok"]\nfiles = ["wen/test_quick.py"]',
             "only supported for kind 'unittest' or 'discover'"),
            ('kind = "unittest"\nallowed_skip_reasons = [""]\nfiles = ["wen/test_quick.py"]',
             "non-empty, non-blank strings"),
            ('kind = "unittest"\nallowed_skip_reasons = ["   "]\nfiles = ["wen/test_quick.py"]',
             "non-empty, non-blank strings"),
            ('kind = "unittest"\nallowed_skip_reasons = "ok"\nfiles = ["wen/test_quick.py"]',
             "non-empty, non-blank strings"),
        )
        for replacement, expected in cases:
            with self.subTest(expected=expected, replacement=replacement):
                self.write(
                    ".github/ci/tests.toml",
                    TESTS.replace('kind = "unittest"\nfiles = ["wen/test_quick.py"]', replacement),
                )
                self.assertIn(expected, self.errors())

    def test_unrun_needs_a_reason_and_excludes_run(self) -> None:
        self.edit(".github/ci/tests.toml", '"finished study"', '" "')
        self.assertIn("no reason", self.errors())
        self.edit(".github/ci/tests.toml", '"study/verify_once.py"', '"study/verify_once.py", "wen/test_quick.py"')
        self.assertIn("both run and unrun", self.errors())
        self.edit(".github/ci/tests.toml", 'reason = "long"\n', "")
        self.assertIn("slow: say why", self.errors())

    def test_run_is_red_on_failure_skip_and_nothing_run(self) -> None:
        for body, expected in (
            (PASSING.replace("assertTrue(True)", "assertTrue(False)"), "exited with"),
            (PASSING.replace("    def", "    @unittest.skip('no tool')\n    def"), "1 skipped, tests.toml allows 0"),
            ("import unittest\n", "quick:"),
        ):
            with self.subTest(expected=expected):
                self.write("wen/test_quick.py", body)
                self.assertIn(expected, self.run_job())
        self.assertIn("no group", self.run_job("unknown"))

    def test_a_discovered_folder_covers_only_what_discover_loads(self) -> None:
        self.edit(".github/ci/tests.toml", 'files = ["wen/test_quick.py"]', 'folder = "wen"')
        self.edit(".github/ci/tests.toml", 'kind = "unittest"', 'kind = "discover"')
        self.assertEqual(self.errors(), "")
        for name in ("wen/verify_new.py", "wen/new_test.py", "wen/test_page.mjs"):
            self.write(name, "")
        said = self.errors()
        for name in ("wen/verify_new.py", "wen/new_test.py", "wen/test_page.mjs"):
            self.assertIn(f"unregistered test file: {name}", said)
        self.edit(".github/ci/tests.toml", 'files = ["study/verify_once.py"]',
                  'folder = "study"\nfiles = ["wen/verify_new.py", "wen/new_test.py", "wen/test_page.mjs"]')
        self.assertEqual(self.errors(), "")

    def test_fewer_skips_than_allowed_is_green(self) -> None:
        self.edit(".github/ci/tests.toml", 'kind = "unittest"', 'kind = "unittest"\nallowed_skips = 1')
        self.assertEqual(self.run_job(), "")
        skip = "    @unittest.skip('no tool')\n    def"
        self.write("wen/test_quick.py", PASSING.replace("    def", skip) + "    @unittest.skip('x')\n    def test_y(self): pass\n")
        self.assertIn("2 skipped, tests.toml allows 1", self.run_job())

    def test_path_filtered_push_jobs_are_strictly_validated(self) -> None:
        filtered_ci = """\
name: x
on:
  push:
jobs:
  changes:
    outputs:
      wen_pages: ${{ steps.filter.outputs.wen_pages }}
    steps:
      - id: filter
        run: echo "wen_pages=true" >> "$GITHUB_OUTPUT"
  pages:
    name: Pages
    needs: changes
    if: ${{ needs.changes.outputs.wen_pages == 'true' || github.event_name == 'workflow_dispatch' }}
    steps:
      - run: python3 -B -O .github/ci/registry.py run --job pages
      - run: cargo test -p alpha
  extra-lean:
    needs: changes
    if: ${{ needs.changes.outputs.wen_pages == 'true' || github.event_name == 'workflow_dispatch' }}
    steps:
      - run: lake build
  release:
    if: github.event_name == 'workflow_dispatch'
    steps:
      - run: node wen/all.mjs
"""
        self.write(".github/workflows/ci.yml", filtered_ci)
        self.assertEqual(self.errors(), "")

        # Multiline YAML needs list also accepted
        self.write(".github/workflows/ci.yml", filtered_ci.replace("    needs: changes", "    needs:\n      - changes"))
        self.assertEqual(self.errors(), "")

        # Inline YAML needs list also accepted
        self.write(".github/workflows/ci.yml", filtered_ci.replace("    needs: changes", "    needs: [changes]"))
        self.assertEqual(self.errors(), "")

        # Planted faults that MUST all fail:
        faults = [
            # Missing needs: changes
            ("    needs: changes\n", "", "without `needs: changes`"),
            # Undeclared output flag
            ("outputs.wen_pages == 'true'", "outputs.missing_flag == 'true'", "does not declare output `missing_flag`"),
            # Missing workflow_dispatch fallback
            (" || github.event_name == 'workflow_dispatch'", "", "unapproved job-level `if:"),
            # Inverted boolean ('false' instead of 'true')
            ("outputs.wen_pages == 'true'", "outputs.wen_pages == 'false'", "unapproved job-level `if:"),
            # Hardcoded 'false' in changes outputs
            ("${{ steps.filter.outputs.wen_pages }}", "'false'", "must reference a step output"),
            # changes job itself gated with if:
            ("  changes:\n    outputs:", "  changes:\n    if: false\n    outputs:", "must not have a job-level `if:`"),
            # changes job declaring needs: (e.g. depending on a workflow_dispatch-only job)
            ("  changes:\n    outputs:", "  changes:\n    needs: release\n    outputs:", "must not declare `needs:`"),
            # workflow_dispatch-only masquerading as push
            (
                "if: ${{ needs.changes.outputs.wen_pages == 'true' || github.event_name == 'workflow_dispatch' }}",
                "if: github.event_name == 'workflow_dispatch'",
                "does not run on every push",
            ),
            # Unregistered-group job (extra-lean) with a typo in its path filter
            (
                "  extra-lean:\n    needs: changes\n    if: ${{ needs.changes.outputs.wen_pages == 'true'",
                "  extra-lean:\n    needs: changes\n    if: ${{ needs.changes.outputs.typo_flag == 'true'",
                "does not declare output `typo_flag`",
            ),
        ]
        for old, new, expected in faults:
            with self.subTest(expected=expected, old=old):
                self.write(".github/workflows/ci.yml", filtered_ci.replace(old, new, 1))
                self.assertIn(expected, self.errors())

    def test_counts_are_read_from_each_tool(self) -> None:
        self.assertEqual(registry.tally("node-test", "# tests 9\n# skipped 2\n# todo 0\n"), (9, 2))
        self.assertEqual(registry.tally("node-test", "ℹ tests 9\nℹ skipped 2\nℹ todo 1\n"), (9, 3))
        self.assertEqual(registry.tally("unittest", "Ran 4 tests in 0.1s\n\nOK (skipped=2)\n"), (4, 2))
        self.assertEqual(registry.tally("cargo", (
            "test result: ok. 3 passed; 0 failed; 1 ignored; 0 measured\n"
            "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured\n")), (5, 1))


if __name__ == "__main__":
    unittest.main()
