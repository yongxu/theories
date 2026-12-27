"""Unit tests for mirror.tools.destructive_tripwire."""
from __future__ import annotations

import ast
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.tools import destructive_tripwire as dt  # noqa: E402

SOURCE_PATH = REPO_ROOT / "mirror" / "tools" / "destructive_tripwire.py"
JUDGMENT_WORDS = ("unsafe", "forbidden", "dangerous", "prohibited", "illegal", "violation")


class TestDenylistClasses(unittest.TestCase):
    def _expect_hit(self, cmd: str, expected_class: str) -> None:
        hit = dt.check_command(cmd)
        self.assertIsNotNone(hit, f"expected hit for {cmd!r}")
        assert_class, target = hit
        self.assertEqual(assert_class, expected_class, cmd)
        reason = dt.format_reason(assert_class, target)
        self.assertIn(expected_class, reason)
        self.assertIn("git status --short --ignored", reason)
        self.assertIn("refs/salvage/", reason)
        low = reason.lower()
        for word in JUDGMENT_WORDS:
            self.assertNotIn(word, low)

    def test_1_worktree_remove_bare_and_force(self) -> None:
        self._expect_hit("git worktree remove ../old-wt", "git_worktree_remove")
        self._expect_hit("git worktree remove --force ../old-wt", "git_worktree_remove")
        self._expect_hit("git worktree remove -f ../old-wt", "git_worktree_remove")
        self._expect_hit("git -C /tmp/repo worktree remove wt-a", "git_worktree_remove")
        self._expect_hit("cd repo && git worktree remove wt-b", "git_worktree_remove")

    def test_2_branch_force_delete(self) -> None:
        self._expect_hit("git branch -D feat/old", "git_branch_force_delete")
        self._expect_hit("git branch -Dr feat/old", "git_branch_force_delete")
        self._expect_hit("git branch --delete --force feat/old", "git_branch_force_delete")
        self._expect_hit("git branch -d -f feat/old", "git_branch_force_delete")
        self._expect_hit("git branch --delete -f feat/old", "git_branch_force_delete")

    def test_3_reset_hard(self) -> None:
        self._expect_hit("git reset --hard", "git_reset_hard")
        self._expect_hit("git reset --hard HEAD~1", "git_reset_hard")
        self._expect_hit("git -C /repo reset --hard origin/main", "git_reset_hard")

    def test_4_clean_destructive(self) -> None:
        for cmd in (
            "git clean -f",
            "git clean --force",
            "git clean -d",
            "git clean -x",
            "git clean -X",
            "git clean -fd",
            "git clean -fx",
            "git clean -xdf",
        ):
            self._expect_hit(cmd, "git_clean_destructive")

    def test_5_prune_and_gc_prune(self) -> None:
        for cmd in (
            "git prune",
            "git prune --expire now",
            "git gc --prune",
            "git gc --prune=now",
            "git gc --prune=2.weeks.ago",
        ):
            self._expect_hit(cmd, "git_prune")

    def test_6_push_force_and_delete(self) -> None:
        for cmd in (
            "git push --force origin main",
            "git push -f origin feature",
            "git push --force-with-lease origin feature",
            "git push --force-with-lease=main:abc123 origin main",
            "git push --delete origin old-branch",
            "git push -d origin old-branch",
            "git push origin +main",
            "git push origin +HEAD:refs/heads/main",
        ):
            self._expect_hit(cmd, "git_push_force")

    def test_7_frozen_file_mutations(self) -> None:
        for path in (
            "FREEZE-SPEC.json",
            "empirical/agents/q11/FREEZE-SPEC.json",
            "empirical/agents/x/FREEZE-SPEC-v2.json",
            ".github/ci/freeze-baseline.json",
            "./.github/ci/freeze-baseline.json",
            "/repo/.github/ci/freeze-baseline.json",
        ):
            hit = dt.check_path(path)
            self.assertIsNotNone(hit, path)
            self.assertEqual(hit[0], "frozen_file_mutation")

        for cmd in (
            "echo '{}' > FREEZE-SPEC.json",
            "echo x>FREEZE-SPEC.json",
            'echo \'{}\' > "FREEZE-SPEC.json"',
            "echo '{}' >> empirical/agents/a/FREEZE-SPEC.json",
            "jq '.x=1' in.json > .github/ci/freeze-baseline.json",
            "echo x | tee FREEZE-SPEC.json",
            "rm FREEZE-SPEC.json",
            "mv FREEZE-SPEC.json /tmp/x.json",
            "cp /tmp/x.json .github/ci/freeze-baseline.json",
            "sed -i '' 's/a/b/' FREEZE-SPEC.json",
            "perl -pi -e 's/a/b/' .github/ci/freeze-baseline.json",
            "python3 -c 'open(\"FREEZE-SPEC.json\", \"w\").write(\"{}\")'",
            "python3 -c 'open(\"FREEZE-SPEC.json\", mode=\"a+\").write(\"{}\")'",
            "python3 -c 'from pathlib import Path; Path(\"FREEZE-SPEC.json\").write_text(\"{}\")'",
            "python3 -c 'import os; os.replace(\"tmp.json\", \"FREEZE-SPEC.json\")'",
            "python3 -c 'from pathlib import Path; Path(\"tmp.json\").replace(\"FREEZE-SPEC.json\")'",
            "git rm FREEZE-SPEC.json",
        ):
            self._expect_hit(cmd, "frozen_file_mutation")


class TestBenignSilence(unittest.TestCase):
    BENIGN_COMMANDS = (
        "mkdir -p build/out",
        "cp src/a.py src/b.py",
        "mv tmp/old.txt tmp/new.txt",
        "jq '.items[]' data.json",
        "awk '{print $1}' log.txt",
        "pytest mirror/tests/test_x.py",
        "cargo test --manifest-path wen/Cargo.toml -p foo",
        "./formal/lakew build Dao.Core.Kernel.FiniteLog",
        "git commit -m 'document git reset --hard and git worktree remove'",
        "git rebase main",
        "git branch -d feat/merged",
        "git clean -n",
        "git clean -nd",
        "git clean -nfd",
        "git clean -xdf --dry-run",
        "git stash push -m wip",
        "git push origin main",
        "git push -u origin feat/new",
        "git status --short --ignored",
        "cat FREEZE-SPEC.json",
        "jq . empirical/agents/x/FREEZE-SPEC.json",
        "cp FREEZE-SPEC.json /tmp/backup-freeze.json",
        "cp -t /tmp a.json FREEZE-SPEC.json",
        "cp --target-directory=/tmp a.json .github/ci/freeze-baseline.json",
        "git gc",
        "git reset --soft HEAD~1",
        "python3 -B -O -c 'import json; print(len(json.load(open(\"FREEZE-SPEC.json\"))))'",
        "python3 -c \"print(open('.github/ci/freeze-baseline.json').read())\"",
        "python3 -c \"print(open('empirical/agents/x/FREEZE-SPEC.json', 'r').read())\"",
        "python3 -c \"print(open('FREEZE-SPEC.json', encoding='utf-8', errors='replace').read().replace('a', 'b'))\"",
        "grep 'git branch -D' docs/notes.md",
    )

    def test_zero_false_triggers_on_benign_commands(self) -> None:
        for cmd in self.BENIGN_COMMANDS:
            self.assertIsNone(dt.check_command(cmd), f"false trigger on: {cmd!r}")

    def test_non_frozen_paths_benign(self) -> None:
        for path in ("mirror/tools/README.md", "FREEZE-SPEC.json.bak", "docs/freeze-notes.json"):
            self.assertIsNone(dt.check_path(path), path)


class TestProtocolLoggingAndConstraints(unittest.TestCase):
    def _run_hook(self, payload: dict[str, object], log_path: Path) -> str:
        buf = io.StringIO()
        with mock.patch.object(sys, "stdin", io.StringIO(json.dumps(payload))), mock.patch.object(
            sys, "stdout", buf
        ), mock.patch.dict("os.environ", {dt.LOG_ENV_VAR: str(log_path)}):
            rc = dt.main([])
        self.assertEqual(rc, 0)
        return buf.getvalue()

    def test_hook_protocol_ask_and_benign_and_log(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "tripwire_14d.jsonl"
            out_hit = self._run_hook(
                {"tool_name": "Bash", "tool_input": {"command": "git worktree remove ../wt"}},
                log,
            )
            parsed = json.loads(out_hit)
            hook = parsed["hookSpecificOutput"]
            self.assertEqual(hook["hookEventName"], "PreToolUse")
            self.assertEqual(hook["permissionDecision"], "ask")
            self.assertIn("git_worktree_remove", hook["permissionDecisionReason"])

            out_write = self._run_hook(
                {"tool_name": "Write", "tool_input": {"file_path": "empirical/a/FREEZE-SPEC.json"}},
                log,
            )
            self.assertEqual(json.loads(out_write)["hookSpecificOutput"]["permissionDecision"], "ask")

            out_edit = self._run_hook(
                {"tool_name": "Edit", "tool_input": {"file_path": ".github/ci/freeze-baseline.json"}},
                log,
            )
            self.assertEqual(json.loads(out_edit)["hookSpecificOutput"]["permissionDecision"], "ask")

            out_benign = self._run_hook(
                {"tool_name": "Bash", "tool_input": {"command": "git status --short"}},
                log,
            )
            self.assertEqual(out_benign, "")

            rows = [json.loads(line) for line in log.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(len(rows), 4)
            self.assertEqual(rows[0]["cmd_class"], "git_worktree_remove")
            self.assertTrue(rows[0]["prompted"])
            self.assertEqual(rows[0]["tool_name"], "Bash")
            self.assertIsNone(rows[3]["cmd_class"])
            self.assertFalse(rows[3]["prompted"])
            for row in rows:
                self.assertEqual(set(row.keys()), {"timestamp_utc", "cmd_class", "prompted", "tool_name"})

    def test_log_refuses_inside_git_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / ".git").mkdir()
            repo_log = Path(tmp) / "sub" / "tripwire.jsonl"
            dt._append_log(repo_log, cmd_class="git_prune", prompted=True, tool_name="Bash")
            self.assertFalse(repo_log.exists())

    def test_cli_dry_run_exit_codes(self) -> None:
        out = io.StringIO()
        with mock.patch.object(sys, "stdout", out):
            self.assertEqual(dt.main(["--check-cmd", "git branch -d old"]), 0)
            self.assertEqual(out.getvalue(), "")
            self.assertEqual(dt.main(["--check-cmd", "git branch -D old"]), 1)
            self.assertIn("git_branch_force_delete", out.getvalue())
            self.assertEqual(dt.main(["--check-path", "FREEZE-SPEC.json"]), 1)
            self.assertEqual(dt.main(["--check-path", "README.md"]), 0)

    def test_zero_bare_asserts_and_zero_floats_in_module(self) -> None:
        tree = ast.parse(SOURCE_PATH.read_text(encoding="utf-8"))
        bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        float_lits = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
        float_calls = [
            n
            for n in ast.walk(tree)
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
        ]
        self.assertEqual(bare_asserts, [])
        self.assertEqual(float_lits, [])
        self.assertEqual(float_calls, [])


if __name__ == "__main__":
    unittest.main()
