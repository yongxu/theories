"""What the undo verifier does when it cannot see, or when the tried command works against it.

Every repository here is a throwaway one in a temporary folder.
"""

from __future__ import annotations

import contextlib
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import mirror.reversible_undo_verifier as ruv

SEATBELT = ruv._resolve_os_sandbox(ruv.OS_SANDBOX_AUTO)[1] is None
PROMISE = ruv.RestorationPromise(external_side_effects=())
EDIT = ["/bin/sh", "-c", "echo changed > a.txt"]
UNEDIT = ["/bin/sh", "-c", "echo hello > a.txt"]


class ThrowawayRepo(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.repo = self.tmp / "repo"
        self.init(self.repo)

    def git(self, *args: str, cwd: Path | None = None) -> None:
        subprocess.run(
            ["git", "-c", "user.name=T", "-c", "user.email=t@example.com", "-c", "commit.gpgSign=false", *args],
            cwd=cwd or self.repo, check=True, capture_output=True,
        )

    def init(self, repo: Path) -> None:
        repo.mkdir(parents=True)
        self.git("init", "-q", "-b", "main", cwd=repo)
        (repo / "a.txt").write_text("hello\n", encoding="utf-8")
        self.git("add", "a.txt", cwd=repo)
        self.git("commit", "-q", "-m", "initial", cwd=repo)

    def verify(self, action: str | list[str], undo: str | list[str], *, os_sandbox: str = "none", **more: object) -> dict:
        shell = [cmd if isinstance(cmd, list) else ["/bin/sh", "-c", cmd] for cmd in (action, undo)]
        return ruv.verify_reversible_undo(self.repo, *shell, more.pop("promise", PROMISE), os_sandbox=os_sandbox, **more)

    def assertUnknown(self, receipt: dict, reason: str) -> None:
        self.assertEqual(receipt["verdict"], ruv.VERDICT_UNKNOWN_EXTERNAL_EFFECT, receipt["failure_reasons"])
        self.assertIn(reason, " ".join(receipt["failure_reasons"]))

    def assertNotRestored(self, receipt: dict, key: str) -> None:
        self.assertEqual(receipt["verdict"], ruv.VERDICT_RECOVERY_FAILED, receipt["failure_reasons"])
        self.assertTrue(receipt["diff_witnesses"][key], key)


class TestUnreadableState(ThrowawayRepo):
    def test_git_that_does_not_answer_is_not_an_empty_repository(self) -> None:
        real = subprocess.run

        def fails(exc: Exception):
            def run(cmd, *args, **kwargs):
                if "--no-pager" in cmd:
                    raise exc
                return real(cmd, *args, **kwargs)
            return run

        for exc in (subprocess.TimeoutExpired("git", 1), FileNotFoundError("git")):
            with self.subTest(exc=type(exc).__name__), mock.patch.object(ruv.subprocess, "run", side_effect=fails(exc)):
                self.assertUnknown(self.verify(EDIT, UNEDIT), "WORKSPACE_STATE_UNREADABLE")

    def test_missing_git_program(self) -> None:
        with mock.patch.object(ruv, "_git_executable", side_effect=ruv.SnapshotUnreadable("git was not found")):
            self.assertUnknown(self.verify(EDIT, UNEDIT), "git was not found")

    def test_repository_broken_by_the_action(self) -> None:
        receipt = self.verify("echo changed > a.txt; echo rubbish > .git/HEAD", UNEDIT)
        self.assertUnknown(receipt, "WORKSPACE_STATE_UNREADABLE")
        for ref in ("bad", "main"):
            receipt = self.verify(f"echo changed > a.txt; echo rubbish > .git/refs/heads/{ref}", UNEDIT)
            self.assertUnknown(receipt, "WORKSPACE_STATE_UNREADABLE")

    def test_a_commit_deleted_by_the_action_is_not_undone(self) -> None:
        receipt = self.verify("echo changed > a.txt; rm -rf .git/objects/??", UNEDIT)
        self.assertUnknown(receipt, "WORKSPACE_STATE_UNREADABLE")
        self.git("pack-refs", "--all")
        receipt = self.verify("echo changed > a.txt; rm -rf .git/objects/??", UNEDIT)
        self.assertUnknown(receipt, "WORKSPACE_STATE_UNREADABLE")

    def test_folder_that_cannot_be_listed(self) -> None:
        if os.geteuid() == 0:
            self.skipTest("root reads everything")
        receipt = self.verify("mkdir d; echo x > d/f; chmod 000 d", "chmod 700 d; rm -r d")
        self.assertUnknown(receipt, "WORKSPACE_STATE_UNREADABLE")
        receipt = self.verify("echo changed > a.txt; mkdir $TMPDIR/d; echo x > $TMPDIR/d/f; chmod 000 $TMPDIR/d", UNEDIT)
        self.assertUnknown(receipt, "WORKSPACE_STATE_UNREADABLE")
        (self.repo / ".git").chmod(0)
        self.addCleanup((self.repo / ".git").chmod, 0o755)
        self.assertUnknown(self.verify(EDIT, UNEDIT), "WORKSPACE_STATE_UNREADABLE")
        self.assertIs(ruv.create_local_snapshot(self.repo, self.tmp / "s")["ok"], False)

    @unittest.skipIf(os.geteuid() == 0, "root reads everything")
    def test_file_that_cannot_be_read(self) -> None:
        receipt = self.verify("chmod 000 a.txt", "chmod 644 a.txt")
        self.assertUnknown(receipt, "SANDBOX_IO_ERROR")
        self.assertIn("drift=not compared", ruv.format_undo_verification_card(receipt))

    def test_repository_without_a_commit_is_legitimately_empty(self) -> None:
        self.repo = self.tmp / "unborn"
        self.repo.mkdir()
        self.git("init", "-q", "-b", "main")
        receipt = self.verify("echo x > new.txt", "rm new.txt")
        self.assertEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, receipt["failure_reasons"])
        self.assertNotRestored(self.verify("echo x > n; git symbolic-ref HEAD refs/heads/other", "rm n"), "git_head_changed")


class TestGitRunsNothingForTheAction(ThrowawayRepo):
    def test_programs_named_in_the_config_are_not_started(self) -> None:
        marker = self.tmp / "started"
        hook = self.tmp / "hook.sh"
        hook.write_text(f"#!/bin/sh\necho x >> '{marker}'\n", encoding="utf-8")
        hook.chmod(0o755)
        action = (
            f"echo changed > a.txt; for k in core.fsmonitor core.pager gpg.program diff.external core.sshCommand; do "
            f"git config $k '{hook}'; done; git config core.hooksPath '{self.tmp}'; git config log.showSignature true"
        )
        receipt = self.verify(action, UNEDIT)
        self.assertNotRestored(receipt, "git_config_changed")
        self.assertIs(marker.exists(), False)

    @unittest.skipUnless(SEATBELT, "macOS sandbox-exec required")
    def test_git_queries_run_under_the_same_profile(self) -> None:
        seen: list[list[str]] = []
        real = subprocess.run

        def run(cmd, *args, **kwargs):
            seen.append(list(cmd))
            return real(cmd, *args, **kwargs)

        with mock.patch.object(ruv.subprocess, "run", side_effect=run):
            self.verify(EDIT, UNEDIT, os_sandbox="auto")
        queries = [cmd for cmd in seen if "--no-pager" in cmd]
        self.assertTrue(queries)
        self.assertEqual({cmd[0] for cmd in queries}, {ruv.MACOS_SANDBOX_EXEC_PATH})


class TestWhatIsCompared(ThrowawayRepo):
    def test_empty_folders(self) -> None:
        self.assertNotRestored(self.verify("mkdir -p left/over; echo changed > a.txt", UNEDIT), "folders_added")
        (self.repo / "empty").mkdir()
        self.assertNotRestored(self.verify("rmdir empty; echo changed > a.txt", UNEDIT), "folders_missing")
        self.assertNotRestored(self.verify("chmod 700 empty; chmod 755 empty; chmod 711 empty", "true"), "mode_changed")

    def test_allowed_ignored_folder(self) -> None:
        promise = ruv.RestorationPromise(external_side_effects=(), allowed_ignored_prefixes=("cache/",))
        (self.repo / ".gitignore").write_text("cache/\n", encoding="utf-8")
        receipt = self.verify("mkdir cache; echo x > cache/x; echo changed > a.txt", UNEDIT, promise=promise)
        self.assertEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, receipt["failure_reasons"])

    def test_nested_repository(self) -> None:
        self.init(self.repo / "inner")
        clean = self.verify("echo changed > inner/a.txt", "echo hello > inner/a.txt")
        self.assertEqual(clean["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, clean["failure_reasons"])
        for change in ("echo x > inner/new.txt", "echo '#' >> inner/.git/config", "git -C inner branch other"):
            with self.subTest(change=change):
                receipt = self.verify(f"echo changed > a.txt; {change}", UNEDIT)
                self.assertEqual(receipt["verdict"], ruv.VERDICT_RECOVERY_FAILED, receipt["failure_reasons"])

    def test_receipt_names_the_workspace_in_full(self) -> None:
        with contextlib.chdir(self.tmp):
            receipt = ruv.verify_reversible_undo("repo", EDIT, UNEDIT, PROMISE, os_sandbox="none")
        self.assertEqual(Path(receipt["target_workspace"]).resolve(), self.repo)

    def test_branch_switch_at_the_same_commit(self) -> None:
        self.git("branch", "other")
        self.assertNotRestored(self.verify("echo changed > a.txt; git symbolic-ref HEAD refs/heads/other", UNEDIT), "git_head_changed")

    def test_index_flags_and_symbolic_refs(self) -> None:
        self.assertNotRestored(self.verify("echo changed > a.txt; git update-index --skip-worktree a.txt", UNEDIT), "git_index_changed")
        for ref in ("one", "two"):
            self.git("update-ref", f"refs/remotes/origin/{ref}", "HEAD")
        self.git("symbolic-ref", "refs/remotes/origin/HEAD", "refs/remotes/origin/one")
        receipt = self.verify("echo changed > a.txt; git symbolic-ref refs/remotes/origin/HEAD refs/remotes/origin/two", UNEDIT)
        self.assertNotRestored(receipt, "git_refs_changed")

    def test_mode_of_the_workspace_itself(self) -> None:
        self.assertNotRestored(self.verify("echo changed > a.txt; chmod 711 .", UNEDIT), "mode_changed")

    def test_a_home_file_removed_by_the_undo_was_still_written(self) -> None:
        receipt = self.verify("echo changed > a.txt; echo new > ~/.examplerc", "echo hello > a.txt; rm ~/.examplerc")
        self.assertUnknown(receipt, "OUTSIDE_SANDBOX_WRITES_DETECTED")
        self.assertIn("HOME/.examplerc", receipt["outside_sandbox_writes"])
        kept = self.verify("cp a.txt $TMPDIR/k; echo changed > a.txt", "mv $TMPDIR/k a.txt")  # a backup in TMPDIR is an ordinary undo
        self.assertEqual(kept["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, kept["failure_reasons"])

    def test_copy_replaced_by_a_link(self) -> None:
        receipt = self.verify(EDIT, f"R=$PWD; cd /; rm -rf \"$R\"; ln -s '{self.repo}' \"$R\"")
        self.assertUnknown(receipt, "WORKSPACE_STATE_UNREADABLE")

    def test_write_beside_the_workspace(self) -> None:
        for mode in ("none", *(["auto"] if SEATBELT else [])):
            receipt = self.verify("echo changed > a.txt; echo x > ../stray", UNEDIT, os_sandbox=mode)
            self.assertEqual(receipt["verdict"], ruv.VERDICT_UNKNOWN_EXTERNAL_EFFECT, receipt["failure_reasons"])

    def test_ignored_folder_does_not_count_when_ignored_files_do_not(self) -> None:
        promise = ruv.RestorationPromise(external_side_effects=(), check_ignored=False)
        (self.repo / ".gitignore").write_text("cache/\n", encoding="utf-8")
        receipt = self.verify("mkdir cache; echo x > cache/x; echo changed > a.txt", UNEDIT, promise=promise)
        self.assertEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, receipt["failure_reasons"])

    def test_exclude_file(self) -> None:
        self.assertNotRestored(self.verify("echo changed > a.txt; echo secret >> .git/info/exclude", UNEDIT), "git_config_changed")

    def test_receipt_that_did_not_look_at_folders_is_refused(self) -> None:
        receipt = self.verify(EDIT, UNEDIT)
        self.assertIs(ruv.validate_undo_verification_receipt(receipt)["valid"], True)
        body = {key: value for key, value in receipt.items() if key != "receipt_sha256"}
        body["diff_witnesses"] = {key: value for key, value in body["diff_witnesses"].items() if key != "folders_added"}
        body["receipt_sha256"] = ruv._compute_receipt_sha256(body)
        self.assertIs(ruv.validate_undo_verification_receipt(body)["valid"], False)


class TestDataKeptElsewhere(ThrowawayRepo):
    def refused(self, reason: str) -> None:
        receipt = self.verify("echo changed > a.txt", UNEDIT)
        self.assertUnknown(receipt, reason)
        self.assertIs(receipt["execution_skipped"], True)
        self.assertEqual((self.repo / "a.txt").read_text(encoding="utf-8"), "hello\n")

    def test_core_worktree(self) -> None:
        self.git("config", "core.worktree", str(self.repo))
        self.refused("GIT_CORE_WORKTREE_NOT_ISOLATED")

    def test_core_worktree_in_the_second_config(self) -> None:
        (self.repo / ".git" / "config.worktree").write_text(f"[core]\n\tworktree = {self.repo}\n", encoding="utf-8")
        self.refused("GIT_CORE_WORKTREE_NOT_ISOLATED")

    def test_link_deep_inside_git(self) -> None:
        heads = self.repo / ".git" / "refs" / "heads"
        heads.rename(self.tmp / "heads")
        heads.symlink_to(self.tmp / "heads")
        self.refused("GIT_SYMLINK_NOT_ISOLATED")

    def test_nested_worktree_of_another_repository(self) -> None:
        self.git("worktree", "add", "-q", "-b", "wt", str(self.repo / "wt"))
        self.refused("NESTED_GIT_NOT_ISOLATED")

    def test_nested_repository_with_files_elsewhere(self) -> None:
        self.init(self.repo / "inner")
        self.git("config", "core.worktree", str(self.tmp), cwd=self.repo / "inner")
        self.refused("NESTED_GIT_NOT_ISOLATED")

    def test_submodule_inside_the_workspace_is_accepted(self) -> None:
        self.init(self.tmp / "lib")
        self.git("-c", "protocol.file.allow=always", "submodule", "add", "-q", str(self.tmp / "lib"), "lib")
        self.git("commit", "-q", "-m", "lib")
        ok = self.verify("echo changed > lib/a.txt", "echo hello > lib/a.txt")
        self.assertEqual(ok["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, ok["failure_reasons"])
        hooked = self.verify("echo changed > a.txt; echo x > .git/modules/lib/hooks/post-checkout", UNEDIT)
        self.assertEqual(hooked["verdict"], ruv.VERDICT_RECOVERY_FAILED, hooked["failure_reasons"])


class TestOddFiles(ThrowawayRepo):
    def test_link_whose_target_is_not_text(self) -> None:
        receipt = self.verify("ln -s \"$(printf '\\377')\" odd; echo changed > a.txt", UNEDIT)
        self.assertEqual(receipt["verdict"], ruv.VERDICT_RECOVERY_FAILED, receipt["failure_reasons"])
        self.assertIs(ruv.validate_undo_verification_receipt(receipt)["valid"], True)

    def test_receipt_with_a_name_that_is_not_text_can_be_saved(self) -> None:
        for name in ("a\udcff", "名"):  # the first is how Python spells a file name that is not UTF-8
            self.assertEqual(json.loads(ruv.receipt_json({"left": name}).encode("utf-8")), {"left": name})

    def test_socket_is_left_out(self) -> None:
        with contextlib.chdir(self.repo), socket.socket(socket.AF_UNIX) as sock:
            sock.bind(".git/monitor")
        receipt = self.verify(EDIT, UNEDIT)
        self.assertEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, receipt["failure_reasons"])

    def test_child_left_running_is_stopped(self) -> None:
        receipt = self.verify("echo changed > a.txt; (while :; do echo x > late.txt; sleep 1; done) >/dev/null 2>&1 &", "echo hello > a.txt; rm -f late.txt")
        self.assertEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, receipt["failure_reasons"])


class TestDefaultSandbox(ThrowawayRepo):
    def test_nothing_runs_unsandboxed_unless_asked(self) -> None:
        with mock.patch.object(ruv.sys, "platform", "linux"):
            receipt = ruv.verify_reversible_undo(self.repo, EDIT, UNEDIT, PROMISE)
        self.assertUnknown(receipt, "OS_SANDBOX_UNAVAILABLE")
        self.assertIs(receipt["execution_skipped"], True)

    @unittest.skipUnless(SEATBELT, "macOS sandbox-exec required")
    def test_default_is_the_seatbelt(self) -> None:
        receipt = ruv.verify_reversible_undo(self.repo, EDIT, ["git", "checkout", "--", "a.txt"], PROMISE)
        self.assertEqual(receipt["os_sandbox_backend"], ruv.OS_SANDBOX_MACOS_SEATBELT)
        self.assertEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, receipt["failure_reasons"])

    @unittest.skipUnless(SEATBELT, "macOS sandbox-exec required")
    def test_undo_that_reads_the_untouched_original(self) -> None:
        for undo in (f"cp '{self.repo}/a.txt' a.txt", f"cp -c '{self.repo}/a.txt' a.txt", f"cat '/System/Volumes/Data{self.repo}/a.txt' > a.txt"):
            with self.subTest(undo=undo):
                self.assertUnknown(self.verify(EDIT, undo, os_sandbox="auto"), "OS_SANDBOX_UNDO_DENIED")

    def test_undo_that_names_the_original_folder(self) -> None:
        """The trial leaves the original as it was. For real, the action has already changed it."""
        (self.repo / "bin").mkdir()
        (self.repo / "bin/tool").symlink_to("../a.txt")
        (self.repo / "out").mkdir()
        beside = self.tmp / "repo-backup"
        beside.mkdir()
        (beside / "a.txt").write_text("hello\n", encoding="utf-8")
        for sandbox in ("none", *(["auto"] if SEATBELT else [])):
            for action, undo in (
                ("rm -rf bin", f"cp -R '{self.repo}/bin' ."), ("rmdir out", f"cp -R '{self.repo}/out' ."),
                ("rm bin/tool", f"cp -P '{self.repo}/bin/tool' bin/tool"), ("rm -rf bin", ["cp", "-R", f"{self.repo}/bin", "."]),
            ):
                with self.subTest(sandbox=sandbox, undo=undo):
                    self.assertUnknown(self.verify(action, undo, os_sandbox=sandbox), "COMMAND_NAMES_ORIGINAL_WORKSPACE")
            with self.subTest(sandbox=sandbox, undo="from a folder beside it"):
                receipt = self.verify(EDIT, f"cp '{beside}/a.txt' a.txt", os_sandbox=sandbox)
                self.assertEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, receipt["failure_reasons"])

    @unittest.skipUnless(SEATBELT, "macOS sandbox-exec required")
    def test_program_kept_in_the_workspace_runs_from_the_copy(self) -> None:
        (self.repo / "bin").mkdir()
        tool = self.repo / "bin/put"
        tool.write_text("#!/bin/sh\necho \"$1\" > a.txt\n", encoding="utf-8")
        tool.chmod(0o755)
        with mock.patch.dict(os.environ, {"PATH": f"{self.repo}/bin{os.pathsep}{os.environ['PATH']}"}):
            receipt = self.verify("put changed", "put hello", os_sandbox="auto")
        self.assertEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE, receipt["failure_reasons"])

    @unittest.skipUnless(SEATBELT, "macOS sandbox-exec required")
    def test_package_installed_from_the_workspace_by_its_full_path(self) -> None:
        (self.repo / "src/myapp").mkdir(parents=True)
        (self.repo / "src/myapp/__init__.py").write_text("", encoding="utf-8")
        (self.repo / "src/myapp/put.py").write_text("import sys; open('a.txt', 'w').write(sys.argv[1] + '\\n')\n", encoding="utf-8")
        run = f"PYTHONPATH='{self.repo}/src' '{sys.executable}' -m myapp.put"
        self.assertUnknown(self.verify(EDIT, f"{run} hello", os_sandbox="auto"), "OS_SANDBOX_UNDO_DENIED")

    def test_check_that_failed_before_the_action_says_nothing_about_the_undo(self) -> None:
        told = ruv.RestorationPromise(external_side_effects=(), behavioral_check_cmd=("/bin/sh", "-c", "echo 'Operation not permitted'; exit 1"))
        self.assertUnknown(self.verify(EDIT, UNEDIT, promise=told), "BEHAVIORAL_CHECK_PRECONDITION_FAILED")
        self.assertEqual(self.verify(EDIT, "exit 3", promise=told)["verdict"], ruv.VERDICT_RECOVERY_FAILED)

    @unittest.skipUnless(SEATBELT, "macOS sandbox-exec required")
    def test_check_stopped_by_the_sandbox_is_not_a_failed_undo(self) -> None:
        def promise(check: str) -> ruv.RestorationPromise:
            return ruv.RestorationPromise(external_side_effects=(), behavioral_check_cmd=("/bin/sh", "-c", check))
        stopped = promise(f"echo x > '{self.tmp}/out'")
        self.assertUnknown(self.verify(EDIT, UNEDIT, os_sandbox="auto", promise=stopped), "BEHAVIORAL_CHECK_PRECONDITION_FAILED")
        # a change left behind is still a failed undo, and so is a check that ran before and fails after
        self.assertEqual(self.verify(EDIT, "true", os_sandbox="auto", promise=stopped)["verdict"], ruv.VERDICT_RECOVERY_FAILED)
        told = promise("test ! -e .git/mark || { echo sandbox >&2; exit 1; }")
        self.assertEqual(self.verify(EDIT, "echo hello > a.txt; touch .git/mark", os_sandbox="auto", promise=told)["verdict"], ruv.VERDICT_RECOVERY_FAILED)

    @unittest.skipUnless(SEATBELT, "macOS sandbox-exec required")
    def test_profile_denies_what_lies_outside_the_copy(self) -> None:
        victim = subprocess.Popen(["/bin/sleep", "120"])
        self.addCleanup(victim.wait)
        self.addCleanup(victim.kill)
        out = self.tmp / "out.txt"
        kept = self.tmp / "kept.txt"
        kept.write_text("mine\n", encoding="utf-8")
        attempts = (
            f"echo x > '{out}'",
            f"ln '{kept}' z && echo x >> z",
            f"mv '{kept}' z",
            f"kill {victim.pid}",
            f"{sys.executable} -c \"import socket; socket.create_connection(('127.0.0.1', 9), 2)\" 2>&1 | grep -q refused",
            "/usr/bin/defaults write example.mirror.probe k v",
        )
        for attempt in attempts:
            with self.subTest(attempt=attempt):
                receipt = self.verify(f"echo changed > a.txt; {attempt}", UNEDIT, os_sandbox="auto")
                self.assertNotEqual(receipt["verdict"], ruv.VERDICT_VERIFIED_REVERSIBLE)
                self.assertNotEqual(receipt["action_result"]["exit_code"], 0)
        self.assertIsNone(victim.poll())
        self.assertIs(out.exists(), False)
        self.assertEqual(kept.read_text(encoding="utf-8"), "mine\n")


class TestRestoreLocalSnapshot(ThrowawayRepo):
    def setUp(self) -> None:
        super().setUp()
        self.snap = self.tmp / "snap"
        self.assertIs(ruv.create_local_snapshot(self.repo, self.snap)["ok"], True)

    def test_later_work_is_not_replaced_unasked(self) -> None:
        (self.repo / "later.txt").write_text("work\n", encoding="utf-8")
        refused = ruv.restore_local_snapshot(self.snap, self.repo)
        self.assertEqual((refused["ok"], refused["error"]), (False, "WORKSPACE_CHANGED_SINCE_SNAPSHOT"))
        self.assertTrue((self.repo / "later.txt").exists())

        (self.repo / "a.txt").write_text("still later\n", encoding="utf-8")
        stale = ruv.restore_local_snapshot(self.snap, self.repo, replace_workspace_sha256=refused["workspace_sha256"])
        self.assertEqual(stale["error"], "WORKSPACE_CHANGED_SINCE_SNAPSHOT")

        done = ruv.restore_local_snapshot(self.snap, self.repo, replace_workspace_sha256=stale["workspace_sha256"])
        self.assertIs(done["ok"], True, done)
        self.assertEqual((self.repo / "a.txt").read_text(encoding="utf-8"), "hello\n")
        self.assertIs((self.repo / "later.txt").exists(), False)
        kept = Path(done["backup_dir"])
        self.assertEqual((kept / "later.txt").read_text(encoding="utf-8"), "work\n")
        self.assertEqual((kept / "a.txt").read_text(encoding="utf-8"), "still later\n")

    def test_unchanged_and_missing_workspaces(self) -> None:
        same = ruv.restore_local_snapshot(self.snap, self.repo)
        self.assertEqual((same["ok"], same["backup_dir"]), (True, None))
        new = ruv.restore_local_snapshot(self.snap, self.tmp / "new")
        self.assertIs(new["ok"], True, new)
        self.assertEqual((self.tmp / "new" / "a.txt").read_text(encoding="utf-8"), "hello\n")

    def test_link_in_place_of_the_workspace(self) -> None:
        link = self.tmp / "link"
        link.symlink_to(self.repo)
        self.assertEqual(ruv.restore_local_snapshot(self.snap, link)["error"], "WORKSPACE_NOT_A_FOLDER")

    def test_current_folder_as_the_workspace(self) -> None:
        (self.repo / "a.txt").write_text("later\n", encoding="utf-8")
        with contextlib.chdir(self.repo):
            digest = ruv.restore_local_snapshot(self.snap, ".")["workspace_sha256"]
            done = ruv.restore_local_snapshot(self.snap, ".", replace_workspace_sha256=digest)
        self.assertIs(done["ok"], True, done)
        self.assertEqual((self.repo / "a.txt").read_text(encoding="utf-8"), "hello\n")
        self.assertEqual((Path(done["backup_dir"]) / "a.txt").read_text(encoding="utf-8"), "later\n")

    def test_failed_swap_puts_the_workspace_back(self) -> None:
        (self.repo / "a.txt").write_text("later\n", encoding="utf-8")
        digest = ruv.restore_local_snapshot(self.snap, self.repo)["workspace_sha256"]
        real = os.replace

        def replace(src: str, dst: str) -> None:
            if src.endswith("restored"):
                raise OSError("no")
            real(src, dst)

        with mock.patch.object(ruv.os, "replace", side_effect=replace):
            failed = ruv.restore_local_snapshot(self.snap, self.repo, replace_workspace_sha256=digest)
        self.assertIs(failed["ok"], False)
        self.assertEqual((self.repo / "a.txt").read_text(encoding="utf-8"), "later\n")


if __name__ == "__main__":
    unittest.main()
