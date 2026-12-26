import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import time
import unittest

SCRIPT = Path(__file__).with_name("in_slot.sh")


class InSlotTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        self.slot_dir = self.tmp / "light-slots"
        # Provide deterministic low-load sysctl stub by default so tests never depend on host load.
        self._install_sysctl("2.50")

    def _install_sysctl(self, load_1m: str):
        stub = self.bin / "sysctl"
        stub.write_text(f'#!/bin/sh\necho "{{ {load_1m} 2.00 1.50 }}"\n')
        stub.chmod(0o755)

    def _install_bonfire(self, body: str | None = None):
        fake = self.bin / "bonfire-collab"
        if body is None:
            body = 'echo "slot:$1 $2 $3 $4"\nshift 4\nexec "$@"'
        fake.write_text(f"#!/bin/sh\n{body}\n")
        fake.chmod(0o755)

    def _install_lake(self, body: str = 'echo "lake threads=${LEAN_NUM_THREADS:-unset} $*"'):
        fake = self.bin / "lake"
        fake.write_text(f"#!/bin/sh\n{body}\n")
        fake.chmod(0o755)

    def run_it(self, *cmd, tool=False, stdin_text: str | None = None, **env):
        if tool:
            self._install_bonfire()
        full_env = {
            "PATH": f"{self.bin}:/usr/bin:/bin",
            "DAO_LIGHT_SLOT_DIR": str(self.slot_dir),
            "DAO_LIGHT_POLL_S": "0.05",
            **env,
        }
        return subprocess.run(
            [str(SCRIPT), *cmd],
            input=stdin_text,
            capture_output=True,
            text=True,
            env=full_env,
        )

    def test_without_the_tool_the_command_runs_directly(self):
        self.assertEqual(self.run_it("echo", "a b").stdout, "a b\n")
        self.assertFalse(self.slot_dir.exists())

    def test_with_the_tool_the_command_queues_and_keeps_its_exit_code(self):
        r = self.run_it("sh", "-c", "echo ran; exit 7", tool=True, DAO_SLOT_WAIT="5")
        self.assertEqual((r.stdout, r.returncode), ("slot:test-run --wait 5 --\nran\n", 7))

    def test_inside_the_slot_it_does_not_queue_again(self):
        r = self.run_it("echo", "nested", tool=True, BONFIRE_TEST_SLOT_TOKEN="t")
        self.assertEqual((r.stdout, r.stderr), ("nested\n", ""))

    def test_light_auto_classification_for_focused_leaf_dao_modules(self):
        self._install_lake()
        # 1..3 explicit non-barrel leaf modules -> light pool, LEAN_NUM_THREADS=1 auto-set, NOT heavy slot
        for args in (
            ["lake", "build", "Dao.Core.Kernel.Unfolding"],
            ["lake", "build", "Dao.Core.Meta", "Dao.Core.Kernel.Unfolding"],
            ["lake", "-v", "build", "--no-build", "Dao.Core.Kernel.Unfolding", "Dao.Core.Kernel.Observation", "Dao.Core.Kernel.Fixpoint"],
        ):
            r = self.run_it(*args, tool=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertNotIn("slot:test-run", r.stdout, f"should use light slot for {args}")
            self.assertIn("threads=1", r.stdout, f"should auto-set LEAN_NUM_THREADS=1 for {args}")

    def test_heavy_classification_blocks_barrels_wasm_multicore_and_cargo(self):
        self._install_lake()
        heavy_cases = [
            (["lake", "build"], {}),  # full default build
            (["lake", "test"], {}),
            (["lake", "build", "DaoCore"], {}),  # library target
            (["lake", "build", "Dao.Core"], {}),  # 2-segment rank barrel
            (["lake", "build", "Dao.Core.Kernel"], {}),  # folder barrel
            (["lake", "build", "Dao.Core.Spine"], {}),  # spine barrel
            (["lake", "build", "Dao.Alignment.Spine"], {}),  # alignment spine barrel
            (["lake", "build", "Dao.Test.Axioms"], {}),  # whole-tree axiom audit
            (["lake", "build", "Dao.Test.Audit"], {}),
            (["lake", "build", "Dao.Alignment.Runtime.GovExecWasmModule"], {}),  # heavy WASM
            (["lake", "build", "Dao.Alignment.Runtime.VerdictWasmCuts"], {}),  # heavy WASM
            (["lake", "build", "Dao.Core.Kernel.Unfolding", "Dao.Core.Kernel.Observation", "Dao.Core.Kernel.Fixpoint", "Dao.Core.Kernel.Link"], {}),  # > 3 targets
            (["lake", "build", "Dao.Core.Kernel.+"], {}),  # glob
            (["lake", "build", "Dao.Core.Kernel.Unfolding:olean"], {}),  # facet syntax
            (["lake", "build", "Dao.Core.Kernel.Unfolding"], {"LEAN_NUM_THREADS": "4"}),  # explicit multi-core
            (["lake", "build", "Dao.Core.Kernel.Unfolding"], {"DAO_SLOT_MODE": "heavy"}),  # explicit heavy override
            (["lake", "env", "lean", "F.lean"], {}),
            (["echo", "cargo-placeholder"], {}),  # non-lake default is heavy
        ]
        for args, extra_env in heavy_cases:
            r = self.run_it(*args, tool=True, **extra_env)
            self.assertEqual(r.returncode, 0, f"{args} {extra_env}: {r.stderr}")
            self.assertIn("slot:test-run", r.stdout, f"MUST use heavy slot for {args} {extra_env}")

    def test_high_load_falls_back_to_heavy_slot(self):
        self._install_lake()
        self._install_sysctl("20.01")
        r = self.run_it("lake", "build", "Dao.Core.Kernel.Unfolding", tool=True, DAO_LIGHT_LOAD_MAX="20")
        self.assertEqual(r.returncode, 0)
        self.assertIn("slot:test-run", r.stdout)
        self.assertIn("falling back to shared heavy slot", r.stderr)

    def test_load_at_exact_threshold_stays_light(self):
        self._install_lake()
        self._install_sysctl("20.00")
        r = self.run_it("lake", "build", "Dao.Core.Kernel.Unfolding", tool=True, DAO_LIGHT_LOAD_MAX="20")
        self.assertEqual(r.returncode, 0)
        self.assertNotIn("slot:test-run", r.stdout)

    def test_light_mode_preserves_stdin_and_exit_code_and_cleans_up_lockdir(self):
        r = self.run_it(
            "sh", "-c", "cat; exit 9",
            tool=True,
            stdin_text="hello-stdin\n",
            DAO_SLOT_MODE="light",
        )
        self.assertEqual(r.stdout, "hello-stdin\n")
        self.assertEqual(r.returncode, 9)
        remaining = [p.name for p in self.slot_dir.iterdir()] if self.slot_dir.exists() else []
        self.assertEqual(remaining, [], f"lockdir leaked: {remaining}")

    def test_light_pool_concurrency_limit_and_queueing(self):
        self._install_bonfire()
        env = {
            "PATH": f"{self.bin}:/usr/bin:/bin",
            "DAO_LIGHT_SLOT_DIR": str(self.slot_dir),
            "DAO_LIGHT_SLOTS": "2",
            "DAO_LIGHT_POLL_S": "0.05",
            "DAO_SLOT_MODE": "light",
            "DAO_SLOT_WAIT": "5",
        }
        active_file = self.tmp / "active.log"
        cmd = [
            str(SCRIPT), "sh", "-c",
            f'echo "+$$" >> "{active_file}"; sleep 0.25; echo "-$$" >> "{active_file}"',
        ]
        procs = [subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) for _ in range(3)]
        for p in procs:
            out, err = p.communicate(timeout=10)
            self.assertEqual(p.returncode, 0, err)
        # Verify at no point were > 2 commands active simultaneously
        events = active_file.read_text().splitlines()
        self.assertEqual(len(events), 6)
        cur = 0
        peak = 0
        for ev in events:
            cur += 1 if ev.startswith("+") else -1
            peak = max(peak, cur)
        self.assertLessEqual(peak, 2, f"exceeded DAO_LIGHT_SLOTS=2: events={events}")
        self.assertEqual(cur, 0)
        self.assertEqual(list(self.slot_dir.iterdir()), [])

    def test_light_pool_timeout_exits_2_without_running_command(self):
        self._install_bonfire()
        # Hold the single light slot with our own live PID
        self.slot_dir.mkdir(parents=True)
        lock = self.slot_dir / "slot-1.lock"
        lock.mkdir()
        (lock / "pid").write_text(f"{os.getpid()}\n")
        marker = self.tmp / "should_not_run"
        r = self.run_it(
            "sh", "-c", f'touch "{marker}"',
            tool=True,
            DAO_SLOT_MODE="light",
            DAO_LIGHT_SLOTS="1",
            DAO_SLOT_WAIT="0",
        )
        self.assertEqual(r.returncode, 2)
        self.assertIn("timed out waiting", r.stderr)
        self.assertFalse(marker.exists())
        # Live lock must NOT have been deleted by the waiter
        self.assertTrue(lock.is_dir())

    def test_stale_pid_lockdir_is_reaped_immediately(self):
        self._install_bonfire()
        # Create a definitely-dead PID by spawning and reaping a short child process
        dead = subprocess.Popen(["/bin/sh", "-c", "exit 0"])
        dead.wait()
        self.slot_dir.mkdir(parents=True)
        lock = self.slot_dir / "slot-1.lock"
        lock.mkdir()
        (lock / "pid").write_text(f"{dead.pid}\n")
        r = self.run_it(
            "echo", "recovered",
            tool=True,
            DAO_SLOT_MODE="light",
            DAO_LIGHT_SLOTS="1",
            DAO_SLOT_WAIT="2",
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout, "recovered\n")
        self.assertEqual(list(self.slot_dir.iterdir()), [])

    def test_brand_new_lockdir_without_pid_is_protected_by_grace_period(self):
        self._install_bonfire()
        # Planted race: slot-1.lock exists with NO pid file yet (freshly created < grace_s ago)
        self.slot_dir.mkdir(parents=True)
        lock = self.slot_dir / "slot-1.lock"
        lock.mkdir()
        r = self.run_it(
            "echo", "should-timeout",
            tool=True,
            DAO_SLOT_MODE="light",
            DAO_LIGHT_SLOTS="1",
            DAO_LIGHT_PID_GRACE_S="60",
            DAO_SLOT_WAIT="0",
        )
        self.assertEqual(r.returncode, 2)
        self.assertTrue(lock.is_dir(), "must NOT reap fresh lockdir before grace period expires")

        # Now age the lockdir past grace_s -> must be reaped cleanly
        old = time.time() - 120
        os.utime(lock, (old, old))
        r2 = self.run_it(
            "echo", "reaped-old",
            tool=True,
            DAO_SLOT_MODE="light",
            DAO_LIGHT_SLOTS="1",
            DAO_LIGHT_PID_GRACE_S="5",
            DAO_SLOT_WAIT="2",
        )
        self.assertEqual(r2.returncode, 0, r2.stderr)
        self.assertEqual(r2.stdout, "reaped-old\n")

    def test_aged_lockdir_reaped_with_gnu_stat_behavior(self):
        self._install_bonfire()
        # Simulate GNU coreutils `stat` on Linux where `-f %m <path>` treats `-f` as
        # `--file-system`, printing multi-line output for `<path>` and exiting 1, while
        # `-c %Y <path>` prints the epoch mtime and exits 0.
        old = int(time.time()) - 120
        gnu_stat = self.bin / "stat"
        gnu_stat.write_text(
            "#!/bin/sh\n"
            'if [ "$1" = "-c" ] && [ "$2" = "%Y" ]; then\n'
            f'  echo "{old}"\n'
            "  exit 0\n"
            "fi\n"
            'if [ "$1" = "-f" ]; then\n'
            '  echo "  File: $3"\n'
            '  echo "    ID: 0 Namelen: 255 Type: tmpfs"\n'
            "  exit 1\n"
            "fi\n"
            "exit 1\n"
        )
        gnu_stat.chmod(0o755)
        self.slot_dir.mkdir(parents=True)
        lock = self.slot_dir / "slot-1.lock"
        lock.mkdir()
        r = self.run_it(
            "echo", "reaped-linux",
            tool=True,
            DAO_SLOT_MODE="light",
            DAO_LIGHT_SLOTS="1",
            DAO_LIGHT_PID_GRACE_S="5",
            DAO_SLOT_WAIT="2",
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout, "reaped-linux\n")

    def test_sigterm_releases_light_slot_cleanly(self):
        self._install_bonfire()
        env = {
            "PATH": f"{self.bin}:/usr/bin:/bin",
            "DAO_LIGHT_SLOT_DIR": str(self.slot_dir),
            "DAO_LIGHT_SLOTS": "1",
            "DAO_SLOT_MODE": "light",
        }
        proc = subprocess.Popen(
            [str(SCRIPT), "sleep", "30"],
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        lock = self.slot_dir / "slot-1.lock"
        try:
            deadline = time.time() + 5.0
            while not (lock / "pid").is_file() and time.time() < deadline:
                time.sleep(0.02)
            self.assertTrue((lock / "pid").is_file(), "child never acquired light slot")
            proc.send_signal(signal.SIGTERM)
            proc.communicate(timeout=5)
        finally:
            if proc.stdout is not None:
                proc.stdout.close()
            if proc.stderr is not None:
                proc.stderr.close()
        self.assertFalse(lock.exists(), "SIGTERM leaked light slot lockdir")

    def test_nested_light_slot_does_not_deadlock(self):
        r = self.run_it(
            "echo", "nested-light",
            tool=True,
            DAO_SLOT_MODE="light",
            DAO_LIGHT_SLOTS="1",
            DAO_LIGHT_SLOT_TOKEN=str(self.slot_dir / "slot-1.lock"),
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout, "nested-light\n")

    def test_symlinked_light_slot_dir_falls_back_to_heavy(self):
        self._install_lake()
        real_dir = self.tmp / "real"
        real_dir.mkdir()
        link = self.tmp / "symlink-slot"
        link.symlink_to(real_dir)
        r = self.run_it(
            "lake", "build", "Dao.Core.Kernel.Unfolding",
            tool=True,
            DAO_LIGHT_SLOT_DIR=str(link),
        )
        self.assertEqual(r.returncode, 0)
        self.assertIn("slot:test-run", r.stdout)

    def test_lakew_routes_light_heavy_and_unqueued_commands(self):
        formal = self.tmp / "formal"
        (formal / "scripts").mkdir(parents=True)
        (formal / ".lake/packages").mkdir(parents=True)
        for name in ("lakew", "scripts/in_slot.sh"):
            shutil.copy(SCRIPT.parents[1] / name, formal / name)
        self._install_lake('echo "lake threads=${LEAN_NUM_THREADS:-unset} $*"')
        self._install_bonfire('shift 4\necho heavy\nexec "$@"')
        env = {
            "PATH": f"{self.bin}:/usr/bin:/bin",
            "DAO_LIGHT_SLOT_DIR": str(self.slot_dir),
            "DAO_LIGHT_POLL_S": "0.05",
        }
        cases = [
            ("build Dao.Core.Kernel.Unfolding", False, "1"),  # light pool + LEAN_NUM_THREADS=1
            ("-v build Dao.Core.Kernel.Unfolding", False, "1"),  # leading flag still routes light
            ("build", True, "unset"),  # full build -> heavy
            ("build Dao.X", True, "unset"),  # 2-segment barrel -> heavy
            ("build Dao.Test.Axioms", True, "unset"),  # audit -> heavy
            ("env lean F.lean", True, "unset"),  # heavy
            ("test", True, "unset"),  # heavy
            ("env lean --run T.lean", False, "unset"),  # unqueued
            ("serve", False, "unset"),  # unqueued
        ]
        for args, expect_heavy, expect_threads in cases:
            r = subprocess.run(
                [str(formal / "lakew"), *args.split()],
                capture_output=True,
                text=True,
                env=env,
            )
            self.assertEqual(r.returncode, 0, f"{args}: {r.stderr}")
            expected = ("heavy\n" if expect_heavy else "") + f"lake threads={expect_threads} {args}\n"
            self.assertEqual(r.stdout, expected, f"mismatch for `{args}`")

    def test_lakew_publishes_to_artifact_cache_on_successful_build_only(self):
        formal = self.tmp / "formal_pub"
        (formal / "scripts").mkdir(parents=True)
        (formal / ".lake/packages").mkdir(parents=True)
        for name in ("lakew", "scripts/in_slot.sh"):
            shutil.copy(SCRIPT.parents[1] / name, formal / name)
        log = self.tmp / "lake_calls.log"
        self._install_lake(
            f'echo "cache=${{LAKE_ARTIFACT_CACHE:-unset}} args=$*" >> "{log}"\n'
            'if [ "${FAIL_LAKE:-0}" = "1" ]; then exit 3; fi'
        )
        self._install_bonfire('shift 4\nexec "$@"')
        base_env = {
            "PATH": f"{self.bin}:/usr/bin:/bin",
            "DAO_LIGHT_SLOT_DIR": str(self.slot_dir),
            "DAO_LIGHT_POLL_S": "0.05",
        }
        # Successful build runs main build (LAKE_ARTIFACT_CACHE unset) + offline --no-build publish
        r = subprocess.run(
            [str(formal / "lakew"), "build", "Dao.Core.Kernel.Unfolding"],
            capture_output=True, text=True, env=base_env,
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        lines = log.read_text().splitlines()
        self.assertEqual(
            lines,
            [
                "cache=unset args=build Dao.Core.Kernel.Unfolding",
                "cache=true args=--offline --no-build build Dao.Core.Kernel.Unfolding",
            ],
        )
        # Failing build must NOT publish and must preserve exit code 3
        log.unlink()
        r_fail = subprocess.run(
            [str(formal / "lakew"), "build", "Dao.Core.Kernel.Unfolding"],
            capture_output=True, text=True, env={**base_env, "FAIL_LAKE": "1"},
        )
        self.assertEqual(r_fail.returncode, 3)
        self.assertEqual(
            log.read_text().splitlines(),
            ["cache=unset args=build Dao.Core.Kernel.Unfolding"],
        )
        # --no-build or --no-cache or DAO_LAKE_CACHE_PUBLISH=0 skips publish
        for extra_args, extra_env in (
            (["--no-build", "build", "Dao.Core.Kernel.Unfolding"], {}),
            (["--no-cache", "build", "Dao.Core.Kernel.Unfolding"], {}),
            (["build", "Dao.Core.Kernel.Unfolding"], {"DAO_LAKE_CACHE_PUBLISH": "0"}),
        ):
            log.unlink()
            r_skip = subprocess.run(
                [str(formal / "lakew"), *extra_args],
                capture_output=True, text=True, env={**base_env, **extra_env},
            )
            self.assertEqual(r_skip.returncode, 0)
            self.assertEqual(len(log.read_text().splitlines()), 1)


if __name__ == "__main__":
    unittest.main()
