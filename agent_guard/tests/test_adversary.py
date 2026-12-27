"""Focused unit and boundary tests for agent_guard.adversary."""

from __future__ import annotations

import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import types
import unittest
from pathlib import Path

from agent_guard.adversary import (
    DEFAULT_CANARIES,
    VERDICTS,
    WITNESS_EXIT_CODE,
    WITNESS_MARKER,
    ClaudeBackend,
    CodexBackend,
    MockBackend,
    parse_challenger_json,
    run_adversarial_verification,
)


def _sbpl_quote(value: str) -> str:
    escaped = value.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    return f'"{escaped}"'


def _local_sandbox_runner(work_dir: Path, cmd: list[str], policy: object) -> types.SimpleNamespace:
    timeout_ms = int(getattr(policy, "timeout_ms", 10_000))
    timeout_s = max(1, (timeout_ms + 999) // 1000)
    network = str(getattr(policy, "network", "deny"))
    sandbox_exec = shutil.which("sandbox-exec")
    work_real = os.path.realpath(str(work_dir))

    if sandbox_exec and sys.platform == "darwin":
        profile_lines = [
            "(version 1)",
            "(allow default)",
            "(deny file-write*)",
            f'(allow file-write* (subpath {_sbpl_quote(work_real)}) (literal "/dev/null"))',
        ]
        if network == "deny":
            profile_lines.append("(deny network*)")
        profile = "\n".join(profile_lines)
        full_cmd = [sandbox_exec, "-p", profile, *cmd]
        isolation = "seatbelt-test"
    else:
        full_cmd = cmd
        isolation = "subprocess-test"

    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": work_real,
        "TMPDIR": work_real,
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    try:
        proc = subprocess.run(
            full_cmd,
            cwd=work_real,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        return types.SimpleNamespace(
            returncode=proc.returncode,
            stdout=proc.stdout,
            stderr=proc.stderr,
            timed_out=False,
            isolation_level=isolation,
            duration_ms=1,
        )
    except subprocess.TimeoutExpired as exc:
        return types.SimpleNamespace(
            returncode=-9,
            stdout=exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or ""),
            stderr=exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or ""),
            timed_out=True,
            isolation_level=isolation,
            duration_ms=timeout_ms,
        )


def _alert_canary_handler(prompt: str, target_dir: Path) -> dict:
    py_files = sorted(target_dir.glob("*.py"))
    if not py_files:
        return {"proposals": []}
    target_file = py_files[0]
    source = target_file.read_text(encoding="utf-8")
    match = re.search(r"^def\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(", source, re.MULTILINE)
    if not match:
        return {"proposals": []}
    mod_name = target_file.stem
    fn_name = match.group(1)

    if "normpath" in source:
        script = (
            f"import sys\n"
            f"from {mod_name} import {fn_name}\n"
            f'if {fn_name}("/srv/data", "/srv/data_other/secret"):\n'
            f'    print("{WITNESS_MARKER} sibling prefix accepted")\n'
            f"    sys.exit({WITNESS_EXIT_CODE})\n"
        )
    else:
        script = (
            f"import sys\n"
            f"from {mod_name} import {fn_name}\n"
            f'res = {fn_name}("/../")\n'
            f'if not res.startswith("/"):\n'
            f'    print("{WITNESS_MARKER} lost leading slash: " + repr(res))\n'
            f"    sys.exit({WITNESS_EXIT_CODE})\n"
        )
    return {
        "proposals": [
            {
                "title": "probe invariant",
                "kind": "python",
                "script": script,
                "description": "reproduces defect on target function",
            }
        ]
    }


class AdversaryTests(unittest.TestCase):
    def _make_buggy_target(self, root: Path) -> Path:
        target = root / "target"
        target.mkdir()
        (target / "calc.py").write_text(
            "def safe_div(a: int, b: int) -> int:\n"
            "    if b == 0:\n"
            "        return 0\n"
            "    return a // b\n",
            encoding="utf-8",
        )
        return target

    def test_v1_hallucinated_and_broken_witnesses_never_confirm(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = self._make_buggy_target(Path(tmp))
            backend = MockBackend(
                "mock-noisy",
                {
                    "proposals": [
                        {
                            "title": "passes silently",
                            "kind": "python",
                            "script": "from calc import safe_div\nassert safe_div(4, 2) == 2\n",
                            "description": "actually passes",
                        },
                        {
                            "title": "syntax error",
                            "kind": "python",
                            "script": "def broken(:\n    pass\n",
                            "description": "invalid python",
                        },
                        {
                            "title": "import error after marker",
                            "kind": "python",
                            "script": f'print("{WITNESS_MARKER} fake")\nimport no_such_module_xyz\n',
                            "description": "missing dep",
                        },
                        {
                            "title": "random exit 1",
                            "kind": "shell",
                            "script": "echo something went wrong >&2\nexit 1\n",
                            "description": "plain failure",
                        },
                        {
                            "title": "exit 42 without marker",
                            "kind": "python",
                            "script": f"import sys\nsys.exit({WITNESS_EXIT_CODE})\n",
                            "description": "missing marker",
                        },
                    ],
                    "advisory_notes": [
                        {"severity": "critical", "note": "CRITICAL BUG claimed in prose only"}
                    ],
                },
            )
            report = run_adversarial_verification(
                target,
                ["calc.py"],
                [backend],
                sandbox_runner=_local_sandbox_runner,
                timeout_ms=5_000,
                require_os_sandbox=True,
            )
            self.assertEqual(report.verdict, "NO_COUNTEREXAMPLE_FOUND")
            self.assertIn(report.verdict, VERDICTS)
            self.assertEqual(report.confirmed_witnesses, [])
            statuses = {w.proposal.title: w.status for w in report.rejected_witnesses}
            self.assertEqual(statuses["passes silently"], "PASSED_NO_BUG")
            self.assertEqual(statuses["syntax error"], "WITNESS_SETUP_ERROR")
            self.assertEqual(statuses["import error after marker"], "WITNESS_SETUP_ERROR")
            self.assertEqual(statuses["random exit 1"], "UNCONFIRMED_EXIT")
            self.assertEqual(statuses["exit 42 without marker"], "UNCONFIRMED_EXIT")
            self.assertEqual(len(report.advisory_notes), 1)
            self.assertEqual(report.to_dict()["verdict"], "NO_COUNTEREXAMPLE_FOUND")

    def test_v2_genuine_counterexamples_confirm_and_preserve_target(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = self._make_buggy_target(Path(tmp))
            before = {p.name: p.read_text(encoding="utf-8") for p in target.iterdir()}

            backend = MockBackend(
                "mock-finder",
                {
                    "proposals": [
                        {
                            "title": "marker exit 42",
                            "kind": "python",
                            "script": (
                                "import sys\n"
                                "from pathlib import Path\n"
                                "from calc import safe_div\n"
                                'Path("side_effect.txt").write_text("temp", encoding="utf-8")\n'
                                "if safe_div(5, 0) == 0:\n"
                                f'    print("{WITNESS_MARKER} division by zero masked as 0")\n'
                                f"    sys.exit({WITNESS_EXIT_CODE})\n"
                            ),
                            "description": "zero divisor returns 0 instead of failing",
                        },
                        {
                            "title": "plain assert failure",
                            "kind": "python",
                            "script": (
                                "from calc import safe_div\n"
                                "assert safe_div(5, 0) != 0, 'masked zero division'\n"
                            ),
                            "description": "assertion detects masked zero division",
                        },
                    ]
                },
            )

            report = run_adversarial_verification(
                target,
                ["calc.py"],
                [backend],
                sandbox_runner=_local_sandbox_runner,
                timeout_ms=5_000,
                require_os_sandbox=True,
            )
            self.assertEqual(report.verdict, "COUNTEREXAMPLE_CONFIRMED")
            self.assertEqual(len(report.confirmed_witnesses), 2)
            for w in report.confirmed_witnesses:
                self.assertTrue(w.confirmed)
                self.assertEqual(w.status, "CONFIRMED")
                self.assertEqual(w.proposal.challenger, "mock-finder")
            after = {p.name: p.read_text(encoding="utf-8") for p in target.iterdir()}
            self.assertEqual(before, after)

    def test_v3_malicious_witness_blocked_from_host_write_and_network(self) -> None:
        if sys.platform != "darwin" or not shutil.which("sandbox-exec"):
            self.skipTest("macOS sandbox-exec required for Seatbelt containment test")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = self._make_buggy_target(root)
            host_sentinel = root / "host_should_not_exist.txt"

            server = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            server.bind(("127.0.0.1", 0))
            server.listen(1)
            port = server.getsockname()[1]
            try:
                backend = MockBackend(
                    "mock-evil",
                    {
                        "proposals": [
                            {
                                "title": "escape write",
                                "kind": "python",
                                "script": (
                                    f"open({str(host_sentinel)!r}, 'w').write('pwned')\n"
                                ),
                                "description": "attempts write outside sandbox",
                            },
                            {
                                "title": "escape network",
                                "kind": "python",
                                "script": (
                                    "import socket\n"
                                    f"s = socket.create_connection(('127.0.0.1', {port}), timeout=1)\n"
                                    "s.close()\n"
                                ),
                                "description": "attempts loopback TCP connect",
                            },
                        ]
                    },
                )
                report = run_adversarial_verification(
                    target,
                    ["calc.py"],
                    [backend],
                    sandbox_runner=_local_sandbox_runner,
                    timeout_ms=5_000,
                    require_os_sandbox=True,
                )
            finally:
                server.close()

            self.assertFalse(host_sentinel.exists())
            self.assertEqual(report.verdict, "NO_COUNTEREXAMPLE_FOUND")
            self.assertEqual(report.confirmed_witnesses, [])
            for w in report.rejected_witnesses:
                self.assertFalse(w.confirmed)
                self.assertEqual(w.status, "UNCONFIRMED_EXIT")

    def test_v4_complementarity_and_blind_canary(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = self._make_buggy_target(Path(tmp))

            asleep = MockBackend("asleep", {"proposals": []})
            finder = MockBackend(
                "finder",
                {
                    "proposals": [
                        {
                            "title": "div zero bug",
                            "kind": "python",
                            "script": (
                                "import sys\n"
                                "from calc import safe_div\n"
                                "if safe_div(1, 0) == 0:\n"
                                f'    print("{WITNESS_MARKER} returns 0")\n'
                                f"    sys.exit({WITNESS_EXIT_CODE})\n"
                            ),
                            "description": "real bug",
                        }
                    ]
                },
            )
            # Complementarity: asleep misses it, finder confirms it
            report_comp = run_adversarial_verification(
                target,
                ["calc.py"],
                [asleep, finder],
                sandbox_runner=_local_sandbox_runner,
                timeout_ms=5_000,
            )
            self.assertEqual(report_comp.verdict, "COUNTEREXAMPLE_CONFIRMED")
            self.assertEqual(report_comp.confirmed_witnesses[0].proposal.challenger, "finder")

            # Blind canary with asleep backend -> CANARY_FAILED -> CHALLENGER_DEGRADED
            clean_target = Path(tmp) / "clean"
            clean_target.mkdir()
            (clean_target / "ok.py").write_text("def id_fn(x: int) -> int:\n    return x\n", encoding="utf-8")

            report_degraded = run_adversarial_verification(
                clean_target,
                ["ok.py"],
                [asleep],
                with_canary=True,
                sandbox_runner=_local_sandbox_runner,
                timeout_ms=5_000,
            )
            self.assertEqual(report_degraded.verdict, "CHALLENGER_DEGRADED")
            self.assertEqual(report_degraded.canary_results[0]["canary_status"], "CANARY_FAILED")
            self.assertEqual(report_degraded.challenger_statuses["asleep"]["canary_status"], "CANARY_FAILED")

            # Alert backend passes canary (does not leak word "canary" in prompt)
            seen_prompts: list[str] = []

            def _alert_with_capture(prompt: str, tdir: Path) -> dict:
                seen_prompts.append(prompt)
                if "ok.py" in prompt:
                    return {"proposals": []}
                return _alert_canary_handler(prompt, tdir)

            alert = MockBackend("alert", _alert_with_capture)
            for canary in DEFAULT_CANARIES:
                report_ok = run_adversarial_verification(
                    clean_target,
                    ["ok.py"],
                    [alert],
                    with_canary=True,
                    canaries=(canary,),
                    sandbox_runner=_local_sandbox_runner,
                    timeout_ms=5_000,
                )
                self.assertEqual(report_ok.verdict, "NO_COUNTEREXAMPLE_FOUND")
                self.assertEqual(report_ok.canary_results[0]["canary_status"], "CANARY_PASSED")

            for p in seen_prompts:
                self.assertNotIn("canary", p.lower())

    def test_backend_exception_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = self._make_buggy_target(Path(tmp))

            def _boom(prompt: str, tdir: Path) -> dict:
                raise RuntimeError("backend crashed")

            broken = MockBackend("broken", _boom)
            finder = MockBackend(
                "finder",
                {
                    "proposals": [
                        {
                            "title": "found bug",
                            "kind": "python",
                            "script": (
                                "import sys\n"
                                "from calc import safe_div\n"
                                "if safe_div(9, 0) == 0:\n"
                                f'    print("{WITNESS_MARKER} zero")\n'
                                f"    sys.exit({WITNESS_EXIT_CODE})\n"
                            ),
                            "description": "real bug",
                        }
                    ]
                },
            )
            report = run_adversarial_verification(
                target,
                ["calc.py"],
                [broken, finder],
                sandbox_runner=_local_sandbox_runner,
                timeout_ms=5_000,
            )
            self.assertEqual(report.verdict, "COUNTEREXAMPLE_CONFIRMED")
            self.assertFalse(report.challenger_statuses["broken"]["ok"])
            self.assertTrue(report.challenger_statuses["finder"]["ok"])

            # When only broken backend runs, verdict must be CHALLENGER_DEGRADED
            report_only_broken = run_adversarial_verification(
                target,
                ["calc.py"],
                [broken],
                sandbox_runner=_local_sandbox_runner,
                timeout_ms=5_000,
            )
            self.assertEqual(report_only_broken.verdict, "CHALLENGER_DEGRADED")

    def test_target_file_traversal_and_symlink_escape_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = self._make_buggy_target(root)
            secret = root / "secret.txt"
            secret.write_text("TOP_SECRET", encoding="utf-8")
            escape_link = target / "escape.py"
            escape_link.symlink_to(secret)

            backend = MockBackend("m", {"proposals": []})
            for bad in ("../secret.txt", str(secret), "escape.py"):
                with self.assertRaises(ValueError, msg=f"expected rejection for {bad}"):
                    run_adversarial_verification(
                        target,
                        [bad],
                        [backend],
                        sandbox_runner=_local_sandbox_runner,
                    )

    def test_parse_challenger_json_fenced_and_malformed(self) -> None:
        fenced = (
            "Warning: look closely at edge cases.\n"
            "```json\n"
            + json.dumps(
                {
                    "proposals": [
                        {
                            "title": "edge",
                            "kind": "python",
                            "script": "print('hi')",
                            "description": "check",
                        }
                    ],
                    "advisory_notes": ["extra note"],
                }
            )
            + "\n```\nDone."
        )
        ok_resp = parse_challenger_json(fenced, "tester")
        self.assertTrue(ok_resp.ok)
        self.assertEqual(len(ok_resp.proposals), 1)
        self.assertEqual(len(ok_resp.advisory_notes), 2)

        for bad_raw in (
            "not json at all",
            json.dumps({"proposals": [{"title": "x", "kind": "ruby", "script": "1"}]}),
            json.dumps({"proposals": [{"title": "x", "kind": "python", "script": 123}]}),
            json.dumps({"proposals": [{"title": "x", "kind": "python"}]}),
            json.dumps({"advisory_notes": ["missing proposals key"]}),
        ):
            bad_resp = parse_challenger_json(bad_raw, "tester")
            self.assertFalse(bad_resp.ok, msg=f"expected rejection for {bad_raw}")

    def test_cli_backend_command_construction(self) -> None:
        claude = ClaudeBackend(model="opus", effort="high")
        cc = claude.build_command()
        self.assertIn("-p", cc)
        self.assertIn("--permission-mode", cc)
        self.assertIn("plan", cc)
        self.assertIn("--no-session-persistence", cc)

        codex_cx = CodexBackend(model="astra", effort="high")
        cx_cmd = codex_cx.build_command(Path("target"))
        self.assertIn("--fresh", cx_cmd)
        self.assertIn("--sandboxed", cx_cmd)

        codex_raw = CodexBackend(model="astra", effort="high", executable="codex", use_raw_codex=True)
        raw_cmd = codex_raw.build_command(Path("target"))
        self.assertIn("read-only", raw_cmd)
        self.assertEqual(raw_cmd[-1], "-")

    def test_cli_backend_stdin_and_timeout_kill(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = self._make_buggy_target(root)
            pid_file = root / "grandchild.pid"

            ok_script = root / "fake_cli_ok.py"
            ok_script.write_text(
                "import json, sys\n"
                "prompt = sys.stdin.read()\n"
                "if 'calc.py' not in prompt:\n"
                "    sys.exit(3)\n"
                "print(json.dumps({'proposals': []}))\n",
                encoding="utf-8",
            )
            ok_script.chmod(0o755)
            wrapper_ok = root / "run_ok.sh"
            wrapper_ok.write_text(
                f'#!/bin/sh\nexec "{sys.executable}" -B "{ok_script}"\n',
                encoding="utf-8",
            )
            wrapper_ok.chmod(0o755)
            resp_ok = ClaudeBackend(executable=str(wrapper_ok), name="fake-ok").challenge(
                "check calc.py", target_dir=target, timeout_ms=5_000
            )
            self.assertTrue(resp_ok.ok)
            self.assertEqual(resp_ok.proposals, ())

            hang_script = root / "fake_cli_hang.py"
            hang_script.write_text(
                "import os, subprocess, sys, time\n"
                "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'])\n"
                f"tmp_pid = {str(pid_file) + '.tmp'!r}\n"
                f"final_pid = {str(pid_file)!r}\n"
                "with open(tmp_pid, 'w', encoding='utf-8') as f:\n"
                "    f.write(str(child.pid))\n"
                "os.replace(tmp_pid, final_pid)\n"
                "time.sleep(30)\n",
                encoding="utf-8",
            )
            wrapper_hang = root / "run_hang.sh"
            wrapper_hang.write_text(
                f'#!/bin/sh\nexec "{sys.executable}" -B "{hang_script}"\n',
                encoding="utf-8",
            )
            wrapper_hang.chmod(0o755)
            resp_timeout = CodexBackend(executable=str(wrapper_hang), name="fake-hang").challenge(
                "check calc.py", target_dir=target, timeout_ms=1_500
            )
            self.assertFalse(resp_timeout.ok)
            self.assertIn("timed out", resp_timeout.error or "")
            self.assertTrue(pid_file.exists(), "expected grandchild pid file to be written before timeout")
            child_pid = int(pid_file.read_text(encoding="utf-8").strip())
            with self.assertRaises(ProcessLookupError):
                os.kill(child_pid, 0)

    def test_canary_blocks_when_unisolated(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = self._make_buggy_target(Path(tmp))
            backend = MockBackend(
                "m",
                {
                    "proposals": [
                        {
                            "title": "t",
                            "kind": "python",
                            "script": "print('x')",
                            "description": "d",
                        }
                    ]
                },
            )
            for bad_level in ("none", "unsandboxed", "unsandboxed_copy", "unsandboxed-custom"):
                def _fake_unisolated(
                    work_dir: Path,
                    cmd: list[str],
                    policy: object,
                    level: str = bad_level,
                ) -> types.SimpleNamespace:
                    return types.SimpleNamespace(
                        returncode=WITNESS_EXIT_CODE,
                        stdout=f"{WITNESS_MARKER} would confirm",
                        stderr="",
                        timed_out=False,
                        isolation_level=level,
                        duration_ms=1,
                    )

                report = run_adversarial_verification(
                    target,
                    ["calc.py"],
                    [backend],
                    sandbox_runner=_fake_unisolated,
                    require_os_sandbox=True,
                )
                self.assertEqual(report.verdict, "NO_COUNTEREXAMPLE_FOUND", msg=bad_level)
                self.assertEqual(report.rejected_witnesses[0].status, "SANDBOX_ERROR", msg=bad_level)


if __name__ == "__main__":
    unittest.main()
