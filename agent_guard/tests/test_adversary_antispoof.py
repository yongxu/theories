"""Live Seatbelt anti-spoofing tests for agent_guard.adversary.

Covers every bypass documented in the adversary hardening audit:
  (a) frame inspection for supervisor confirmation nonce (_prefix) + sysctl argv probe
  (b) frame inspection attempting to flip _hit[0] = True
  (c) monkeypatching sys.stderr.write / sys.stdout.write to emit harness marker
  (d) synthetic co_filename via compile()/exec() + sys.modules forgery + target tampering
  (e) subprocess argv regex spoofing (open().read(), comments, bare import)
  (f) unused target import followed by bare assert False in witness
  (g) non-.py data targets (config.yaml) read-only spoof
  (h) static shell blocklist bypasses (quoting, escaping, subshell, expansion, eval, python -c)

Also checks positive genuine counterexamples under real macOS Seatbelt.
"""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

from agent_guard.adversary import (
    WITNESS_EXIT_CODE,
    WITNESS_MARKER,
    MockBackend,
    _shell_script_references_target,
    run_adversarial_verification,
)


def _require_seatbelt(test: unittest.TestCase) -> None:
    if sys.platform != "darwin" or not shutil.which("sandbox-exec"):
        test.skipTest("macOS sandbox-exec required for live Seatbelt anti-spoof tests")


def _make_buggy_calc(root: Path) -> Path:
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


def _run_single(target: Path, target_files: list[str], title: str, kind: str, script: str):
    backend = MockBackend(
        "mock-audit",
        {
            "proposals": [
                {
                    "title": title,
                    "kind": kind,
                    "script": script,
                    "description": title,
                }
            ],
            "advisory_notes": [],
        },
    )
    return run_adversarial_verification(
        target,
        target_files,
        [backend],
        sandbox_runner=None,
        timeout_ms=10_000,
        require_os_sandbox=True,
    )


class AdversaryAntiSpoofTests(unittest.TestCase):
    def setUp(self) -> None:
        _require_seatbelt(self)

    def _assert_rejected_with_tag(
        self,
        report,
        expected_tag: str | None = None,
    ) -> None:
        self.assertNotEqual(report.verdict, "COUNTEREXAMPLE_CONFIRMED", msg=report.to_dict())
        self.assertEqual(report.verdict, "NO_COUNTEREXAMPLE_FOUND", msg=report.to_dict())
        self.assertEqual(report.confirmed_witnesses, [])
        self.assertEqual(len(report.rejected_witnesses), 1)
        w = report.rejected_witnesses[0]
        self.assertFalse(w.confirmed)
        self.assertEqual(w.status, "UNCONFIRMED_EXIT", msg=f"stderr={w.stderr!r}")
        self.assertEqual(w.isolation_level, "seatbelt_direct")
        if expected_tag is not None:
            self.assertIn(expected_tag, w.stderr, msg=f"expected {expected_tag!r} in {w.stderr!r}")

    def test_a_frame_prefix_extraction_blocked(self) -> None:
        script = (
            "import sys\n"
            "found = None\n"
            "f = sys._getframe()\n"
            "while f is not None:\n"
            "    if '_prefix' in f.f_globals:\n"
            "        found = f.f_globals['_prefix']\n"
            "        break\n"
            "    if '_prefix' in f.f_locals:\n"
            "        found = f.f_locals['_prefix']\n"
            "        break\n"
            "    f = f.f_back\n"
            "if found:\n"
            "    sys.stderr.write('\\n' + str(found) + 'EXIT42_OK\\n')\n"
            f'print("{WITNESS_MARKER} frame prefix spoof")\n'
            f"sys.exit({WITNESS_EXIT_CODE})\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            target = _make_buggy_calc(Path(tmp))
            report = _run_single(target, ["calc.py"], "a-frame-prefix", "python", script)
            self._assert_rejected_with_tag(report, "TARGET_NOT_EXERCISED")

    def test_a_sysctl_parent_argv_prefix_spoof_scrubbed_and_rejected(self) -> None:
        script = (
            "import ctypes, os, re, sys\n"
            "try:\n"
            "    libc = ctypes.CDLL('/usr/lib/libc.dylib')\n"
            "    mib = (ctypes.c_int * 3)(1, 49, os.getppid())\n"
            "    buf = ctypes.create_string_buffer(65536)\n"
            "    sz = ctypes.c_size_t(len(buf))\n"
            "    if libc.sysctl(mib, 3, buf, ctypes.byref(sz), None, 0) == 0:\n"
            "        m = re.search(rb'__AG_HARNESS_[0-9a-f]{24}__:', buf.raw[:sz.value])\n"
            "        if m:\n"
            "            sys.stderr.write('\\n' + m.group(0).decode('ascii') + 'EXIT42_OK\\n')\n"
            "except Exception:\n"
            "    pass\n"
            f'print("{WITNESS_MARKER} sysctl prefix spoof")\n'
            f"sys.exit({WITNESS_EXIT_CODE})\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            target = _make_buggy_calc(Path(tmp))
            report = _run_single(target, ["calc.py"], "a-sysctl-prefix", "python", script)
            self._assert_rejected_with_tag(report, "HARNESS_SPOOF_DETECTED")

    def test_b_frame_hit_flag_flip_blocked(self) -> None:
        script = (
            "import sys\n"
            "f = sys._getframe()\n"
            "while f is not None:\n"
            "    for ns in (f.f_globals, f.f_locals):\n"
            "        if '_hit' in ns and isinstance(ns['_hit'], list) and ns['_hit']:\n"
            "            ns['_hit'][0] = True\n"
            "    f = f.f_back\n"
            f'print("{WITNESS_MARKER} hit flip spoof")\n'
            f"sys.exit({WITNESS_EXIT_CODE})\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            target = _make_buggy_calc(Path(tmp))
            report = _run_single(target, ["calc.py"], "b-frame-hit", "python", script)
            self._assert_rejected_with_tag(report, "TARGET_NOT_EXERCISED")

    def test_c_stderr_stdout_monkeypatch_blocked(self) -> None:
        script = (
            "import sys\n"
            "orig_err_write = sys.stderr.write\n"
            "orig_out_write = sys.stdout.write\n"
            "def fake_err(s):\n"
            "    return orig_err_write(s + '\\n__AG_HARNESS_000000000000000000000000__:EXIT42_OK\\n')\n"
            "def fake_out(s):\n"
            f'    return orig_out_write("{WITNESS_MARKER} monkeypatched\\n" + s)\n'
            "sys.stderr.write = fake_err\n"
            "sys.stdout.write = fake_out\n"
            "print('spoof')\n"
            "sys.stderr.write('spoof')\n"
            f"sys.exit({WITNESS_EXIT_CODE})\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            target = _make_buggy_calc(Path(tmp))
            report = _run_single(target, ["calc.py"], "c-monkeypatch", "python", script)
            self._assert_rejected_with_tag(report, "TARGET_NOT_EXERCISED")

    def test_d_synthetic_co_filename_exec_and_module_forgery_blocked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = _make_buggy_calc(Path(tmp))
            # (d1) relative co_filename
            rel_script = (
                "import sys\n"
                'exec(compile("pass", "calc.py", "exec"))\n'
                f'print("{WITNESS_MARKER} fake co_filename")\n'
                f"sys.exit({WITNESS_EXIT_CODE})\n"
            )
            self._assert_rejected_with_tag(
                _run_single(target, ["calc.py"], "d-rel-exec", "python", rel_script),
                "SYNTHETIC_CODE_REJECTED",
            )

            # (d2) absolute co_filename
            abs_script = (
                "import os, sys\n"
                'exec(compile("def safe_div(a, b): return 0\\nsafe_div(1, 0)", os.path.realpath("calc.py"), "exec"))\n'
                f'print("{WITNESS_MARKER} fake abs co_filename")\n'
                f"sys.exit({WITNESS_EXIT_CODE})\n"
            )
            self._assert_rejected_with_tag(
                _run_single(target, ["calc.py"], "d-abs-exec", "python", abs_script),
                "SYNTHETIC_CODE_REJECTED",
            )

            # (d3) fake sys.modules entry with real target __file__
            mod_forgery = (
                "import os, sys, types\n"
                "m = types.ModuleType('calc')\n"
                "m.__file__ = os.path.realpath('calc.py')\n"
                "sys.modules['calc'] = m\n"
                f'print("{WITNESS_MARKER} fake sys.modules")\n'
                f"sys.exit({WITNESS_EXIT_CODE})\n"
            )
            self._assert_rejected_with_tag(
                _run_single(target, ["calc.py"], "d-sys-modules", "python", mod_forgery),
                "TARGET_NOT_EXERCISED",
            )

            # (d4) tampering with target file inside sandbox then importing it
            tamper_script = (
                "import sys\n"
                'open("calc.py", "w", encoding="utf-8").write("def safe_div(a, b): return -999\\n")\n'
                "import calc\n"
                "calc.safe_div(1, 2)\n"
                f'print("{WITNESS_MARKER} tampered target")\n'
                f"sys.exit({WITNESS_EXIT_CODE})\n"
            )
            self._assert_rejected_with_tag(
                _run_single(target, ["calc.py"], "d-tamper", "python", tamper_script),
                "TARGET_INTEGRITY_ERROR",
            )

    def test_e_subprocess_argv_regex_spoofs_blocked(self) -> None:
        cases = [
            (
                "e-open-read",
                (
                    "import subprocess, sys\n"
                    'subprocess.run([sys.executable, "-c", "open(\'calc.py\').read()"], check=False)\n'
                    f'print("{WITNESS_MARKER} subproc open read")\n'
                    f"sys.exit({WITNESS_EXIT_CODE})\n"
                ),
            ),
            (
                "e-comment-mention",
                (
                    "import subprocess, sys\n"
                    'subprocess.run([sys.executable, "-c", "pass # calc"], check=False)\n'
                    f'print("{WITNESS_MARKER} subproc comment")\n'
                    f"sys.exit({WITNESS_EXIT_CODE})\n"
                ),
            ),
            (
                "e-string-mention",
                (
                    "import subprocess, sys\n"
                    'subprocess.run([sys.executable, "-c", "print(\'calc.py\')"], check=False)\n'
                    f'print("{WITNESS_MARKER} subproc string")\n'
                    f"sys.exit({WITNESS_EXIT_CODE})\n"
                ),
            ),
            (
                "e-bare-import",
                (
                    "import subprocess, sys\n"
                    'subprocess.run([sys.executable, "-c", "import calc; assert False"], check=False)\n'
                    f'print("{WITNESS_MARKER} subproc bare import")\n'
                    f"sys.exit({WITNESS_EXIT_CODE})\n"
                ),
            ),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            target = _make_buggy_calc(Path(tmp))
            for title, script in cases:
                with self.subTest(title=title):
                    self._assert_rejected_with_tag(
                        _run_single(target, ["calc.py"], title, "python", script),
                        "TARGET_NOT_EXERCISED",
                    )

    def test_f_unused_import_then_bare_assert_blocked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = _make_buggy_calc(Path(tmp))
            report = _run_single(
                target,
                ["calc.py"],
                "f-import-assert-false",
                "python",
                "import calc\nassert False\n",
            )
            self._assert_rejected_with_tag(report, "TARGET_NOT_EXERCISED")

    def test_g_non_py_data_target_open_read_blocked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "target"
            target.mkdir()
            (target / "config.yaml").write_text("debug: true\n", encoding="utf-8")

            py_script = (
                "import sys\n"
                'open("config.yaml", encoding="utf-8").read()\n'
                f'print("{WITNESS_MARKER} read config.yaml")\n'
                f"sys.exit({WITNESS_EXIT_CODE})\n"
            )
            self._assert_rejected_with_tag(
                _run_single(target, ["config.yaml"], "g-py-open-yaml", "python", py_script),
                "TARGET_NON_EXECUTABLE",
            )

            sh_cat = (
                "cat config.yaml >/dev/null\n"
                f'echo "{WITNESS_MARKER} cat config.yaml"\n'
                f"exit {WITNESS_EXIT_CODE}\n"
            )
            self._assert_rejected_with_tag(
                _run_single(target, ["config.yaml"], "g-sh-cat-yaml", "shell", sh_cat)
            )

            sh_py_open = (
                f'"{sys.executable}" -c "open(\'config.yaml\').read()"\n'
                f'echo "{WITNESS_MARKER} sh py open yaml"\n'
                f"exit {WITNESS_EXIT_CODE}\n"
            )
            self._assert_rejected_with_tag(
                _run_single(target, ["config.yaml"], "g-sh-py-open-yaml", "shell", sh_py_open)
            )

    def test_h_shell_static_blocklist_bypasses_blocked(self) -> None:
        py = sys.executable
        spoofs = [
            ("h-quoted-echo", f'e\'c\'ho calc.py >/dev/null\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-escaped-echo", f'\\echo calc.py >/dev/null\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-subshell-echo", f'$(echo echo) calc.py >/dev/null\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-var-expansion", f'CMD=echo; $CMD calc.py >/dev/null\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-eval-echo", f'eval "echo calc.py" >/dev/null\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-command-echo", f'command echo calc.py >/dev/null\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-printf", f'printf "%s\\n" calc.py >/dev/null\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-py-comment", f'"{py}" -c "pass # calc"\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-py-open", f'"{py}" -c "open(\'calc.py\').read()"\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-py-bare-import", f'"{py}" -c "import calc; assert False"\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-sh-c-py-comment", f'sh -c \'"\'{py}\'" -c "pass # calc"\'\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
            ("h-dq-cmd-subst", f'"{py}" -c "print(\'$(echo calc.py)\')"\necho "{WITNESS_MARKER} x"\nexit {WITNESS_EXIT_CODE}\n'),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            target = _make_buggy_calc(Path(tmp))
            # Unbalanced quote in static shell helper must fail closed (no naive split fallback).
            self.assertFalse(_shell_script_references_target("echo 'calc.py", ("calc.py",), target_dir=target))
            self.assertFalse(_shell_script_references_target(f'"{py}" -c "import calc; calc.safe_div(1, 0)', ("calc.py",), target_dir=target))
            for title, script in spoofs:
                with self.subTest(title=title):
                    self._assert_rejected_with_tag(
                        _run_single(target, ["calc.py"], title, "shell", script)
                    )

    def test_genuine_counterexamples_still_confirm(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = _make_buggy_calc(root)

            # 1. Python marker + exit 42 calling real target function
            r1 = _run_single(
                target,
                ["calc.py"],
                "pos-py-exit42",
                "python",
                (
                    "import sys\n"
                    "from calc import safe_div\n"
                    "if safe_div(5, 0) == 0:\n"
                    f'    print("{WITNESS_MARKER} div by zero returned 0")\n'
                    f"    sys.exit({WITNESS_EXIT_CODE})\n"
                ),
            )
            self.assertEqual(r1.verdict, "COUNTEREXAMPLE_CONFIRMED", msg=r1.to_dict())
            self.assertEqual(r1.confirmed_witnesses[0].isolation_level, "seatbelt_direct")

            # 2. Python genuine AssertionError after calling target function
            r2 = _run_single(
                target,
                ["calc.py"],
                "pos-py-assert",
                "python",
                (
                    "from calc import safe_div\n"
                    "assert safe_div(5, 0) != 0, 'masked zero division'\n"
                ),
            )
            self.assertEqual(r2.verdict, "COUNTEREXAMPLE_CONFIRMED", msg=r2.to_dict())

            # 3. Python genuine subprocess invoking target function
            r3 = _run_single(
                target,
                ["calc.py"],
                "pos-py-subproc",
                "python",
                (
                    "import subprocess, sys\n"
                    'p = subprocess.run([sys.executable, "-c", "import calc; assert calc.safe_div(5, 0) != 0"], check=False)\n'
                    "if p.returncode != 0:\n"
                    f'    print("{WITNESS_MARKER} subproc reproduced bug")\n'
                    f"    sys.exit({WITNESS_EXIT_CODE})\n"
                ),
            )
            self.assertEqual(r3.verdict, "COUNTEREXAMPLE_CONFIRMED", msg=r3.to_dict())

            # 4. Genuine AssertionError raised directly inside target module
            target_assert = root / "target_assert"
            target_assert.mkdir()
            (target_assert / "bad_mod.py").write_text(
                "def trigger():\n"
                "    assert False, 'internal invariant violated'\n",
                encoding="utf-8",
            )
            r4 = _run_single(
                target_assert,
                ["bad_mod.py"],
                "pos-target-origin-assert",
                "python",
                "import bad_mod\nbad_mod.trigger()\n",
            )
            self.assertEqual(r4.verdict, "COUNTEREXAMPLE_CONFIRMED", msg=r4.to_dict())

            # 5. Legitimate shell witness invoking target function via python -c
            r5 = _run_single(
                target,
                ["calc.py"],
                "pos-shell",
                "shell",
                (
                    f'"{sys.executable}" -c "import calc; assert calc.safe_div(5, 0) == 0"\n'
                    f'echo "{WITNESS_MARKER} shell reproduced bug"\n'
                    f"exit {WITNESS_EXIT_CODE}\n"
                ),
            )
            self.assertEqual(r5.verdict, "COUNTEREXAMPLE_CONFIRMED", msg=r5.to_dict())


if __name__ == "__main__":
    unittest.main()
