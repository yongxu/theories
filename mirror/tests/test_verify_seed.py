"""Unit & fast integration tests for mirror/verify_seed.py and `mirror verify-seed`."""

from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import second_checker, verify_seed  # noqa: E402


class VerifySeedTests(unittest.TestCase):
    def test_ast_zero_bare_asserts_and_zero_floats(self) -> None:
        targets = (
            REPO_ROOT / "mirror" / "verify_seed.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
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
            self.assertEqual(bare_asserts, [], str(path))
            self.assertEqual(float_consts, [], str(path))
            self.assertEqual(float_calls, [], str(path))

    def test_list_and_registry_completeness(self) -> None:
        names = [spec.name for spec in verify_seed.DEFAULT_CHECK_SPECS]
        self.assertEqual(
            names,
            [
                "core_isolated_zero_axiom",
                "formal_architecture",
                "wen_bridges_30",
                "wen_general_bridges",
                "governance_3way_parity",
                "verdict_kernel_parity",
                "verified_gov_exec_wasm",
                "q2_native_def_graph",
                "mirror_tests",
                "ex9_offline_replay",
                "static_repo_integrity",
                "nanoda_second_checker",
            ],
        )
        self.assertEqual(verify_seed.ALL_CHECK_SPECS, verify_seed.DEFAULT_CHECK_SPECS)
        default_sel = [s.name for s in verify_seed.select_checks(with_nanoda=False)]
        self.assertNotIn("nanoda_second_checker", default_sel)
        with_nanoda_sel = [s.name for s in verify_seed.select_checks(with_nanoda=True)]
        self.assertIn("nanoda_second_checker", with_nanoda_sel)
        with self.assertRaises(ValueError):
            verify_seed.select_checks(only=["nonexistent_check"])

    def test_profiles_selection_and_invalid_profile_fail_closed(self) -> None:
        fast = [s.name for s in verify_seed.select_checks(profile="fast")]
        self.assertEqual(
            fast,
            [
                "formal_architecture",
                "q2_native_def_graph",
                "ex9_offline_replay",
                "static_repo_integrity",
            ],
        )
        mirror = [s.name for s in verify_seed.select_checks(profile="mirror")]
        self.assertEqual(mirror, fast + ["mirror_tests"])
        full = [s.name for s in verify_seed.select_checks(profile="full")]
        self.assertEqual(
            full,
            [
                "core_isolated_zero_axiom",
                "formal_architecture",
                "wen_bridges_30",
                "wen_general_bridges",
                "governance_3way_parity",
                "verdict_kernel_parity",
                "verified_gov_exec_wasm",
                "q2_native_def_graph",
                "mirror_tests",
                "ex9_offline_replay",
                "static_repo_integrity",
            ],
        )
        full_nanoda = [
            s.name for s in verify_seed.select_checks(profile="full", with_nanoda=True)
        ]
        self.assertEqual(full_nanoda, full + ["nanoda_second_checker"])

        with self.assertRaises(ValueError):
            verify_seed.select_checks(profile="unknown_profile")
        with self.assertRaises(ValueError):
            verify_seed.run_seed_verification(repo_root=REPO_ROOT, profile="unknown_profile")
        with self.assertRaises(ValueError):
            verify_seed.select_checks(only=["formal_architecture"], profile="unknown_profile")

        def _stub_pass(name: str):
            def _run() -> dict[str, object]:
                return {
                    "name": name,
                    "status": "PASS",
                    "returncode": 0,
                    "duration_ms": 1,
                    "summary": "ok",
                }

            return _run

        overrides = {
            spec.name: _stub_pass(spec.name) for spec in verify_seed.DEFAULT_CHECK_SPECS
        }
        for prof_name, expected in (("fast", fast), ("mirror", mirror), ("full", full)):
            rcpt = verify_seed.run_seed_verification(
                repo_root=REPO_ROOT,
                profile=prof_name,
                runner_overrides=overrides,
            )
            self.assertEqual(rcpt["profile"], prof_name)
            self.assertEqual([c["name"] for c in rcpt["checks"]], expected)
            self.assertTrue(rcpt["all_passed"])
            self.assertTrue(verify_seed.verify_seed_receipt(rcpt))

        rcpt_only = verify_seed.run_seed_verification(
            repo_root=REPO_ROOT,
            only=["formal_architecture"],
            runner_overrides=overrides,
        )
        self.assertEqual(rcpt_only["profile"], "custom")
        self.assertTrue(verify_seed.verify_seed_receipt(rcpt_only))

        with self.assertRaises(SystemExit) as ctx:
            verify_seed.main(["--profile", "nonexistent_profile"])
        self.assertNotEqual(ctx.exception.code, 0)

    def test_cli_list_json(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "mirror", "verify-seed", "--list", "--json"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        items = json.loads(proc.stdout)
        self.assertEqual(len(items), 12)
        names = [item["name"] for item in items]
        self.assertIn("wen_general_bridges", names)
        self.assertIn("verified_gov_exec_wasm", names)
        self.assertEqual(items[-1]["name"], "nanoda_second_checker")
        self.assertTrue(items[-1]["optional"])

    def test_receipt_digest_tamper_rejection_and_host_path_redaction(self) -> None:
        def _ok_with_host_path() -> dict[str, object]:
            return {
                "name": "formal_architecture",
                "status": "PASS",
                "returncode": 0,
                "duration_ms": 12,
                "summary": f"verified inside {REPO_ROOT}/formal and /Users/example/secret/bin",
            }

        receipt = verify_seed.run_seed_verification(
            repo_root=REPO_ROOT,
            only=["formal_architecture"],
            runner_overrides={"formal_architecture": _ok_with_host_path},
        )
        self.assertTrue(receipt["all_passed"])
        self.assertTrue(verify_seed.verify_seed_receipt(receipt))
        rendered = json.dumps(receipt, ensure_ascii=False)
        self.assertNotIn("/Users/", rendered)
        self.assertNotIn("/home/", rendered)

        tampered = copy.deepcopy(receipt)
        tampered["checks"][0]["summary"] = "tampered"
        self.assertFalse(verify_seed.verify_seed_receipt(tampered))

        tampered_status = copy.deepcopy(receipt)
        tampered_status["all_passed"] = False
        self.assertFalse(verify_seed.verify_seed_receipt(tampered_status))

    def test_fail_closed_on_check_failure_and_missing_nanoda(self) -> None:
        def _failing_runner() -> dict[str, object]:
            return {
                "name": "formal_architecture",
                "status": "FAIL",
                "returncode": 1,
                "duration_ms": 5,
                "summary": "simulated failure",
            }

        rcpt_fail = verify_seed.run_seed_verification(
            repo_root=REPO_ROOT,
            only=["formal_architecture"],
            runner_overrides={"formal_architecture": _failing_runner},
        )
        self.assertFalse(rcpt_fail["all_passed"])
        self.assertTrue(verify_seed.verify_seed_receipt(rcpt_fail))

        unavailable = second_checker.SecondCheckerTools(
            nanoda_bin=None,
            lean4export_bin=None,
            lake_bin=None,
            formal_dir=None,
            available=False,
            reason="missing: nanoda_bin, lean4export",
        )
        with mock.patch.object(
            verify_seed.second_checker,
            "find_second_checker_tools",
            return_value=unavailable,
        ):
            rcpt_nanoda = verify_seed.run_seed_verification(
                repo_root=REPO_ROOT,
                only=["nanoda_second_checker"],
            )
        self.assertFalse(rcpt_nanoda["nanoda_tools_detected"])
        self.assertFalse(rcpt_nanoda["all_passed"])
        self.assertEqual(rcpt_nanoda["checks"][0]["status"], "FAIL")
        self.assertIn("unavailable", rcpt_nanoda["checks"][0]["summary"])
        self.assertTrue(verify_seed.verify_seed_receipt(rcpt_nanoda))

    def test_live_fast_subset_and_out_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            out_path = Path(tmpdir) / "seed_receipt.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    "-m",
                    "mirror",
                    "verify-seed",
                    "--only",
                    "formal_architecture,q2_native_def_graph,ex9_offline_replay",
                    "--json",
                    "--out",
                    str(out_path),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + "\n" + proc.stderr)
            receipt = json.loads(proc.stdout)
            self.assertTrue(receipt["all_passed"])
            self.assertEqual(len(receipt["checks"]), 3)
            self.assertTrue(verify_seed.verify_seed_receipt(receipt))
            self.assertNotIn("/Users/", proc.stdout)
            self.assertNotIn("/home/", proc.stdout)
            self.assertEqual(
                json.loads(out_path.read_text(encoding="utf-8")),
                receipt,
            )

    def test_unkeyed_receipt_doc_and_verdict_wasm_skip_surfaced(self) -> None:
        doc = verify_seed.run_seed_verification.__doc__ or ""
        self.assertIn("unkeyed SHA-256 JSON receipt", doc)
        self.assertNotIn("signed JSON receipt", doc)

        with tempfile.TemporaryDirectory() as tmpdir:
            fake_root = Path(tmpdir)
            stub_base = {
                "name": "verdict_kernel_parity",
                "status": "PASS",
                "returncode": 0,
                "duration_ms": 7,
                "summary": "rust-lean parity ok",
            }
            with mock.patch.object(
                verify_seed,
                "_run_subprocess_check",
                return_value=stub_base,
            ):
                res = verify_seed._run_verdict_kernel_parity_check(fake_root)
            self.assertEqual(res["status"], "PASS")
            self.assertIs(res["verified_verdict_wasm_skipped"], True)
            self.assertIn(" | verified_verdict_wasm skipped (artifact absent)", res["summary"])

            rcpt = verify_seed.run_seed_verification(
                repo_root=REPO_ROOT,
                only=["verdict_kernel_parity"],
                runner_overrides={"verdict_kernel_parity": lambda: res},
            )
            self.assertTrue(rcpt["all_passed"])
            self.assertIs(rcpt["checks"][0]["verified_verdict_wasm_skipped"], True)
            self.assertIn(
                " | verified_verdict_wasm skipped (artifact absent)",
                rcpt["checks"][0]["summary"],
            )
            self.assertTrue(verify_seed.verify_seed_receipt(rcpt))


if __name__ == "__main__":
    unittest.main()
