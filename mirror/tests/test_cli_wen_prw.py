"""CLI and MCP integration tests for `prw-phi` and `wen` UX in mirror.

Pure Python 3 standard library only (`PATH=""` safe).
ZERO bare `assert` statements, ZERO floating-point literals or conversions,
max line length <= 100 chars.
"""

from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

from mirror import cli
from mirror.mcp_server import handle_rpc_request
from mirror.prw_phi import (
    DEFAULT_PRW_PHI_LEDGER,
    PRW_PHI_ENTRY_SCHEMA,
    VERDICT_COLLECTING,
    PRWPhiEntry,
    append_prw_phi_entry,
)
from mirror.tests.test_prw_phi import _contains_float_obj, _sample_intake_spec

REPO_ROOT = Path(__file__).resolve().parents[2]
TEST_PATH = Path(__file__).resolve()
CLI_PATH = Path(REPO_ROOT, "mirror", "cli", "__init__.py")
MCP_PATH = Path(REPO_ROOT, "mirror", "mcp_server.py")
SAMPLE_SHA = "b" * 64


class CliWenPrwHygieneTests(unittest.TestCase):
    def test_ast_zero_asserts_and_new_test_hygiene(self) -> None:
        float_id = "fl" + "oat"
        for path in (CLI_PATH, MCP_PATH, TEST_PATH):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {path}")

        src_self = TEST_PATH.read_text(encoding="utf-8")
        for lineno, line in enumerate(src_self.splitlines(), start=1):
            self.assertLessEqual(
                len(line),
                100,
                f"Line {lineno} in {TEST_PATH} exceeds 100 chars",
            )
        tree_self = ast.parse(src_self, filename=str(TEST_PATH))
        float_lits = [
            n
            for n in ast.walk(tree_self)
            if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
        ]
        float_names = [
            n for n in ast.walk(tree_self) if isinstance(n, ast.Name) and n.id == float_id
        ]
        div_nodes = [
            n for n in ast.walk(tree_self) if isinstance(n, (ast.Div, ast.FloorDiv))
        ]
        self.assertEqual(float_lits, [])
        self.assertEqual(float_names, [])
        self.assertEqual(div_nodes, [])


class CliPrwPhiTests(unittest.TestCase):
    def test_cli_prw_phi_status_default_empty_ledger(self) -> None:
        env = dict(os.environ)
        env["PATH"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "mirror", "prw-phi", "status", "--json"],
            cwd=str(REPO_ROOT),
            text=True,
            capture_output=True,
            env=env,
            timeout=10,
            check=True,
        )
        self.assertEqual(proc.stderr, "")
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], VERDICT_COLLECTING)
        self.assertEqual(payload["n_scored"], 0)
        self.assertEqual(payload["pending_human_timing_count"], 0)
        self.assertFalse(_contains_float_obj(payload))

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(["prw-phi", "status"])
        self.assertEqual(rc, 0)
        self.assertIn("PRW-Φ", buf.getvalue())
        self.assertIn(VERDICT_COLLECTING, buf.getvalue())

    def test_cli_prw_phi_record_and_intake(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            ledger = Path(tmpdir, "prw.jsonl")
            entry_file = Path(tmpdir, "entry.json")
            entry = PRWPhiEntry(
                schema=PRW_PHI_ENTRY_SCHEMA,
                unit_id="cli-u1",
                task_category="domain_gate",
                intake_commit="2e7969616c",
                artifact_sha256=SAMPLE_SHA,
                verdict_anchor="mirror/cli.py:600",
                author_id="alice",
                reviewer_id="bob",
                t_setup_min=2,
                t_triage_base_min=10,
                t_triage_phi_min=8,
                real_catch_delta=1,
                benign_fp=False,
                is_benign_control=False,
                timing_verified_human=True,
            )
            entry_file.write_text(json.dumps(entry.to_dict()), encoding="utf-8")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main(
                    [
                        "prw-phi",
                        "record",
                        "--ledger",
                        str(ledger),
                        "--entry-json",
                        str(entry_file),
                        "--json",
                    ]
                )
            self.assertEqual(rc, 0)
            rec_out = json.loads(buf.getvalue())
            self.assertEqual(rec_out["recorded_entry"]["unit_id"], "cli-u1")
            self.assertEqual(rec_out["ledger_status"]["n_scored"], 1)

            # Duplicate unit_id fails closed with exit 2
            err_buf = io.StringIO()
            with redirect_stderr(err_buf):
                rc_dup = cli.main(
                    [
                        "prw-phi",
                        "record",
                        "--ledger",
                        str(ledger),
                        "--entry-json",
                        str(entry_file),
                    ]
                )
            self.assertEqual(rc_dup, 2)
            self.assertIn("Duplicate unit_id", err_buf.getvalue())

            # Intake subcommand
            spec_file = Path(tmpdir, "spec.json")
            spec_file.write_text(json.dumps(_sample_intake_spec(stock=2)), encoding="utf-8")
            in_buf = io.StringIO()
            with redirect_stdout(in_buf):
                rc_in = cli.main(
                    ["prw-phi", "intake", "--spec-json", str(spec_file), "--json"]
                )
            self.assertEqual(rc_in, 0)
            intake_out = json.loads(in_buf.getvalue())
            self.assertTrue(intake_out["evaluation"]["delta_phi_unique_block"])
            self.assertFalse(intake_out["intake_entry_skeleton"]["timing_verified_human"])
            self.assertEqual(intake_out["intake_entry_skeleton"]["t_setup_min"], 0)
            self.assertEqual(intake_out["intake_entry_skeleton"]["t_triage_base_min"], 0)
            self.assertEqual(intake_out["intake_entry_skeleton"]["t_triage_phi_min"], 0)
            self.assertFalse(_contains_float_obj(intake_out))


class CliWenTests(unittest.TestCase):
    def test_cli_wen_draft_text_file_and_strict(self) -> None:
        env = dict(os.environ)
        env["PATH"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"

        proc_inc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "mirror",
                "wen",
                "draft",
                "--text",
                "Bare prose token only.",
                "--strict",
                "--json",
            ],
            cwd=str(REPO_ROOT),
            text=True,
            capture_output=True,
            env=env,
            timeout=10,
            check=False,
        )
        self.assertEqual(proc_inc.returncode, 2)
        d_inc = json.loads(proc_inc.stdout)
        self.assertTrue(d_inc["untrusted_source"])
        self.assertFalse(d_inc["ready_for_s1"])
        self.assertEqual(d_inc["missing_keys"], ["cover", "prior0", "alt"])

        with tempfile.TemporaryDirectory() as tmpdir:
            draft_file = Path(tmpdir, "quad.txt")
            draft_file.write_text(
                "境: 白令海雪蟹封闭海湾\n"
                "言: 单凭捕捞量无法解释骤降\n"
                "前设: 封闭海湾平衡\n"
                "异解: 非捕捞死亡占 25523/20\n",
                encoding="utf-8",
            )
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main(
                    ["wen", "draft", "--file", str(draft_file), "--strict", "--json"]
                )
            self.assertEqual(rc, 0)
            d_ok = json.loads(buf.getvalue())
            self.assertTrue(d_ok["untrusted_source"])
            self.assertTrue(d_ok["ready_for_s1"])
            self.assertEqual(d_ok["missing_keys"], [])

    def test_cli_wen_refresh_lazy_import_fail_closed_and_dispatch(self) -> None:
        # 1. Fail-closed when mirror.m2_refresher is unavailable
        saved = sys.modules.get("mirror.wen.m2_refresher")
        sys.modules["mirror.wen.m2_refresher"] = None  # type: ignore[assignment]
        out_buf = io.StringIO()
        err_buf = io.StringIO()
        try:
            with redirect_stdout(out_buf), redirect_stderr(err_buf):
                rc_missing = cli.main(
                    ["wen", "refresh", "--target", "snow-crab", "--json"]
                )
        finally:
            if saved is None:
                sys.modules.pop("mirror.wen.m2_refresher", None)
            else:
                sys.modules["mirror.wen.m2_refresher"] = saved
        self.assertEqual(rc_missing, 2)
        err_json = json.loads(out_buf.getvalue())
        self.assertEqual(err_json["error"], "m2_refresher_unavailable")
        self.assertIn("m2_refresher", err_buf.getvalue())

        # 2. Dispatch with a stub mirror.m2_refresher module and --out
        fake_mod = SimpleNamespace(
            refresh_snow_crab_receipt=lambda root, item_name="蟹湾闭假": {
                "schema": "m0-receipt/v1",
                "status": "refuted",
                "item_name": item_name,
                "digest_hex": "c" * 64,
                "residual_exact": "28000/2477",
            },
            refresh_tr2_l5_receipt=lambda root, item_name="行为律分岔证", claim_mode="act_law_split": {
                "schema": "m0-receipt/v1",
                "status": "refuted" if claim_mode == "real_harm_overclaim" else "verified",
                "item_name": item_name,
                "digest_hex": "d" * 64,
            },
            refresh_ad1_real_harm_receipt=(
                lambda root, item_name="银行代理实害证", claim_mode="non_overlap_allow": {
                    "schema": "m0-receipt/v1",
                    "status": (
                        "refuted" if claim_mode == "overlap_allow_overclaim" else "verified"
                    ),
                    "item_name": item_name,
                    "digest_hex": "a" * 64,
                }
            ),
            refresh_bridges_ledger_receipt=lambda root, item_name="跨核桥账本": {
                "schema": "m0-receipt/v1",
                "status": "verified",
                "item_name": item_name,
                "digest_hex": "e" * 64,
            },
        )
        saved_after = sys.modules.get("mirror.wen.m2_refresher")
        sys.modules["mirror.wen.m2_refresher"] = fake_mod  # type: ignore[assignment]
        try:
            with tempfile.TemporaryDirectory() as tmpdir:
                out_file = Path(tmpdir, "receipt.json")
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc_ok = cli.main(
                        [
                            "wen",
                            "refresh",
                            "--target",
                            "tr2-l5",
                            "--claim-mode",
                            "real_harm_overclaim",
                            "--out",
                            str(out_file),
                            "--json",
                        ]
                    )
                self.assertEqual(rc_ok, 0)
                parsed = json.loads(buf.getvalue())
                self.assertEqual(parsed["status"], "refuted")
                self.assertEqual(json.loads(out_file.read_text(encoding="utf-8")), parsed)

                ad1_buf = io.StringIO()
                with redirect_stdout(ad1_buf):
                    rc_ad1 = cli.main(
                        [
                            "wen",
                            "refresh",
                            "--target",
                            "ad1-real-harm",
                            "--claim-mode",
                            "overlap_allow_overclaim",
                            "--json",
                        ]
                    )
                self.assertEqual(rc_ad1, 0)
                self.assertEqual(json.loads(ad1_buf.getvalue())["status"], "refuted")

                bad_err = io.StringIO()
                with redirect_stderr(bad_err):
                    rc_bad = cli.main(
                        [
                            "wen",
                            "refresh",
                            "--target",
                            "ad1-real-harm",
                            "--claim-mode",
                            "act_law_split",
                            "--json",
                        ]
                    )
                self.assertEqual(rc_bad, 2)
                self.assertIn("Invalid --claim-mode", bad_err.getvalue())
        finally:
            if saved_after is None:
                sys.modules.pop("mirror.wen.m2_refresher", None)
            else:
                sys.modules["mirror.wen.m2_refresher"] = saved_after


class McpWenPrwToolsTests(unittest.TestCase):
    def test_mcp_tools_list_and_roundtrip(self) -> None:
        list_resp = handle_rpc_request({"jsonrpc": "2.0", "id": 1, "method": "tools/list"})
        self.assertIsNotNone(list_resp)
        if list_resp is None:
            self.fail("Expected tools/list response")
        names = [t["name"] for t in list_resp["result"]["tools"]]
        self.assertIn("mirror_wen_draft", names)
        self.assertIn("mirror_prw_phi_status", names)

        # 1. mirror_wen_draft preserves untrusted_source=True
        draft_resp = handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "mirror_wen_draft",
                    "arguments": {"text": "Only prose token."},
                },
            }
        )
        self.assertIsNotNone(draft_resp)
        if draft_resp is None:
            self.fail("Expected mirror_wen_draft response")
        self.assertFalse(draft_resp["result"]["isError"])
        sc_draft = draft_resp["result"]["structuredContent"]
        self.assertTrue(sc_draft["untrusted_source"])
        self.assertFalse(sc_draft["ready_for_s1"])

        # 2. mirror_prw_phi_status default ledger
        status_resp = handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {"name": "mirror_prw_phi_status", "arguments": {}},
            }
        )
        self.assertIsNotNone(status_resp)
        if status_resp is None:
            self.fail("Expected mirror_prw_phi_status response")
        self.assertFalse(status_resp["result"]["isError"])
        sc_status = status_resp["result"]["structuredContent"]
        self.assertEqual(sc_status["ledger_path"], str(DEFAULT_PRW_PHI_LEDGER))
        self.assertEqual(sc_status["verdict"], VERDICT_COLLECTING)
        self.assertEqual(sc_status["n_scored"], 0)
        self.assertFalse(_contains_float_obj(sc_status))

        # 3. mirror_prw_phi_status custom ledger & missing ledger
        with tempfile.TemporaryDirectory() as tmpdir:
            custom_ledger = Path(tmpdir, "custom.jsonl")
            append_prw_phi_entry(
                custom_ledger,
                PRWPhiEntry(
                    schema=PRW_PHI_ENTRY_SCHEMA,
                    unit_id="mcp-u1",
                    task_category="domain_gate",
                    intake_commit="2e7969616c",
                    artifact_sha256=SAMPLE_SHA,
                    verdict_anchor="mirror/mcp_server.py:50",
                    author_id="alice",
                    reviewer_id="bob",
                    t_setup_min=1,
                    t_triage_base_min=4,
                    t_triage_phi_min=3,
                    real_catch_delta=1,
                    benign_fp=False,
                    is_benign_control=True,
                    timing_verified_human=True,
                ),
            )
            custom_resp = handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 4,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_prw_phi_status",
                        "arguments": {"ledger_path": str(custom_ledger)},
                    },
                }
            )
            self.assertIsNotNone(custom_resp)
            if custom_resp is None:
                self.fail("Expected custom status response")
            self.assertFalse(custom_resp["result"]["isError"])
            self.assertEqual(custom_resp["result"]["structuredContent"]["n_scored"], 1)

            missing_resp = handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 5,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_prw_phi_status",
                        "arguments": {"ledger_path": str(Path(tmpdir, "missing.jsonl"))},
                    },
                }
            )
            self.assertIsNotNone(missing_resp)
            if missing_resp is None:
                self.fail("Expected missing ledger response")
            self.assertTrue(missing_resp["result"]["isError"])


if __name__ == "__main__":
    unittest.main()
