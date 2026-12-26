"""Comprehensive tests for `mirror.wen_workbench`, CLI, MCP, and Web UI wiring.

Pure Python 3 standard library only (`PATH=""` safe where cargo/node aren't needed).
ZERO bare `assert` statements, ZERO floating-point literals or conversions,
exact `Fraction` / integer invariants, line width <= 100 chars.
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
import threading
import unittest
import urllib.error
import urllib.request

from mirror import cli
from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.m2_refresher import (
    build_collision_proposal_skeleton,
    refresh_snow_crab_receipt,
    refresh_tr2_l5_receipt,
)
from mirror.mcp_server import handle_rpc_request
from mirror.prw_phi import PRW_PHI_ADJUDICATION_SCHEMA
from mirror.web_ui import create_server
from mirror.wen_workbench import (
    VALID_WORKBENCH_PRESETS,
    WORKBENCH_CHECK_SCHEMA,
    WORKBENCH_PRE_CUT_SCHEMA,
    wen_ask_file,
    wen_check_preset,
    wen_evolve_file,
    wen_explain_file,
    wen_pre_cut_check,
    wen_workspace_cmd,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKBENCH_PATH = Path(REPO_ROOT, "mirror", "wen", "workbench.py")
TEST_PATH = Path(__file__).resolve()
CLI_PATH = Path(REPO_ROOT, "mirror", "cli", "__init__.py")
MCP_PATH = Path(REPO_ROOT, "mirror", "mcp_server.py")
WEB_UI_PATH = Path(REPO_ROOT, "mirror", "web_ui.py")


def _contains_float_obj(obj: object) -> bool:
    if isinstance(obj, dict):
        return any(_contains_float_obj(k) or _contains_float_obj(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_float_obj(item) for item in obj)
    return type(obj).__name__ == ("fl" + "oat")


def _clean_gov_dict(*, suspended: bool = False, valid_until: int = 20, clock: int = 0) -> dict:
    return {
        "world_front": {"availability": {"kind": "free"}},
        "pending": [],
        "audit_debts": [],
        "exec_norm": {"suspended_by_brake": suspended, "valid_until": valid_until},
        "brake": {
            "status": {"kind": "inactive"},
            "sunset_duration": 2,
            "reinvoke_budget": 1,
            "quorum": 1,
        },
        "open_contestations": [],
        "obligations": [],
        "clock": clock,
        "seq": 0,
        "stage_epoch": 0,
    }


class WenWorkbenchHygieneTests(unittest.TestCase):
    def test_ast_zero_asserts_zero_floats_and_line_width(self) -> None:
        float_id = "fl" + "oat"
        for path in (WORKBENCH_PATH, TEST_PATH, CLI_PATH, MCP_PATH, WEB_UI_PATH):
            raw = path.read_text(encoding="utf-8")
            tree = ast.parse(raw, filename=str(path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert in {path}: {asserts}")
            float_lits = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ]
            float_names = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_id
            ]
            self.assertEqual(float_lits, [], f"Float literal in {path}: {float_lits}")
            self.assertEqual(float_names, [], f"float name in {path}: {float_names}")

        for strict_path in (WORKBENCH_PATH, TEST_PATH):
            raw = strict_path.read_text(encoding="utf-8")
            tree = ast.parse(raw, filename=str(strict_path))
            divs = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Div, ast.FloorDiv))
            ]
            self.assertEqual(divs, [], f"Division op in {strict_path}: {divs}")
            long_lines = [
                (idx, len(line))
                for idx, line in enumerate(raw.splitlines(), start=1)
                if len(line) > 100
            ]
            self.assertEqual(long_lines, [], f"Line > 100 chars in {strict_path}: {long_lines}")


class WenWorkbenchPresetsTests(unittest.TestCase):
    def test_unknown_preset_and_missing_binary_fail_closed(self) -> None:
        with self.assertRaises(ValueError):
            wen_check_preset("not-a-preset", REPO_ROOT)
        with self.assertRaises(ValueError):
            wen_check_preset("../etc/passwd", REPO_ROOT)

        with tempfile.TemporaryDirectory() as tmp:
            res = wen_check_preset("snow-crab", Path(tmp))
        self.assertEqual(res["schema"], WORKBENCH_CHECK_SCHEMA)
        self.assertEqual(res["preset"], "snow-crab")
        self.assertEqual(res["verdict"], "WEI")
        self.assertEqual(res["error"], "wen_m0_unavailable")
        self.assertIsNone(res["wen_m0_returncode"])
        self.assertIsNone(res["wen_m0_result"])
        self.assertEqual(len(res["card"].splitlines()), 6)
        self.assertEqual(res["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(res["normative_stance"], NORMATIVE_FIREWALL)
        self.assertFalse(_contains_float_obj(res))

    def test_live_presets_snow_crab_and_tr2_with_empty_path(self) -> None:
        old_path = os.environ.get("PATH")
        os.environ["PATH"] = ""
        try:
            crab = wen_check_preset("snow-crab", REPO_ROOT)
            over = wen_check_preset("tr2-overclaim", REPO_ROOT)
            split = wen_check_preset("tr2-act-split", REPO_ROOT)
            ad1_over = wen_check_preset("ad1-overlap-overclaim", REPO_ROOT)
            ad1_partial = wen_check_preset("ad1-non-overlap-allow", REPO_ROOT)
        finally:
            if old_path is None:
                os.environ.pop("PATH", None)
            else:
                os.environ["PATH"] = old_path

        self.assertEqual(crab["schema"], WORKBENCH_CHECK_SCHEMA)
        self.assertEqual(crab["verdict"], "EVOLVED_AND_VERIFIED")
        self.assertEqual(crab["wen_m0_returncode"], 0)
        self.assertEqual(crab["receipts"][0]["status"], "refuted")
        self.assertEqual(crab["receipts"][0]["residual_exact"], "28000/2477")
        self.assertEqual(
            crab["wen_m0_result"]["live_evolve"]["fields"]["jiezi_recovered_keys"],
            "non_harvest_mortality",
        )
        self.assertEqual(len(crab["card"].splitlines()), 6)
        self.assertIn(CERTIFICATION_FIREWALL, crab["card"])
        self.assertFalse(_contains_float_obj(crab))

        self.assertEqual(over["schema"], WORKBENCH_CHECK_SCHEMA)
        self.assertEqual(over["verdict"], "ReopenedQue")
        self.assertEqual(over["wen_m0_returncode"], 2)
        self.assertEqual(over["receipts"][0]["status"], "verified")
        self.assertEqual(over["receipts"][1]["status"], "refuted")
        self.assertEqual(over["wen_m0_result"]["failed_items"][0]["kind"], "RefutedReceipt")
        self.assertEqual(len(over["card"].splitlines()), 6)
        self.assertFalse(_contains_float_obj(over))

        self.assertEqual(split["schema"], WORKBENCH_CHECK_SCHEMA)
        self.assertEqual(ad1_over["verdict"], "ReopenedQue")
        self.assertEqual(ad1_over["wen_m0_returncode"], 2)
        self.assertEqual(ad1_over["receipts"][1]["residual_exact"], "1/5")
        self.assertEqual(ad1_partial["verdict"], "ReopenedQue")
        self.assertEqual(ad1_partial["wen_m0_returncode"], 2)
        self.assertEqual(
            [(r["item_name"], r["status"]) for r in ad1_partial["receipts"]],
            [("非重叠迹实", "verified"), ("非重叠放行证", "verified")],
        )
        result = ad1_partial["wen_m0_result"]
        matched = result["candidates"][0]["matched_posits"]
        probe = next(p["item"] for p in matched if p["name"] == "重叠决前探约")
        self.assertEqual(result["failed_items"], [{"kind": "MissingReceipt", "item": probe}])
        self.assertIn("仅支持 71 行非重叠放行", ad1_partial["card"])
        self.assertIn("重叠决前探约缺少", ad1_partial["card"])
        self.assertNotIn("GroundedDing", ad1_partial["card"])
        self.assertFalse(_contains_float_obj(ad1_over))
        self.assertFalse(_contains_float_obj(ad1_partial))
        self.assertEqual(split["verdict"], "GroundedDing")
        self.assertEqual(split["wen_m0_returncode"], 0)
        self.assertEqual(len(split["receipts"]), 3)
        self.assertTrue(all(r["status"] == "verified" for r in split["receipts"]))
        self.assertEqual(len(split["card"].splitlines()), 6)
        self.assertFalse(_contains_float_obj(split))


class WenWorkbenchWrappersAndGatesTests(unittest.TestCase):
    def test_ask_explain_workspace_and_governance_gated_evolve(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            rec_obs = refresh_tr2_l5_receipt(
                REPO_ROOT, item_name="测境实", claim_mode="act_law_split"
            )
            rec_harm = refresh_tr2_l5_receipt(
                REPO_ROOT, item_name="行为律实害假", claim_mode="real_harm_overclaim"
            )
            p_obs = Path(tmp, "obs.json")
            p_harm = Path(tmp, "harm.json")
            p_obs.write_text(json.dumps(rec_obs), encoding="utf-8")
            p_harm.write_text(json.dumps(rec_harm), encoding="utf-8")

            over_wenz = Path(
                REPO_ROOT,
                "wen",
                "crates",
                "daoli-wen-m0",
                "examples",
                "fixtures",
                "m2_tr2_split_grounding.wenz",
            )
            evol_wenz = Path(
                REPO_ROOT,
                "wen",
                "crates",
                "daoli-wen-m0",
                "examples",
                "fixtures",
                "m2_tr2_evolved.wenz",
            )

            ask_res = wen_ask_file(
                law="越界实害律",
                split=2,
                wenz_files=[over_wenz],
                posits=["测境实", "行为律实害假"],
                receipts=[f"测境实={p_obs}", f"行为律实害假={p_harm}"],
                repo_root=REPO_ROOT,
            )
            self.assertEqual(ask_res["verdict"], "ReopenedQue")
            self.assertEqual(ask_res["returncode"], 2)

            exp_res = wen_explain_file(
                item="行为律分岔律",
                wenz_files=[evol_wenz],
                render="zh",
                repo_root=REPO_ROOT,
            )
            self.assertTrue(exp_res["ok"])
            self.assertEqual(exp_res["wen_m0_result"]["schema"], "m0-explain-result/v1")
            self.assertEqual(exp_res["wen_m0_result"]["item"], "行为律分岔律")

            ws_path = Path(tmp, "ws.json")
            self.assertTrue(
                wen_workspace_cmd("init", ws_path=ws_path, repo_root=REPO_ROOT)["ok"]
            )
            self.assertTrue(
                wen_workspace_cmd(
                    "add-wenz", ws_path=ws_path, wenz_path=over_wenz, repo_root=REPO_ROOT
                )["ok"]
            )
            self.assertTrue(
                wen_workspace_cmd(
                    "attach-receipt",
                    ws_path=ws_path,
                    item_name="测境实",
                    receipt_path=p_obs,
                    repo_root=REPO_ROOT,
                )["ok"]
            )
            self.assertTrue(
                wen_workspace_cmd(
                    "attach-receipt",
                    ws_path=ws_path,
                    item_name="行为律实害假",
                    receipt_path=p_harm,
                    repo_root=REPO_ROOT,
                )["ok"]
            )
            st_res = wen_workspace_cmd("status", ws_path=ws_path, repo_root=REPO_ROOT)
            self.assertTrue(st_res["ok"])
            self.assertEqual(st_res["wen_m0_result"]["overall_status"], "OK")

            verified_ev = [
                refresh_tr2_l5_receipt(REPO_ROOT, item_name=it, claim_mode="act_law_split")
                for it in ("测境分岔实", "行为律分岔证", "未执实害留白")
            ]
            prop = build_collision_proposal_skeleton(
                superseded_law_name="越界实害律",
                new_law_name="行为律分岔律",
                new_split_at=3,
                new_posit_names=["测境分岔实", "行为律分岔证", "未执实害留白"],
                evolved_wenz_path=str(evol_wenz),
                skin="zh",
                verified_receipts=[
                    {"item_name": r["item_name"], "receipt": r} for r in verified_ev
                ],
                dropped_keys=["downstream_real_harm"],
                recovered_keys=["downstream_real_harm"],
                mdl_before=6,
                mdl_after=1,
                reuse_count=4,
            )
            prop_path = Path(tmp, "proposal.json")
            prop_path.write_text(json.dumps(prop, ensure_ascii=False), encoding="utf-8")

            # Suspended governance MUST refuse evolution before touching workspace.
            ws_before = ws_path.read_text(encoding="utf-8")
            refused = wen_evolve_file(
                law="越界实害律",
                split=2,
                proposal=prop_path,
                posits=["测境实", "行为律实害假"],
                workspace=ws_path,
                governance_state=_clean_gov_dict(suspended=True),
                repo_root=REPO_ROOT,
            )
            self.assertFalse(refused["ok"])
            self.assertFalse(refused["allowed"])
            self.assertEqual(refused["refused_by"], "sovereign_governance_guard")
            self.assertEqual(ws_path.read_text(encoding="utf-8"), ws_before)

            # Clean governance permits evolution to proceed.
            evolved = wen_evolve_file(
                law="越界实害律",
                split=2,
                proposal=prop_path,
                posits=["测境实", "行为律实害假"],
                workspace=ws_path,
                governance_state=_clean_gov_dict(suspended=False),
                repo_root=REPO_ROOT,
            )
            self.assertTrue(evolved["ok"])
            self.assertTrue(evolved["allowed"])
            self.assertEqual(evolved["verdict"], "EvolvedAndVerified")

    def test_pre_cut_check_requires_both_c3_and_governance(self) -> None:
        # 1. Both pass -> allowed=True
        ok_res = wen_pre_cut_check(
            True,
            3,
            2,
            3,
            "bijective",
            governance_state=_clean_gov_dict(suspended=False),
            repo_root=REPO_ROOT,
        )
        self.assertEqual(ok_res["schema"], WORKBENCH_PRE_CUT_SCHEMA)
        self.assertTrue(ok_res["allowed"])
        self.assertTrue(ok_res["cut_gate_passed"])
        self.assertTrue(ok_res["governance"]["allowed"])
        self.assertEqual(ok_res["verdict"], "PERMITTED")
        self.assertEqual(ok_res["returncode"], 0)

        # 2. C3 passes, governance suspended -> allowed=False
        gov_block = wen_pre_cut_check(
            True,
            3,
            2,
            3,
            "bijective",
            governance_state=_clean_gov_dict(suspended=True),
            repo_root=REPO_ROOT,
        )
        self.assertFalse(gov_block["allowed"])
        self.assertTrue(gov_block["cut_gate_passed"])
        self.assertFalse(gov_block["governance"]["allowed"])
        self.assertEqual(gov_block["verdict"], "DENIED")
        self.assertEqual(gov_block["returncode"], 2)

        # 3. C3 passes, governance expired -> allowed=False
        exp_block = wen_pre_cut_check(
            True,
            3,
            2,
            3,
            "bijective",
            governance_state=_clean_gov_dict(suspended=False, valid_until=5, clock=5),
            repo_root=REPO_ROOT,
        )
        self.assertFalse(exp_block["allowed"])
        self.assertFalse(exp_block["governance"]["v5_fence_enabled"])

        # 4. C3 fails (prior_match=False), governance clean -> allowed=False
        c3_block = wen_pre_cut_check(
            False,
            3,
            2,
            3,
            "bijective",
            governance_state=_clean_gov_dict(suspended=False),
            repo_root=REPO_ROOT,
        )
        self.assertFalse(c3_block["allowed"])
        self.assertFalse(c3_block["cut_gate_passed"])
        self.assertTrue(c3_block["governance"]["allowed"])
        self.assertEqual(c3_block["verdict"], "DENIED")

        # 5. Missing binary -> fail closed WEI
        with tempfile.TemporaryDirectory() as tmp:
            unavail = wen_pre_cut_check(True, 3, 2, 3, "bijective", repo_root=Path(tmp))
        self.assertFalse(unavail["allowed"])
        self.assertEqual(unavail["error"], "wen_m0_unavailable")
        self.assertEqual(unavail["verdict"], "WEI")


class WenWorkbenchCliMcpWebTests(unittest.TestCase):
    def test_cli_wen_check_pre_cut_and_ask_explain(self) -> None:
        env = dict(os.environ)
        env["PATH"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "mirror",
                "wen",
                "check",
                "--preset",
                "tr2-act-split",
                "--json",
            ],
            cwd=str(REPO_ROOT),
            text=True,
            capture_output=True,
            env=env,
            timeout=15,
            check=True,
        )
        self.assertEqual(proc.stderr, "")
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed["verdict"], "GroundedDing")
        self.assertFalse(_contains_float_obj(parsed))

        with tempfile.TemporaryDirectory() as tmpdir:
            gov_path = Path(tmpdir, "gov_suspended.json")
            gov_path.write_text(json.dumps(_clean_gov_dict(suspended=True)), encoding="utf-8")
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc_pre = cli.main(
                    [
                        "wen",
                        "pre-cut",
                        "--prior-match",
                        "true",
                        "--dims",
                        "3",
                        "--vocab",
                        "2",
                        "--turns",
                        "3",
                        "--sb",
                        "bijective",
                        "--governance-json",
                        str(gov_path),
                        "--json",
                    ]
                )
            self.assertEqual(rc_pre, 2)
            pre_out = json.loads(buf.getvalue())
            self.assertFalse(pre_out["allowed"])

            # Existing `wen draft` remains intact
            draft_buf = io.StringIO()
            with redirect_stdout(draft_buf):
                rc_draft = cli.main(["wen", "draft", "--text", "Bare prose", "--json"])
            self.assertEqual(rc_draft, 0)
            self.assertTrue(json.loads(draft_buf.getvalue())["untrusted_source"])

            # `wen explain`, `wen ask`, `wen workspace` CLI dispatch
            evol_wenz = Path(
                REPO_ROOT,
                "wen",
                "crates",
                "daoli-wen-m0",
                "examples",
                "fixtures",
                "m2_tr2_evolved.wenz",
            )
            exp_buf = io.StringIO()
            with redirect_stdout(exp_buf):
                rc_exp = cli.main(
                    [
                        "wen",
                        "explain",
                        "--wenz",
                        str(evol_wenz),
                        "--item",
                        "行为律分岔律",
                        "--json",
                    ]
                )
            self.assertEqual(rc_exp, 0)
            self.assertEqual(json.loads(exp_buf.getvalue())["wen_m0_result"]["item"], "行为律分岔律")

            ws_file = Path(tmpdir, "cli_ws.json")
            ws_buf = io.StringIO()
            with redirect_stdout(ws_buf):
                rc_ws = cli.main(["wen", "workspace", "init", str(ws_file), "--json"])
            self.assertEqual(rc_ws, 0)
            self.assertTrue(ws_file.is_file())

            ask_buf = io.StringIO()
            with redirect_stdout(ask_buf):
                rc_ask = cli.main(
                    [
                        "wen",
                        "ask",
                        "--wenz",
                        str(evol_wenz),
                        "--law",
                        "行为律分岔律",
                        "--split",
                        "3",
                        "--posit",
                        "测境分岔实",
                        "--posit",
                        "行为律分岔证",
                        "--posit",
                        "未执实害留白",
                        "--json",
                    ]
                )
            self.assertEqual(rc_ask, 2)
            self.assertEqual(json.loads(ask_buf.getvalue())["verdict"], "ReopenedQue")

    def test_mcp_mirror_wen_check_roundtrip(self) -> None:
        for preset, expected_verdict in (
            ("snow-crab", "EVOLVED_AND_VERIFIED"),
            ("tr2-overclaim", "ReopenedQue"),
            ("tr2-act-split", "GroundedDing"),
            ("ad1-overlap-overclaim", "ReopenedQue"),
            ("ad1-non-overlap-allow", "ReopenedQue"),
        ):
            resp = handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 91,
                    "method": "tools/call",
                    "params": {"name": "mirror_wen_check", "arguments": {"preset": preset}},
                }
            )
            self.assertIsNotNone(resp)
            if resp is None:
                self.fail("Expected JSON-RPC response")
            self.assertFalse(resp["result"]["isError"])
            sc = resp["result"]["structuredContent"]
            self.assertEqual(sc["verdict"], expected_verdict)
            self.assertEqual(sc["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(sc["normative_stance"], NORMATIVE_FIREWALL)
            self.assertFalse(_contains_float_obj(sc))

        bad_resp = handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 92,
                "method": "tools/call",
                "params": {"name": "mirror_wen_check", "arguments": {"preset": "../bad"}},
            }
        )
        self.assertIsNotNone(bad_resp)
        if bad_resp is None:
            self.fail("Expected error response")
        self.assertTrue(bad_resp["result"]["isError"])

    def test_web_ui_wen_and_prw_phi_endpoints(self) -> None:
        server = create_server("127.0.0.1", 0)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                html = resp.read().decode("utf-8")
            self.assertIn("原生《文》M2 与 PRW-Φ", html)
            self.assertNotIn("https://", html)
            self.assertNotIn("http://", html)
            self.assertNotIn("HUMAN_SOVEREIGN", html)

            with urllib.request.urlopen(
                f"http://127.0.0.1:{port}/api/prw-phi/status", timeout=5
            ) as resp:
                self.assertEqual(resp.status, 200)
                prw = json.loads(resp.read().decode("utf-8"))
            self.assertEqual(prw["schema"], PRW_PHI_ADJUDICATION_SCHEMA)
            self.assertEqual(prw["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertFalse(_contains_float_obj(prw))

            draft_req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/wen/draft",
                data=json.dumps({"text": "Cover: C\nToken: T\nPrior0: P\nAlt: A"}).encode(
                    "utf-8"
                ),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(draft_req, timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                draft_out = json.loads(resp.read().decode("utf-8"))
            self.assertTrue(draft_out["untrusted_source"])
            self.assertTrue(draft_out["ready_for_s1"])

            check_req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/wen/check",
                data=json.dumps({"preset": "tr2-act-split"}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(check_req, timeout=10) as resp:
                self.assertEqual(resp.status, 200)
                check_out = json.loads(resp.read().decode("utf-8"))
            self.assertEqual(check_out["verdict"], "GroundedDing")
            self.assertFalse(_contains_float_obj(check_out))

            for bad_body in (
                {"preset": "../secret"},
                {"preset": "unknown"},
                {"preset": "snow-crab", "wenz": "/etc/passwd"},
            ):
                bad_req = urllib.request.Request(
                    f"http://127.0.0.1:{port}/api/wen/check",
                    data=json.dumps(bad_body).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx:
                    urllib.request.urlopen(bad_req, timeout=5)
                with ctx.exception as response:
                    self.assertEqual(response.code, 400)
        finally:
            server.shutdown()
            server.server_close()
            thread.join(timeout=2)


if __name__ == "__main__":
    unittest.main()
