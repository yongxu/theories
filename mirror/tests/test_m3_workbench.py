"""Tests for M3 Wen workbench, structured collision proposer, CLI, MCP, and Web UI.

Pure Python 3 standard library only.
ZERO bare `assert` statements, ZERO floating-point literals or `float()`,
ZERO `/` or `//` division operators, line width <= 100 chars.
"""

from __future__ import annotations

import ast
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import threading
import unittest
from unittest import mock
import urllib.error
import urllib.request

from mirror import cli
from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.m2_refresher import refresh_tr2_l5_receipt
from mirror.m3_proposer import (
    M3_PROPOSAL_RESULT_SCHEMA,
    M3_PROPOSE_EVOLVE_SCHEMA,
    propose_narrowed_evolution,
    run_propose_and_evolve,
)
from mirror.mcp_server import handle_rpc_request
from mirror.web_ui import build_html_page, create_server
from mirror.wen_workbench import (
    WORKBENCH_COVER_SCHEMA,
    WORKBENCH_GENESIS_SCHEMA,
    WORKBENCH_GOV_STATUS_SCHEMA,
    WORKBENCH_GOV_STEP_SCHEMA,
    wen_ask_file,
    wen_cover_check,
    wen_genesis_probe,
    wen_gov_status,
    wen_gov_step,
    wen_propose_evolve,
    wen_workspace_cmd,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
M3_PROPOSER_PATH = Path(REPO_ROOT, "mirror", "wen", "m3_proposer.py")
WORKBENCH_PATH = Path(REPO_ROOT, "mirror", "wen", "workbench.py")
CLI_PATH = Path(REPO_ROOT, "mirror", "cli", "__init__.py")
MCP_PATH = Path(REPO_ROOT, "mirror", "mcp_server.py")
WEB_UI_PATH = Path(REPO_ROOT, "mirror", "web_ui.py")
TEST_MIRROR_PATH = Path(REPO_ROOT, "mirror", "tests", "test_mirror.py")
TEST_PATH = Path(__file__).resolve()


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


def _stub_cli_json(payload: dict[str, object], *, returncode: int = 0) -> dict[str, object]:
    raw = json.dumps(payload, ensure_ascii=False)
    return {
        "binary_path": "/stub/wen_m0",
        "args": [],
        "returncode": returncode,
        "ok": returncode == 0,
        "stdout": raw + "\n",
        "stderr": "",
        "parsed_json": payload,
    }


class M3WorkbenchHygieneTests(unittest.TestCase):
    def test_ast_hygiene_zero_asserts_zero_floats_and_line_width(self) -> None:
        float_id = "fl" + "oat"
        for path in (
            M3_PROPOSER_PATH,
            WORKBENCH_PATH,
            CLI_PATH,
            MCP_PATH,
            WEB_UI_PATH,
            TEST_PATH,
        ):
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

        for strict_path in (M3_PROPOSER_PATH, WORKBENCH_PATH, TEST_PATH):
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

        mirror_raw = TEST_MIRROR_PATH.read_text(encoding="utf-8")
        mirror_tree = ast.parse(mirror_raw, filename=str(TEST_MIRROR_PATH))
        mirror_floats = [
            n.lineno
            for n in ast.walk(mirror_tree)
            if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
        ]
        self.assertEqual(mirror_floats, [])


class M3CollisionProposerLiveTests(unittest.TestCase):
    def test_propose_fail_closed_on_grounded_and_empty_failures(self) -> None:
        wenz_src = Path(
            REPO_ROOT,
            "wen",
            "crates",
            "daoli-wen-m0",
            "examples",
            "fixtures",
            "m2_tr2_split_grounding.wenz",
        ).read_text(encoding="utf-8")
        for bad_ask in (
            {"verdict": "GroundedDing", "failed_items": [{"kind": "RefutedReceipt"}]},
            {"verdict": "ReopenedQue", "failed_items": []},
            {"verdict": "Wei", "failed_items": []},
        ):
            res = propose_narrowed_evolution(
                bad_ask,
                wenz_source=wenz_src,
                old_law="越界实害律",
                new_unit_id="TR2-NARROWED-M3",
                new_law_zh="行为律分岔守律",
                new_law_en="tr2_act_split_narrowed_law",
                guard_key="downstream_real_harm",
                guard_zh="实害留白核",
                guard_en="downstream_open_ok",
            )
            self.assertEqual(res["ok"], False)
            self.assertEqual(res["error"], "no_collision_to_propose")
            self.assertIs(res["untrusted_source"], True)

        with tempfile.TemporaryDirectory() as tmpdir:
            pe_fail = wen_propose_evolve(
                {"verdict": "GroundedDing", "failed_items": []},
                workdir=tmpdir,
                wenz_source=wenz_src,
                old_law="越界实害律",
                old_split=2,
                new_unit_id="TR2-NARROWED-M3",
                new_law_zh="行为律分岔守律",
                new_law_en="tr2_act_split_narrowed_law",
                guard_key="downstream_real_harm",
                guard_zh="实害留白核",
                guard_en="downstream_open_ok",
                repo_root=REPO_ROOT,
            )
            self.assertFalse(pe_fail["ok"])
            self.assertEqual(pe_fail["error"], "no_collision_to_propose")
            self.assertIs(pe_fail["untrusted_source"], True)
            self.assertEqual(list(Path(tmpdir).iterdir()), [])

    def test_live_propose_and_evolve_roundtrip_passes_referee(self) -> None:
        wenz_path = Path(
            REPO_ROOT,
            "wen",
            "crates",
            "daoli-wen-m0",
            "examples",
            "fixtures",
            "m2_tr2_split_grounding.wenz",
        )
        wenz_src = wenz_path.read_text(encoding="utf-8")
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
            p_obs.write_text(json.dumps(rec_obs, ensure_ascii=False), encoding="utf-8")
            p_harm.write_text(json.dumps(rec_harm, ensure_ascii=False), encoding="utf-8")

            ask_res = wen_ask_file(
                law="越界实害律",
                split=2,
                wenz_files=[wenz_path],
                posits=["测境实", "行为律实害假"],
                receipts=[f"测境实={p_obs}", f"行为律实害假={p_harm}"],
                repo_root=REPO_ROOT,
            )
            self.assertEqual(ask_res["verdict"], "ReopenedQue")
            self.assertEqual(ask_res["returncode"], 2)

            prop = propose_narrowed_evolution(
                ask_res,
                wenz_source=wenz_src,
                old_law="越界实害律",
                new_unit_id="TR2-NARROWED-M3",
                new_law_zh="行为律分岔守律",
                new_law_en="tr2_act_split_narrowed_law",
                guard_key="downstream_real_harm",
                guard_zh="实害留白核",
                guard_en="downstream_open_ok",
                recovered_keys=("downstream_real_harm",),
            )
            self.assertEqual(prop["schema"], M3_PROPOSAL_RESULT_SCHEMA)
            self.assertIs(prop["ok"], True)
            self.assertIs(prop["untrusted_source"], True)
            self.assertIs(prop["proposal"]["untrusted_source"], True)
            self.assertEqual(prop["proposal"]["schema"], "m0-evolution-proposal/v1")
            self.assertEqual(prop["proposal"]["recovered_keys"], ["downstream_real_harm"])
            self.assertEqual(prop["proposal"]["mdl_before"], 12)
            self.assertEqual(prop["proposal"]["mdl_after"], 4)
            self.assertEqual(prop["proposal"]["reuse_count"], 2)
            self.assertIn("B-INPUT", prop["de30_note"])
            for tok in ("然否", "然真", "理境", "合", "合立", "析"):
                self.assertIn(tok, prop["wenz_source"])

            new_posits = prop["new_posit_names"]
            self.assertEqual(len(new_posits), 3)
            verified_recs = [
                {
                    "item_name": pname,
                    "receipt": refresh_tr2_l5_receipt(
                        REPO_ROOT, item_name=pname, claim_mode="act_law_split"
                    ),
                }
                for pname in new_posits
            ]

            # Governance suspended refuses before invoking wen_m0.
            gov_block = wen_propose_evolve(
                ask_res,
                workdir=Path(tmp, "blocked_wd"),
                wenz_source=wenz_src,
                old_law="越界实害律",
                old_split=2,
                old_posits=["测境实", "行为律实害假"],
                old_receipts=[f"测境实={p_obs}", f"行为律实害假={p_harm}"],
                wenz_files=[wenz_path],
                new_unit_id="TR2-NARROWED-M3",
                new_law_zh="行为律分岔守律",
                new_law_en="tr2_act_split_narrowed_law",
                guard_key="downstream_real_harm",
                guard_zh="实害留白核",
                guard_en="downstream_open_ok",
                verified_receipts=verified_recs,
                recovered_keys=("downstream_real_harm",),
                governance_state=_clean_gov_dict(suspended=True),
                repo_root=REPO_ROOT,
            )
            self.assertFalse(gov_block["ok"])
            self.assertEqual(gov_block["refused_by"], "sovereign_governance_guard")
            self.assertEqual(gov_block["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(gov_block["normative_stance"], NORMATIVE_FIREWALL)

            # Live wen_m0 evolve + daoli-wen-referee roundtrip!
            evolved = wen_propose_evolve(
                ask_res,
                workdir=Path(tmp, "live_wd"),
                wenz_source=wenz_src,
                old_law="越界实害律",
                old_split=2,
                old_posits=["测境实", "行为律实害假"],
                old_receipts=[f"测境实={p_obs}", f"行为律实害假={p_harm}"],
                wenz_files=[wenz_path],
                new_unit_id="TR2-NARROWED-M3",
                new_law_zh="行为律分岔守律",
                new_law_en="tr2_act_split_narrowed_law",
                guard_key="downstream_real_harm",
                guard_zh="实害留白核",
                guard_en="downstream_open_ok",
                verified_receipts=verified_recs,
                recovered_keys=("downstream_real_harm",),
                governance_state=_clean_gov_dict(suspended=False),
                repo_root=REPO_ROOT,
            )
            self.assertEqual(evolved["schema"], M3_PROPOSE_EVOLVE_SCHEMA)
            self.assertTrue(evolved["ok"], evolved)
            self.assertTrue(evolved["evolved_and_verified"])
            self.assertEqual(evolved["verdict"], "EvolvedAndVerified")
            self.assertIs(evolved["untrusted_source"], True)
            self.assertEqual(evolved["wen_m0_result"]["schema"], "m0-evolve-result/v1")
            self.assertEqual(evolved["wen_m0_result"]["status"], "EvolvedAndVerified")
            self.assertGreaterEqual(evolved["wen_m0_result"]["referee_goals_count"], 1)
            self.assertEqual(evolved["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(evolved["normative_stance"], NORMATIVE_FIREWALL)
            self.assertFalse(_contains_float_obj(evolved))
            self.assertTrue(Path(evolved["wenz_path"]).is_file())
            self.assertTrue(Path(evolved["proposal_path"]).is_file())

            # Missing binary fails closed with WEI.
            missing = run_propose_and_evolve(
                ask_res,
                workdir=Path(tmp, "missing_bin_wd"),
                wenz_source=wenz_src,
                old_law="越界实害律",
                old_split=2,
                new_unit_id="TR2-NARROWED-M3",
                new_law_zh="行为律分岔守律",
                new_law_en="tr2_act_split_narrowed_law",
                guard_key="downstream_real_harm",
                guard_zh="实害留白核",
                guard_en="downstream_open_ok",
                repo_root=Path(tmp, "no_such_repo"),
            )
            self.assertFalse(missing["ok"])
            self.assertEqual(missing["error"], "wen_m0_unavailable")
            self.assertEqual(missing["verdict"], "WEI")


class M3WorkbenchHelpersTests(unittest.TestCase):
    def test_missing_binary_and_non_json_fail_closed_and_reject_floats(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            empty_root = Path(tmpdir)
            cover_spec = {
                "schema": "m0-cover-check/v1",
                "patches": [{"start": 0, "end": 2, "key": "scope", "value": "ok"}],
            }
            env_spec = {
                "schema": "m0-genesis-env/v1",
                "actions": ["a"],
                "states": ["s0", "s1"],
                "init_a": 0,
                "init_b": 1,
                "transitions": [],
                "obs": [],
                "halted_obs": [],
            }
            ws_file = Path(tmpdir, "ws.json")
            action_dict = {"action": "ClockTick"}

            for fn, args in (
                (wen_cover_check, (cover_spec,)),
                (wen_genesis_probe, (env_spec,)),
                (wen_gov_status, (ws_file,)),
                (wen_gov_step, (ws_file, action_dict)),
            ):
                res = fn(*args, repo_root=empty_root)
                self.assertFalse(res["ok"])
                self.assertEqual(res["error"], "wen_m0_unavailable")
                self.assertEqual(res["verdict"], "WEI")
                self.assertEqual(res["overall_certification"], CERTIFICATION_FIREWALL)
                self.assertEqual(res["normative_stance"], NORMATIVE_FIREWALL)

                with mock.patch(
                    "mirror.wen_workbench.run_wen_m0_cli",
                    return_value={
                        "binary_path": "/stub/wen_m0",
                        "args": [],
                        "returncode": 0,
                        "ok": True,
                        "stdout": "not valid json\n",
                        "stderr": "",
                        "parsed_json": None,
                    },
                ):
                    non_json = fn(*args, repo_root=REPO_ROOT)
                self.assertFalse(non_json["ok"])
                self.assertEqual(non_json["error"], "wen_m0_unavailable")
                self.assertEqual(non_json["verdict"], "WEI")

                with mock.patch(
                    "mirror.wen_workbench.run_wen_m0_cli",
                    return_value={
                        "binary_path": "/stub/wen_m0",
                        "args": [],
                        "returncode": 0,
                        "ok": True,
                        "stdout": '{"verdict": "Ding", "score": 1.25}\n',
                        "stderr": "",
                        "parsed_json": None,
                    },
                ):
                    with self.assertRaises(ValueError):
                        fn(*args, repo_root=REPO_ROOT)

            with self.assertRaises(ValueError):
                wen_cover_check('{"patches": [{"start": 1.5, "end": 2, "key": "k", "value": "v"}]}')
            with self.assertRaises(ValueError):
                wen_genesis_probe(
                    '{"actions": [], "states": [], "init_a": 0, "init_b": 1, '
                    '"transitions": [], "obs": [], "halted_obs": [], "max_depth": 2.5}'
                )
            with self.assertRaises(ValueError):
                wen_gov_step(ws_file, '{"action": "InvokeBrake", "until_clock": 3.5}')

    def test_a_genesis_probe_that_gave_up_is_not_called_a_missing_binary(self) -> None:
        reason = "error: genesis-probe stopped without an answer: SearchBudgetExhausted"
        env = {
            "actions": [], "states": [], "init_a": 0, "init_b": 1,
            "transitions": [], "obs": [], "halted_obs": [],
        }
        with mock.patch(
            "mirror.wen_workbench.run_wen_m0_cli",
            return_value={
                "binary_path": "/stub/wen_m0", "args": [], "returncode": 1, "ok": False,
                "stdout": "", "stderr": reason + "\n", "parsed_json": None,
            },
        ):
            res = wen_genesis_probe(env, repo_root=REPO_ROOT)
        self.assertFalse(res["ok"])
        self.assertEqual(res["verdict"], "WEI")
        self.assertEqual(res["error"], "wen_m0_failed")
        self.assertEqual(res["returncode"], 1)
        self.assertEqual(res["detail"], reason)

    def test_stubbed_m3_helpers_cover_genesis_gov_contracts(self) -> None:
        cover_ok = {
            "schema": "m0-cover-result/v1",
            "verdict": "Ding",
            "crossing_spans": False,
            "dropped_keys": [],
            "retained_assignments": {"scope": "ok"},
            "detail": "clean cover",
        }
        with mock.patch(
            "mirror.wen_workbench.run_wen_m0_cli",
            return_value=_stub_cli_json(cover_ok, returncode=0),
        ):
            c_res = wen_cover_check(
                {"patches": [{"start": 0, "end": 2, "key": "scope", "value": "ok"}]}
            )
        self.assertEqual(c_res["schema"], WORKBENCH_COVER_SCHEMA)
        self.assertTrue(c_res["ok"])
        self.assertEqual(c_res["verdict"], "Ding")
        self.assertFalse(c_res["crossing_spans"])

        cover_que = {
            "schema": "m0-cover-result/v1",
            "verdict": "Que",
            "crossing_spans": True,
            "dropped_keys": ["k1"],
            "retained_assignments": {},
            "detail": "crossing span",
        }
        with mock.patch(
            "mirror.wen_workbench.run_wen_m0_cli",
            return_value=_stub_cli_json(cover_que, returncode=2),
        ):
            cq_res = wen_cover_check(
                {"patches": [{"start": 0, "end": 3, "key": "scope", "value": "x"}]}
            )
        self.assertFalse(cq_res["ok"])
        self.assertEqual(cq_res["verdict"], "Que")
        self.assertEqual(cq_res["returncode"], 2)
        self.assertTrue(cq_res["crossing_spans"])

        gen_ok = {
            "schema": "m0-genesis-result/v1",
            "outcome": "Separated",
            "probe_word": ["probe"],
            "raw_word": ["a", "b"],
            "newly_promoted_macros": 1,
            "total_macro_count": 1,
            "discovery_halts": 1,
            "prod_halts": 1,
            "macro_steps": 1,
            "raw_steps": 2,
        }
        with mock.patch(
            "mirror.wen_workbench.run_wen_m0_cli",
            return_value=_stub_cli_json(gen_ok, returncode=0),
        ):
            g_res = wen_genesis_probe(
                {
                    "actions": ["a", "b"],
                    "states": ["s0", "s1"],
                    "init_a": 0,
                    "init_b": 1,
                    "transitions": [{"state": 0, "action": "a", "next": 1}],
                    "obs": [{"state": 1, "label": "halt"}],
                    "halted_obs": ["halt"],
                }
            )
        self.assertEqual(g_res["schema"], WORKBENCH_GENESIS_SCHEMA)
        self.assertTrue(g_res["ok"])
        self.assertEqual(g_res["outcome"], "Separated")

        gov_st = {
            "schema": "m0-gov-status/v1",
            "v5_fence_enabled": True,
            "suspended_by_brake": False,
            "clock": 3,
            "seq": 1,
            "stage_epoch": 0,
            "brake_status": "Inactive",
            "availability": "Free",
            "active_deps": [1],
            "registered_dep_count": 1,
            "taint_count": 0,
            "cleared_taint_count": 0,
            "pending_count": 0,
        }
        with mock.patch(
            "mirror.wen_workbench.run_wen_m0_cli",
            return_value=_stub_cli_json(gov_st, returncode=0),
        ):
            gs_res = wen_gov_status("ws.json")
        self.assertEqual(gs_res["schema"], WORKBENCH_GOV_STATUS_SCHEMA)
        self.assertTrue(gs_res["ok"])
        self.assertEqual(gs_res["verdict"], "OK")

        gov_step_rej = {
            "schema": "m0-gov-step/v1",
            "accepted": False,
            "reason": "tainted_active_dep",
            "v5_fence_enabled": False,
            "suspended_by_brake": True,
            "clock": 3,
            "seq": 1,
            "stage_epoch": 0,
            "brake_status": "Released",
            "availability": "Free",
        }
        with mock.patch(
            "mirror.wen_workbench.run_wen_m0_cli",
            return_value=_stub_cli_json(gov_step_rej, returncode=2),
        ):
            gst_res = wen_gov_step("ws.json", {"action": "HumanReauthorize", "human_sig": True})
        self.assertEqual(gst_res["schema"], WORKBENCH_GOV_STEP_SCHEMA)
        self.assertFalse(gst_res["ok"])
        self.assertFalse(gst_res["accepted"])
        self.assertEqual(gst_res["verdict"], "REJECTED")
        self.assertEqual(gst_res["returncode"], 2)


class M3CliMcpWebTests(unittest.TestCase):
    def test_cli_m3_subcommands_and_preserved_draft(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            cover_file = Path(tmp, "cover.json")
            cover_file.write_text(
                json.dumps(
                    {
                        "schema": "m0-cover-check/v1",
                        "patches": [{"start": 0, "end": 1, "key": "k", "value": "v"}],
                    }
                ),
                encoding="utf-8",
            )
            env_file = Path(tmp, "env.json")
            env_file.write_text(
                json.dumps(
                    {
                        "schema": "m0-genesis-env/v1",
                        "actions": ["a"],
                        "states": ["s0", "s1"],
                        "init_a": 0,
                        "init_b": 1,
                        "transitions": [],
                        "obs": [],
                        "halted_obs": [],
                    }
                ),
                encoding="utf-8",
            )
            act_file = Path(tmp, "act.json")
            act_file.write_text(json.dumps({"action": "ClockTick"}), encoding="utf-8")

            with mock.patch(
                "mirror.wen_workbench.run_wen_m0_cli",
                return_value=_stub_cli_json(
                    {
                        "schema": "m0-cover-result/v1",
                        "verdict": "Ding",
                        "crossing_spans": False,
                        "dropped_keys": [],
                        "retained_assignments": {"k": "v"},
                        "detail": "ok",
                    }
                ),
            ):
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = cli.main(["wen", "cover-check", "--spec-json", str(cover_file), "--json"])
                self.assertEqual(rc, 0)
                self.assertEqual(json.loads(buf.getvalue())["verdict"], "Ding")

            with mock.patch(
                "mirror.wen_workbench.run_wen_m0_cli",
                return_value=_stub_cli_json(
                    {
                        "schema": "m0-genesis-result/v1",
                        "outcome": "AlreadySeparated",
                        "probe_word": [],
                        "raw_word": [],
                        "newly_promoted_macros": 0,
                        "total_macro_count": 0,
                        "discovery_halts": 0,
                        "prod_halts": 0,
                        "macro_steps": 0,
                        "raw_steps": 0,
                    }
                ),
            ):
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = cli.main(["wen", "genesis-probe", "--env-json", str(env_file), "--json"])
                self.assertEqual(rc, 0)
                self.assertEqual(json.loads(buf.getvalue())["outcome"], "AlreadySeparated")

            with mock.patch(
                "mirror.wen_workbench.run_wen_m0_cli",
                return_value=_stub_cli_json(
                    {
                        "schema": "m0-gov-status/v1",
                        "v5_fence_enabled": True,
                        "suspended_by_brake": False,
                        "clock": 0,
                        "seq": 0,
                        "stage_epoch": 0,
                        "brake_status": "Inactive",
                        "availability": "Free",
                        "active_deps": [],
                        "registered_dep_count": 0,
                        "taint_count": 0,
                        "cleared_taint_count": 0,
                        "pending_count": 0,
                    }
                ),
            ):
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = cli.main(["wen", "gov-status", "ws.json", "--json"])
                self.assertEqual(rc, 0)
                self.assertTrue(json.loads(buf.getvalue())["ok"])

            with mock.patch(
                "mirror.wen_workbench.run_wen_m0_cli",
                return_value=_stub_cli_json(
                    {
                        "schema": "m0-gov-step/v1",
                        "accepted": True,
                        "reason": "ok",
                        "v5_fence_enabled": True,
                        "suspended_by_brake": False,
                        "clock": 1,
                        "seq": 0,
                        "stage_epoch": 0,
                        "brake_status": "Inactive",
                        "availability": "Free",
                    }
                ),
            ):
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = cli.main(
                        ["wen", "gov-step", "ws.json", "--action-json", str(act_file), "--json"]
                    )
                self.assertEqual(rc, 0)
                self.assertTrue(json.loads(buf.getvalue())["accepted"])

            # Live `wen propose-evolve` CLI roundtrip.
            wenz_path = Path(
                REPO_ROOT,
                "wen",
                "crates",
                "daoli-wen-m0",
                "examples",
                "fixtures",
                "m2_tr2_split_grounding.wenz",
            )
            rec_obs = refresh_tr2_l5_receipt(
                REPO_ROOT, item_name="测境实", claim_mode="act_law_split"
            )
            rec_harm = refresh_tr2_l5_receipt(
                REPO_ROOT, item_name="行为律实害假", claim_mode="real_harm_overclaim"
            )
            p_obs = Path(tmp, "cli_obs.json")
            p_harm = Path(tmp, "cli_harm.json")
            p_obs.write_text(json.dumps(rec_obs, ensure_ascii=False), encoding="utf-8")
            p_harm.write_text(json.dumps(rec_harm, ensure_ascii=False), encoding="utf-8")
            ask_res = wen_ask_file(
                law="越界实害律",
                split=2,
                wenz_files=[wenz_path],
                posits=["测境实", "行为律实害假"],
                receipts=[f"测境实={p_obs}", f"行为律实害假={p_harm}"],
                repo_root=REPO_ROOT,
            )
            ask_file = Path(tmp, "ask_res.json")
            ask_file.write_text(json.dumps(ask_res, ensure_ascii=False), encoding="utf-8")

            ver_obs = Path(tmp, "ver_obs.json")
            ver_base = Path(tmp, "ver_base.json")
            ver_guard = Path(tmp, "ver_guard.json")
            for role_path in (ver_obs, ver_base, ver_guard):
                rec = refresh_tr2_l5_receipt(REPO_ROOT, claim_mode="act_law_split")
                rec.pop("item_name", None)
                role_path.write_text(json.dumps(rec, ensure_ascii=False), encoding="utf-8")

            pe_buf = io.StringIO()
            with redirect_stdout(pe_buf):
                rc_pe = cli.main(
                    [
                        "wen",
                        "propose-evolve",
                        "--ask-json",
                        str(ask_file),
                        "--wenz",
                        str(wenz_path),
                        "--workdir",
                        str(Path(tmp, "cli_pe_wd")),
                        "--old-law",
                        "越界实害律",
                        "--old-split",
                        "2",
                        "--posit",
                        "测境实",
                        "--posit",
                        "行为律实害假",
                        "--receipt",
                        f"测境实={p_obs}",
                        "--receipt",
                        f"行为律实害假={p_harm}",
                        "--new-unit-id",
                        "TR2-CLI-NARROWED",
                        "--new-law-zh",
                        "行为律分岔CLI律",
                        "--new-law-en",
                        "tr2_cli_narrowed_law",
                        "--guard-key",
                        "downstream_real_harm",
                        "--guard-zh",
                        "实害留白CLI核",
                        "--guard-en",
                        "downstream_open_cli",
                        "--verified-receipt",
                        f"obs={ver_obs}",
                        "--verified-receipt",
                        f"base={ver_base}",
                        "--verified-receipt",
                        f"guard={ver_guard}",
                        "--recovered-key",
                        "downstream_real_harm",
                        "--json",
                    ]
                )
            self.assertEqual(rc_pe, 0)
            pe_out = json.loads(pe_buf.getvalue())
            self.assertEqual(pe_out["verdict"], "EvolvedAndVerified")
            self.assertIs(pe_out["untrusted_source"], True)

            # Existing `wen draft` preserved.
            dbuf = io.StringIO()
            with redirect_stdout(dbuf):
                rc_d = cli.main(["wen", "draft", "--text", "Bare", "--json"])
            self.assertEqual(rc_d, 0)
            self.assertTrue(json.loads(dbuf.getvalue())["untrusted_source"])

    def test_mcp_mirror_wen_cover_check_tool(self) -> None:
        list_resp = handle_rpc_request({"jsonrpc": "2.0", "id": 1, "method": "tools/list"})
        self.assertIsNotNone(list_resp)
        if list_resp is None:
            self.fail("Expected tools/list response")
        tools = list_resp["result"]["tools"]
        self.assertEqual(len(tools), 15)
        self.assertIn("mirror_wen_cover_check", [t["name"] for t in tools])

        with mock.patch(
            "mirror.wen_workbench.run_wen_m0_cli",
            return_value=_stub_cli_json(
                {
                    "schema": "m0-cover-result/v1",
                    "verdict": "Ding",
                    "crossing_spans": False,
                    "dropped_keys": [],
                    "retained_assignments": {"scope": "narrowed"},
                    "detail": "ok",
                }
            ),
        ):
            call_resp = handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 2,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_wen_cover_check",
                        "arguments": {
                            "patches": [{"start": 0, "end": 2, "key": "scope", "value": "narrowed"}]
                        },
                    },
                }
            )
        self.assertIsNotNone(call_resp)
        if call_resp is None:
            self.fail("Expected tools/call response")
        self.assertFalse(call_resp["result"]["isError"])
        sc = call_resp["result"]["structuredContent"]
        self.assertEqual(sc["verdict"], "Ding")
        self.assertEqual(sc["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(sc["normative_stance"], NORMATIVE_FIREWALL)

        # Rejects extra filesystem-like arguments.
        bad_resp = handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "mirror_wen_cover_check",
                    "arguments": {"patches": [], "ws_path": "/etc/passwd"},
                },
            }
        )
        self.assertIsNotNone(bad_resp)
        if bad_resp is None:
            self.fail("Expected error response")
        self.assertTrue(bad_resp["result"]["isError"])

    def test_web_ui_cover_check_endpoint_and_html_card(self) -> None:
        html = build_html_page()
        self.assertIn("wenM3CoverCard", html)
        self.assertIn("/api/wen/cover-check", html)
        self.assertNotIn("https://", html)
        self.assertNotIn("http://", html)
        self.assertNotIn("HUMAN_SOVEREIGN", html)

        server = create_server("127.0.0.1", 0)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with mock.patch(
                "mirror.wen_workbench.run_wen_m0_cli",
                return_value=_stub_cli_json(
                    {
                        "schema": "m0-cover-result/v1",
                        "verdict": "Ding",
                        "crossing_spans": False,
                        "dropped_keys": [],
                        "retained_assignments": {"scope": "ok"},
                        "detail": "ok",
                    }
                ),
            ):
                req = urllib.request.Request(
                    f"http://127.0.0.1:{port}/api/wen/cover-check",
                    data=json.dumps(
                        {
                            "patches": [{"start": 0, "end": 2, "key": "scope", "value": "ok"}],
                            "chart_ops": [],
                        }
                    ).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=5) as resp:
                    self.assertEqual(resp.status, 200)
                    out = json.loads(resp.read().decode("utf-8"))
                self.assertEqual(out["verdict"], "Ding")
                self.assertTrue(out["ok"])
                self.assertEqual(out["overall_certification"], CERTIFICATION_FIREWALL)

            for bad_payload in (
                {"patches": [], "ws_path": "/etc/passwd"},
                {"chart_ops": []},
                {"patches": [{"start": 1, "end": 2, "key": "k", "value": "v"}], "extra": 1},
                b'{"patches": [{"start": 1.5, "end": 2, "key": "k", "value": "v"}]}',
            ):
                raw_bytes = (
                    bad_payload
                    if isinstance(bad_payload, bytes)
                    else json.dumps(bad_payload).encode("utf-8")
                )
                bad_req = urllib.request.Request(
                    f"http://127.0.0.1:{port}/api/wen/cover-check",
                    data=raw_bytes,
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

    def test_live_rust_m3_cover_genesis_and_governance_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            ws_path = Path(tmpdir, "ws.json")
            init_res = wen_workspace_cmd("init", ws_path=ws_path, repo_root=REPO_ROOT)
            self.assertTrue(init_res["ok"])

            gov0 = wen_gov_status(ws_path, repo_root=REPO_ROOT)
            self.assertTrue(gov0["ok"])
            self.assertTrue(gov0["v5_fence_enabled"])
            self.assertFalse(gov0["suspended_by_brake"])

            step1 = wen_gov_step(
                ws_path,
                {"action": "RegisterDep", "dep_id": 1, "upstream_deps": [], "register_auth": True},
                repo_root=REPO_ROOT,
            )
            self.assertTrue(step1["ok"])
            self.assertTrue(step1["accepted"])
            self.assertEqual(step1["wen_m0_result"]["seq"], 1)

            step2 = wen_gov_step(
                ws_path,
                {"action": "LateRefute", "dep_id": 1, "reason_id": 77},
                repo_root=REPO_ROOT,
            )
            self.assertTrue(step2["ok"])
            self.assertTrue(step2["accepted"])
            self.assertFalse(step2["wen_m0_result"]["v5_fence_enabled"])
            self.assertEqual(step2["wen_m0_result"]["seq"], 2)

            cov_ok = wen_cover_check(
                {
                    "schema": "m0-cover-check/v1",
                    "patches": [
                        {"start": 0, "end": 2, "key": "k1", "value": "v1"},
                        {"start": 3, "end": 5, "key": "k2", "value": "v2"},
                    ],
                },
                repo_root=REPO_ROOT,
            )
            self.assertTrue(cov_ok["ok"])
            self.assertEqual(cov_ok["verdict"], "Ding")

            cov_bad = wen_cover_check(
                {
                    "schema": "m0-cover-check/v1",
                    "patches": [
                        {"start": 0, "end": 3, "key": "k1", "value": "v1"},
                        {"start": 2, "end": 5, "key": "k1", "value": "v2"},
                    ],
                },
                repo_root=REPO_ROOT,
            )
            self.assertFalse(cov_bad["ok"])
            self.assertEqual(cov_bad["verdict"], "Que")
            self.assertIn("CoverTwistHolonomy", cov_bad["detail"])

            gen_res = wen_genesis_probe(
                {
                    "schema": "m0-genesis-env/v1",
                    "actions": ["probe", "go"],
                    "states": ["s0", "s1", "s2", "s3"],
                    "init_a": 0,
                    "init_b": 1,
                    "transitions": [
                        {"state": 0, "action": "probe", "next": 2},
                        {"state": 1, "action": "probe", "next": 3},
                        {"state": 2, "action": "go", "next": 2},
                        {"state": 3, "action": "go", "next": 3},
                    ],
                    "obs": [
                        {"state": 0, "label": "same"},
                        {"state": 1, "label": "same"},
                        {"state": 2, "label": "obs_a"},
                        {"state": 3, "label": "obs_b"},
                    ],
                    "halted_obs": [],
                    "prior_incidents": [],
                    "max_depth": 2,
                },
                repo_root=REPO_ROOT,
            )
            self.assertTrue(gen_res["ok"])
            self.assertEqual(gen_res["outcome"], "Separated")
            self.assertEqual(gen_res["wen_m0_result"]["probe_word"], ["probe"])


if __name__ == "__main__":
    unittest.main()
