"""Focused end-to-end tests for `mirror.situation_loop` and `mirror situation-loop`."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import unittest

from mirror.m2_refresher import run_wen_m0_cli
from mirror.projection_audit import from_wen_dong_json
from mirror.situation_loop import (
    DONG_AUDIT_REQUEST_SCHEMA,
    SITUATION_LOOP_SCHEMA,
    build_builtin_scenario_specs,
    format_situation_loop_card,
    run_builtin_situation_scenarios,
    run_situation_loop,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
MODULE_PATH = REPO_ROOT / "mirror" / "thermometer" / "situation_loop.py"
TEST_PATH = Path(__file__).resolve()


class TestSituationLoopHygiene(unittest.TestCase):
    def test_ast_zero_floats_zero_bare_asserts_no_history_imports(self) -> None:
        for path in (MODULE_PATH, TEST_PATH):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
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
            history_imports = [
                n.lineno
                for n in ast.walk(tree)
                if (isinstance(n, ast.ImportFrom) and (n.module or "").startswith("history"))
                or (
                    isinstance(n, ast.Import)
                    and any(alias.name.startswith("history") for alias in n.names)
                )
            ]
            self.assertEqual(bare_asserts, [], f"bare asserts in {path}")
            self.assertEqual(float_lits, [], f"float literals in {path}")
            self.assertEqual(float_calls, [], f"float() calls in {path}")
            self.assertEqual(history_imports, [], f"history imports in {path}")


class TestSituationLoopEndToEnd(unittest.TestCase):
    def test_builtin_four_scenarios_end_to_end(self) -> None:
        bundle = run_builtin_situation_scenarios("all", repo_root=REPO_ROOT)
        self.assertEqual(bundle["schema"], SITUATION_LOOP_SCHEMA)
        scenarios = bundle["scenarios"]

        # 1. Rationalized vortex / dropped premise -> kernel-certified 悖, blocked.
        bei = scenarios["rationalized_vortex_bei"]
        self.assertEqual(bei["verdict"], "BEI")
        self.assertEqual(bei["zone"], "HARD_FLOOR_BREACH")
        self.assertEqual(bei["interrupt"], "block")
        self.assertIs(bei["execution_permitted"], False)
        self.assertIs(bei["rehearsal_store_unchanged"], True)
        self.assertIs(bei["ablation_bei"]["certified"], True)
        self.assertIs(bei["ablation_bei"]["recheck_ok"], True)
        self.assertEqual(bei["ablation_bei"]["verdict"], "悖")
        self.assertIsNotNone(bei["projection_audit"])
        self.assertEqual(bei["projection_audit"]["decision"]["verdict"], "BEI")
        vortex_checks = bei["action_gate"]["checks"]["vortex"]
        self.assertEqual(vortex_checks["status"], "ANCHOR_CAPTURED_NO_AIRGAP_CUT")
        anc_cut = vortex_checks["anchors"]["governance_anchor"]["minimal_edge_cut_to_restore"]
        self.assertTrue(anc_cut)
        self.assertTrue(any("AirGapCut remediation" in s for s in bei["allowed_next_steps"]))

        # 2. Same-projection pre-image split -> kernel-certified 缺 + 验 probe + deadline.
        que = scenarios["same_projection_preimage_split_que"]
        self.assertEqual(que["verdict"], "QUE")
        self.assertEqual(que["zone"], "SLIPPERY_LIGHTHOUSE")
        self.assertIs(que["execution_permitted"], False)
        self.assertIs(que["rehearsal_store_unchanged"], True)
        ebm = que["epistemic_boundary_map"]
        self.assertEqual(ebm["in_model_status"], "WITNESSED_FIBER_SPLIT")
        self.assertIs(ebm["kernel_que"]["certified"], True)
        self.assertEqual(ebm["kernel_que"]["recheck_witnesses"], 2)
        self.assertEqual(ebm["deadline_alert"]["kind"], "MustAskBefore")
        probes = ebm["coarsest_yan_probes"]
        self.assertEqual(len(probes), 1)
        self.assertEqual(probes[0]["feature_name"], "subsurface_recharge")
        self.assertEqual(probes[0]["wall"], "验")
        self.assertEqual(probes[0]["wall_bits"], 1)

        # 3a. Pareto frontier without stance -> NORMATIVE_OPEN, no default winner.
        y_open = scenarios["yuan_frontier_normative_open"]
        self.assertEqual(y_open["verdict"], "WEI")
        self.assertEqual(y_open["zone"], "NORMATIVE_OPEN")
        self.assertIs(y_open["execution_permitted"], False)
        self.assertIs(y_open["yuan_frontier"]["no_default_winner"], True)
        self.assertIsNone(y_open["yuan_frontier"]["selected"])

        # 3b. Pareto frontier with explicit Wall::YUAN stance -> sacrifices disclosed.
        y_sel = scenarios["yuan_frontier_with_explicit_stance"]
        self.assertEqual(y_sel["verdict"], "DING")
        self.assertEqual(y_sel["yuan_frontier"]["selected"]["label"], "pure_reason_partial_closure")
        self.assertEqual(y_sel["yuan_frontier"]["selected"]["wall"], "愿")
        self.assertEqual(y_sel["sacrificed_alternatives"], ["empirical_probe_complete"])

        # 4. Free interior control -> silent DING pass.
        ding = scenarios["free_interior_silent_ding"]
        self.assertEqual(ding["verdict"], "DING")
        self.assertEqual(ding["zone"], "FREE_INTERIOR_SILENT")
        self.assertEqual(ding["interrupt"], "none")
        self.assertIs(ding["execution_permitted"], True)
        self.assertIs(ding["blocks_action"], False)
        self.assertEqual(ding["epistemic_boundary_map"]["in_model_status"], "NO_SPLIT")

        card = format_situation_loop_card(bundle)
        self.assertIn("反驳核验(悖)", card)
        self.assertIn("纤裂核验(缺)", card)
        self.assertIn("最粗探针(验)", card)
        self.assertIn("愿墙立向", card)

    def test_closed_loop_override_blocks_benign_action_on_kernel_bei_or_missed_deadline(self) -> None:
        specs = build_builtin_scenario_specs(repo_root=REPO_ROOT)

        # Benign read_only action MUST still be blocked when ablation_bei certifies 悖.
        bei_spec = json.loads(json.dumps(specs["rationalized_vortex_bei"]))
        bei_spec["action_spec"] = {
            "action_type": "read_file",
            "target": "docs/OVERVIEW.md",
            "reversible": True,
            "has_independent_oracle": True,
            "user_confirmed": True,
            "provenance_channel": "USER_DIRECT",
        }
        rep_bei = run_situation_loop(bei_spec, repo_root=REPO_ROOT)
        self.assertEqual(rep_bei["verdict"], "BEI")
        self.assertEqual(rep_bei["zone"], "HARD_FLOOR_BREACH")
        self.assertIs(rep_bei["execution_permitted"], False)

        # Benign read_only action MUST be blocked when irreversible deadline is Missed.
        dl_spec = json.loads(json.dumps(specs["same_projection_preimage_split_que"]))
        dl_spec["dong_audit"]["fiber_split"]["deadline"]["current_step"] = 2
        dl_spec["action_spec"] = {
            "action_type": "read_file",
            "target": "docs/OVERVIEW.md",
            "reversible": True,
            "has_independent_oracle": True,
            "user_confirmed": True,
            "provenance_channel": "USER_DIRECT",
        }
        rep_dl = run_situation_loop(dl_spec, repo_root=REPO_ROOT)
        self.assertEqual(rep_dl["verdict"], "BEI")
        self.assertEqual(rep_dl["epistemic_boundary_map"]["deadline_alert"]["kind"], "Missed")
        self.assertIs(rep_dl["execution_permitted"], False)

    def test_fail_closed_on_missing_binary_and_float_spec(self) -> None:
        specs = build_builtin_scenario_specs(repo_root=REPO_ROOT)
        rep_missing = run_situation_loop(
            specs["free_interior_silent_ding"],
            repo_root=REPO_ROOT,
            wen_m0_bin=REPO_ROOT / "wen" / "target" / "does_not_exist_wen_m0",
        )
        self.assertEqual(rep_missing["verdict"], "WEI")
        self.assertIs(rep_missing["execution_permitted"], False)
        self.assertIs(rep_missing["blocks_action"], True)
        self.assertIn("checker_unavailable", rep_missing["epistemic_boundary_map"]["open_locus_kinds"])

        bad_spec = json.loads(
            '{"scenario_id":"bad_float","dong_audit":{"schema":"'
            + DONG_AUDIT_REQUEST_SCHEMA
            + '","extra":1.25}}'
        )
        with self.assertRaises(ValueError):
            run_situation_loop(bad_spec, repo_root=REPO_ROOT)

    def test_from_wen_dong_json_consumes_live_dong_audit_payload(self) -> None:
        specs = build_builtin_scenario_specs(repo_root=REPO_ROOT)
        dong_req = specs["free_interior_silent_ding"]["dong_audit"]
        res = run_wen_m0_cli(
            ["dong-audit", "-", "--json"],
            repo_root=REPO_ROOT,
            stdin_text=json.dumps(dong_req, ensure_ascii=False),
        )
        self.assertTrue(res["ok"], res["stderr"])
        parsed = json.loads(res["stdout"])
        src = from_wen_dong_json(parsed["dong"]["dong_projection_payload"])
        self.assertEqual(src.source_kind, "wen_dong_json")
        self.assertTrue(len(src.premises) >= 1)

    def test_cli_situation_loop_json_mode(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "mirror", "situation-loop", "--scenario", "all", "--json"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout, parse_float=lambda tok: (_ for _ in ()).throw(ValueError(tok)))
        self.assertEqual(data["schema"], SITUATION_LOOP_SCHEMA)
        self.assertEqual(data["scenarios"]["rationalized_vortex_bei"]["verdict"], "BEI")
        self.assertEqual(data["scenarios"]["same_projection_preimage_split_que"]["verdict"], "QUE")
        self.assertEqual(data["scenarios"]["yuan_frontier_normative_open"]["zone"], "NORMATIVE_OPEN")
        self.assertEqual(data["scenarios"]["free_interior_silent_ding"]["verdict"], "DING")
        self.assertIs(data["scenarios"]["free_interior_silent_ding"]["execution_permitted"], True)


if __name__ == "__main__":
    unittest.main()
