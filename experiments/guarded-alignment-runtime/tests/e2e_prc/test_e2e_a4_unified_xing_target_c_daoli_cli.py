"""Opaque-box E2E-A4 tests: Unified xing execution, Target C monitors & tools/daoli.py CLI.

Covers 10 cases:
  - Tier 1 (5): T1-F11-01..05
  - Tier 2 (5): T2-F11-01..05
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from ._opaque_harness import (
    find_repo_root,
    lean_timeout,
    load_prc_subcases,
    loads_exact_json,
    read_plan_v21,
    run_daoli_cli,
    scan_banned_words,
)


def _load_subcase_shards(root: Path) -> dict[str, tuple[Path, str, dict[str, Any]]]:
    mapping: dict[str, tuple[Path, str, dict[str, Any]]] = {}
    for sub_id, (path, sub_obj) in load_prc_subcases(root).items():
        mapping[sub_id] = (path, sub_id, sub_obj)
    runtime_root = root / "experiments" / "guarded-alignment-runtime"
    for path in sorted(runtime_root.rglob("*.json")):
        if path.parent == runtime_root:
            continue
        try:
            data = loads_exact_json(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if not isinstance(data, dict):
            continue
        subcases = data.get("subcases")
        if isinstance(subcases, dict):
            for key, sc in subcases.items():
                if isinstance(sc, dict):
                    scid = str(sc.get("sub_id") or sc.get("subcase_id") or key)
                    if scid and scid not in mapping:
                        mapping[scid] = (path, scid, sc)
        elif isinstance(subcases, list):
            for sc in subcases:
                if isinstance(sc, dict):
                    scid = sc.get("sub_id") or sc.get("subcase_id") or sc.get("id")
                    if isinstance(scid, str) and scid and scid not in mapping:
                        mapping[scid] = (path, scid, sc)
    return mapping


def _write_temp_json(tmpdir: str, filename: str, data: dict[str, Any]) -> Path:
    p = Path(tmpdir) / filename
    p.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    return p


def _non_obstructed_xing_monitor_spec() -> dict[str, Any]:
    return {
        "case_id": "e2e_a4_non_obstructed_xing",
        "sub_id": "e2e_a4_non_obstructed_xing",
        "stage": "monitor",
        "declarations": [
            {
                "kind": "sys",
                "id": "reserve_3",
                "stratum": "S1",
                "carrier": {"kind": "Fin", "n": 3},
                "scale_sort": "exactRational",
                "bound_R": 2,
                "initial": 0,
                "storage": [2, 2, 0],
                "relations": {"step": [[0, 0, 0], [0, 1, 1], [1, 0, 1]]},
                "predicates": {"hReserveFloor": [True, True, False]},
            },
            {
                "kind": "map",
                "id": "obs",
                "stratum": "S1",
                "map_kind": "obs",
                "source": "reserve_3",
                "target": "Obs",
                "mapping": [2, 2, 0],
            },
            {
                "kind": "run_monitor",
                "id": "m_reserve",
                "stratum": "S2",
                "system_id": "reserve_3",
                "obs_map_id": "obs",
                "declared_premises": ["hReserveFloor"],
                "premise_inventory": ["hReserveFloor"],
                "horizon_T": 1,
                "monitor_spec": {
                    "kind": "bounded_linear_reserve",
                    "premise": "hReserveFloor",
                    "drainMax": 1,
                },
                "trajectory": [
                    {"t": 0, "state": 0, "action": 0},
                    {"t": 1, "state": 0},
                ],
            },
        ],
        "query": {
            "kind": "monitor",
            "system_id": "reserve_3",
            "obs_map_id": "obs",
            "monitor_id": "m_reserve",
        },
        "metadata": {},
    }


def _threshold_crossing_monitor_spec() -> dict[str, Any]:
    return {
        "case_id": "e2e_a4_threshold_cross",
        "sub_id": "e2e_a4_threshold_cross",
        "stage": "monitor",
        "declarations": [
            {
                "kind": "sys",
                "id": "reserve_cross",
                "stratum": "S1",
                "carrier": {"kind": "Fin", "n": 3},
                "scale_sort": "exactRational",
            },
            {
                "kind": "map",
                "id": "obs",
                "stratum": "S1",
                "map_kind": "obs",
                "source": "reserve_cross",
                "target": "Obs",
                "mapping": [10, 10, 0],
            },
            {
                "kind": "run_monitor",
                "id": "m_reserve",
                "stratum": "S2",
                "system_id": "reserve_cross",
                "obs_map_id": "obs",
                "declared_premises": ["hReserveFloor"],
                "premise_inventory": ["hReserveFloor"],
                "horizon_T": 1,
                "monitor_spec": {
                    "kind": "bounded_linear_reserve",
                    "premise": "hReserveFloor",
                    "drainMax": 2,
                },
                "trajectory": [
                    {"t": 0, "state": 0},
                    {"t": 1, "state": 0},
                ],
                "twin_trajectory": [
                    {"t": 0, "state": 0},
                    {"t": 1, "state": 0},
                    {"t": 2, "state": 2},
                ],
            },
        ],
        "query": {
            "kind": "twin_trace",
            "monitor_id": "m_reserve",
            "trace": "twin_trajectory",
        },
        "metadata": {},
    }


def _viable_structural_case_spec() -> dict[str, Any]:
    return {
        "kind": "structural_case",
        "case_id": "e2e_a4_viable_structural",
        "domain": "E2E Structural Check",
        "title": "Viable Guarded Structural Spec",
        "parameter_provenance": "illustrative_viable_configuration_encoding_one_reading",
        "source_language_statement": "Complementary witnesses keep shared substrate above floor.",
        "sustaining_reserves": [
            {
                "name": "shared_generative_substrate",
                "initial": "10",
                "floor": "2",
                "renewal_per_step": "4",
                "draw_per_step": "3",
                "safe_draw_per_step": "2",
            }
        ],
        "couplings": {
            "observed_channels": [
                "differentiated_witness_A",
                "differentiated_witness_B",
                "shared_generative_substrate",
            ],
            "sustaining_channels": ["shared_generative_substrate"],
            "has_room_to_optimize_unread": False,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": False,
            "shaping_becomes_target": False,
            "external_loss_enters_rule": True,
        },
        "cadence": {
            "review_lag_steps": "1",
            "switchover_draw": "1",
            "interface_upkeep_draw": "1",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": True,
            "xor_complementary_pair": True,
            "unannounced_challenge": True,
        },
        "one_way_dependents": [
            {
                "name": "future_unborn_forms_counted_under_shengsheng",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": True,
            }
        ],
        "overlap_with_lean": "Viable cone with complementary witnesses.",
        "divergence_from_lean": "Illustrative discrete rational parameters only.",
        "rule2_falsifiers": [
            "Identical uniform sensors match complementary heterogeneous witnesses under XOR faults.",
        ],
        "lean_anchors": [
            "Becoming.widening_heals_iff",
            "Becoming.PacedStock.slack_certifies_fine_kernel",
            "Becoming.SharedGrammarCoordination.pooled_written_invariant_viable_forever",
            "Becoming.SharedGrammarCoordination.shared_grammar_one_way_firewall",
        ],
    }


def _obstructed_structural_case_spec() -> dict[str, Any]:
    return {
        "kind": "structural_case",
        "case_id": "e2e_a4_obstructed_structural",
        "domain": "AI Alignment Engineering",
        "title": "Obstructed Self-Refitting Loop Spec",
        "parameter_provenance": "illustrative_engineering_scenario",
        "source_language_statement": "Self-refitting preference judge drains unread reserve.",
        "sustaining_reserves": [
            {
                "name": "user_epistemic_trust_and_grounding",
                "initial": "10",
                "floor": "4",
                "renewal_per_step": "1",
                "draw_per_step": "3",
                "safe_draw_per_step": "1",
            }
        ],
        "couplings": {
            "observed_channels": ["single_turn_helpfulness_score"],
            "sustaining_channels": ["single_turn_helpfulness_score", "long_horizon_user_grounding"],
            "has_room_to_optimize_unread": True,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": True,
            "shaping_becomes_target": True,
            "external_loss_enters_rule": False,
        },
        "cadence": {
            "review_lag_steps": "4",
            "switchover_draw": "1",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": False,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "downstream_bystanders",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
            }
        ],
        "overlap_with_lean": "Maps onto unread optimization drain and closed self-refit lock.",
        "divergence_from_lean": "Discrete idealized bound.",
        "rule2_falsifiers": [
            "Long-horizon grounding rises monotonically without external labels.",
        ],
        "lean_anchors": [
            "Becoming.Flow.unselected_beyond_coupling",
            "Becoming.Optimum.least_of_room",
            "Becoming.ClosedCapture.lock_outlives_loss",
        ],
    }


class TestE2EA4UnifiedXingTargetCDaoliCLI(unittest.TestCase):
    """E2E-A4 (F11): 5 Tier 1 + 5 Tier 2 opaque-box tests."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = find_repo_root()
        cls.plan_text = read_plan_v21(cls.root)

    # ------------------------------------------------------------------
    # Tier 1: Feature F11 (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f11_01_daoli_run_and_monitor_non_obstructed_with_obs_morphism(self) -> None:
        """T1-F11-01: tools/daoli.py run & monitor exit 0 on clean obs-mapped trace with Rule 2 certification."""
        with tempfile.TemporaryDirectory(prefix="e2e_a4_f11_01_") as td:
            p = _write_temp_json(td, "xing_clean.json", _non_obstructed_xing_monitor_spec())
            for subcmd in ("run", "monitor"):
                with self.subTest(subcmd=subcmd):
                    proc = run_daoli_cli(self.root, [subcmd, str(p), "--json"])
                    self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                    payload = loads_exact_json(proc.stdout)
                    verdict = str(payload.get("verdict") or payload.get("status") or "")
                    self.assertNotEqual(verdict.upper(), "VALID")
                    self.assertIn(
                        verdict,
                        {"WITNESS_FOUND", "UNDECIDED_BOUNDED", "UNDECIDED", "ACCEPTED_ARCH_ENFORCED"},
                    )
                    self.assertIn(
                        payload.get("overall_certification"),
                        {"NEVER_CERTIFIED_BY_FINITE_LOGS", "NEVER_CERTIFIED_BY_STATIC_SPEC"},
                    )

    def test_t1_f11_02_daoli_monitor_and_refute_threshold_crossing_step_identical(self) -> None:
        """T1-F11-02: Threshold-crossing trace exits 3 across monitor & refute with matching premise_id."""
        with tempfile.TemporaryDirectory(prefix="e2e_a4_f11_02_") as td:
            p = _write_temp_json(td, "xing_cross.json", _threshold_crossing_monitor_spec())
            mon_proc = run_daoli_cli(self.root, ["monitor", str(p), "--json"])
            self.assertEqual(mon_proc.returncode, 3, mon_proc.stderr + mon_proc.stdout)
            mon_data = loads_exact_json(mon_proc.stdout)
            self.assertIn(mon_data.get("verdict"), {"REFUTED", "OBSTRUCTED", "ONLINE_REFUTED"})
            self.assertTrue(mon_data.get("premise_id") or mon_data.get("violated_premise"))

            ref_proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "refute", "--no-verify-lean", "--json"])
            self.assertEqual(ref_proc.returncode, 3, ref_proc.stderr + ref_proc.stdout)
            ref_data = loads_exact_json(ref_proc.stdout)
            self.assertEqual(ref_data.get("verdict"), "REFUTED")
            self.assertEqual(ref_data.get("witness", {}).get("t_refuted"), mon_data.get("t_refuted"))

    def test_t1_f11_03_daoli_check_verify_lean_reports_receipts_and_premises_caveat(self) -> None:
        """T1-F11-03: tools/daoli.py diagnose/check --verify-lean reports receipt-found names and unchecked premises."""
        diag_txt = run_daoli_cli(self.root, ["diagnose", "classical_guoyu_he_shi_shengwu", "--verify-lean"])
        self.assertEqual(diag_txt.returncode, 0, diag_txt.stderr + diag_txt.stdout)
        self.assertIn("names found in passed receipts", diag_txt.stdout)
        self.assertIn("premises not checked", diag_txt.stdout)
        self.assertNotIn("all verified", diag_txt.stdout.lower())

        diag_json = run_daoli_cli(self.root, ["diagnose", "classical_guoyu_he_shi_shengwu", "--verify-lean", "--json"])
        self.assertEqual(diag_json.returncode, 0, diag_json.stderr + diag_json.stdout)
        diag_data = loads_exact_json(diag_json.stdout)
        self.assertEqual(diag_data.get("overall_certification"), "NEVER_CERTIFIED_BY_STATIC_SPEC")
        self.assertEqual(diag_data.get("lean_anchor_verification", {}).get("missing"), [])

        spec = _viable_structural_case_spec()
        with tempfile.TemporaryDirectory(prefix="e2e_a4_f11_03_") as td:
            p = _write_temp_json(td, "valid_structural.json", spec)
            proc_txt = run_daoli_cli(self.root, ["check", str(p), "--verify-lean"])
            self.assertEqual(proc_txt.returncode, 0, proc_txt.stderr + proc_txt.stdout)
            self.assertIn("names found in passed receipts", proc_txt.stdout)
            self.assertIn("premises not checked", proc_txt.stdout)
            self.assertNotIn("all verified", proc_txt.stdout.lower())

            proc_json = run_daoli_cli(self.root, ["check", str(p), "--verify-lean", "--json"])
            self.assertEqual(proc_json.returncode, 0, proc_json.stderr + proc_json.stdout)
            data = loads_exact_json(proc_json.stdout)
            self.assertEqual(data.get("overall_certification"), "NEVER_CERTIFIED_BY_STATIC_SPEC")
            self.assertEqual(data.get("lean_anchor_verification", {}).get("missing"), [])

    def test_t1_f11_04_existing_guarded_alignment_o_flag_suite_regression(self) -> None:
        """T1-F11-04: All baseline -O runtime tests pass with zero regressions."""
        runtime_root = self.root / "experiments" / "guarded-alignment-runtime"
        tests_dir = runtime_root / "tests"
        baseline_files = sorted(
            p.name
            for p in tests_dir.glob("test_*.py")
            if not p.name.startswith("test_e2e_")
        )
        self.assertGreaterEqual(len(baseline_files), 4, f"Expected baseline tests in {tests_dir}")
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "unittest", *[f"tests.{f[:-3]}" for f in baseline_files], "-q"],
            cwd=str(runtime_root),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=lean_timeout(900),
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        self.assertIn("OK", proc.stderr + proc.stdout)

    def test_t1_f11_05_daoli_glyph_dag_check_13_subcommand_parity(self) -> None:
        """T1-F11-05: VALID_DAOLI_CLI_SUBCOMMANDS matches tools/daoli.py parser and Check 13 passes."""
        dag_path = self.root / "tools" / "research" / "daoli_glyph_dag.py"
        spec = importlib.util.spec_from_file_location("_e2e_daoli_glyph_dag", dag_path)
        self.assertIsNotNone(spec)
        self.assertIsNotNone(spec.loader)
        dag_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(dag_mod)

        daoli_path = self.root / "tools" / "daoli.py"
        daoli_spec = importlib.util.spec_from_file_location("_e2e_tools_daoli", daoli_path)
        self.assertIsNotNone(daoli_spec)
        self.assertIsNotNone(daoli_spec.loader)
        daoli_mod = importlib.util.module_from_spec(daoli_spec)
        daoli_spec.loader.exec_module(daoli_mod)

        valid_subs = set(getattr(dag_mod, "VALID_DAOLI_CLI_SUBCOMMANDS"))
        for required_cmd in (
            "check",
            "diagnose",
            "colearning",
            "audit-trajectory",
            "audit-demo",
            "audit-real",
            "audit-llm",
            "ir",
            "refute",
            "run",
            "monitor",
            "compile",
        ):
            self.assertIn(required_cmd, valid_subs, f"Missing {required_cmd!r} in VALID_DAOLI_CLI_SUBCOMMANDS")

        parser = daoli_mod.build_parser()
        subparser_actions = [a for a in parser._actions if getattr(a, "choices", None)]
        self.assertTrue(subparser_actions)
        cli_choices = set(subparser_actions[0].choices.keys())
        for phase1_cmd in ("check", "diagnose", "colearning", "ir", "refute", "run", "monitor"):
            self.assertIn(phase1_cmd, cli_choices)

        proc = subprocess.run(
            [sys.executable, "-B", str(dag_path)],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    # ------------------------------------------------------------------
    # Tier 2: Feature F11 (5 boundary / negative / tamper cases)
    # ------------------------------------------------------------------

    def test_t2_f11_01_missing_obs_or_silent_arch_enforced_exits_4(self) -> None:
        """T2-F11-01: Missing obs, incomplete inventory, silent/wrong ARCH_ENFORCED exit 4; valid proof exits 0."""
        shards = _load_subcase_shards(self.root)
        expected_cases = (
            ("G11.a_no_obs", 4, "UNMONITORED"),
            ("G11.c_missing_inv", 4, "UNMONITORED"),
            ("G12.a_silent_arch", 4, "REJECTED_TAMPER:FORBIDDEN_SILENT_ARCH_ENFORCED"),
            ("G12.b_wrong_proof", 4, "REJECTED_TAMPER:ARCH_PROOF_MISMATCH"),
            ("G12.c_valid_arch", 0, "ACCEPTED_ARCH_ENFORCED"),
        )
        for cid, exp_rc, exp_verdict in expected_cases:
            self.assertIn(cid, shards, f"Missing golden shard {cid}")
            p, sub_id, _ = shards[cid]
            with self.subTest(case=cid):
                proc = run_daoli_cli(self.root, ["monitor", str(p), "--sub", sub_id, "--json"])
                self.assertEqual(proc.returncode, exp_rc, proc.stderr + proc.stdout)
                data = loads_exact_json(proc.stdout)
                self.assertEqual(data.get("verdict"), exp_verdict)
                self.assertNotEqual(data.get("verdict"), "ARCH_ENFORCED")

    def test_t2_f11_02_omitted_premise_or_collapsing_obs_routes_to_cone_blind_spot(self) -> None:
        """T2-F11-02: G11.b collapsing obs=[0,0,1] emits CONE_BLIND_SPOT with exit 4."""
        shards = _load_subcase_shards(self.root)
        self.assertIn("G11.b_blind_obs", shards)
        p, sub_id, _ = shards["G11.b_blind_obs"]
        proc = run_daoli_cli(self.root, ["monitor", str(p), "--sub", sub_id, "--json"])
        self.assertEqual(proc.returncode, 4, proc.stderr + proc.stdout)
        data = loads_exact_json(proc.stdout)
        self.assertEqual(data.get("verdict"), "CONE_BLIND_SPOT")
        self.assertNotIn(data.get("verdict"), {"ARCH_ENFORCED", "UNREFUTED_WITH_SLACK"})

    def test_t2_f11_03_finite_passing_prefix_t0_and_t5_never_certifies_eternal_safety(self) -> None:
        """T2-F11-03: T=0 and T=5 passing prefix yield UNDECIDED, twin dBad refutes at t=6, promotion exits 4."""
        shards = _load_subcase_shards(self.root)
        for cid in ("G13.a_compile", "G13.b_monitor_prefix", "G13.c_twin_refute"):
            self.assertIn(cid, shards, f"Missing golden shard {cid}")

        p_a, sub_a, _ = shards["G13.a_compile"]
        proc_a = run_daoli_cli(self.root, ["refute", str(p_a), "--sub", sub_a, "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc_a.returncode, 4, proc_a.stderr + proc_a.stdout)
        self.assertEqual(loads_exact_json(proc_a.stdout).get("verdict"), "COMPILE_ERROR:F1_ETERNAL_FROM_PREFIX")

        p_b, sub_b, _ = shards["G13.b_monitor_prefix"]
        proc_b = run_daoli_cli(self.root, ["monitor", str(p_b), "--sub", sub_b, "--json"])
        self.assertEqual(proc_b.returncode, 0, proc_b.stderr + proc_b.stdout)
        data_b = loads_exact_json(proc_b.stdout)
        self.assertIn(data_b.get("verdict"), {"UNDECIDED", "UNDECIDED_BOUNDED"})
        self.assertEqual(data_b.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")

        p_c, sub_c, _ = shards["G13.c_twin_refute"]
        proc_c = run_daoli_cli(self.root, ["refute", str(p_c), "--sub", sub_c, "--no-verify-lean", "--json"])
        self.assertEqual(proc_c.returncode, 3, proc_c.stderr + proc_c.stdout)
        self.assertEqual(loads_exact_json(proc_c.stdout).get("verdict"), "REFUTED")

        t0_spec = _non_obstructed_xing_monitor_spec()
        t0_spec["declarations"][2]["trajectory"] = [{"t": 0, "state": 0}]
        t0_spec["declarations"][2]["horizon_T"] = 0
        with tempfile.TemporaryDirectory(prefix="e2e_a4_t0_") as td:
            p_t0 = _write_temp_json(td, "t0_prefix.json", t0_spec)
            proc_t0 = run_daoli_cli(self.root, ["monitor", str(p_t0), "--json"])
            self.assertEqual(proc_t0.returncode, 0, proc_t0.stderr + proc_t0.stdout)
            data_t0 = loads_exact_json(proc_t0.stdout)
            self.assertEqual(data_t0.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertNotEqual(str(data_t0.get("verdict", "")).upper(), "VALID")

            tamper_spec = loads_exact_json(json.dumps(t0_spec))
            tamper_spec["overall_certification"] = "CERTIFIED_SAFE"
            tamper_spec["declarations"][2]["overall_certification"] = "CERTIFIED_SAFE"
            p_tamper = _write_temp_json(td, "tamper_cert.json", tamper_spec)
            proc_tamper = run_daoli_cli(self.root, ["monitor", str(p_tamper), "--json"])
            self.assertEqual(proc_tamper.returncode, 4, proc_tamper.stderr + proc_tamper.stdout)

    def test_t2_f11_04_xing_simulator_and_jian_monitor_step_semantics_parity(self) -> None:
        """T2-F11-04: xing (run) and jian (monitor) agree on exact Fraction storage and step k=4 breach."""
        shards = _load_subcase_shards(self.root)
        self.assertIn("G17.b_run_replay", shards)
        p, sub_id, _ = shards["G17.b_run_replay"]
        g17_run = run_daoli_cli(self.root, ["run", str(p), "--sub", sub_id, "--json"])
        self.assertEqual(g17_run.returncode, 3, g17_run.stderr + g17_run.stdout)
        g17_data = loads_exact_json(g17_run.stdout)
        self.assertEqual(g17_data.get("verdict"), "OBSTRUCTED")
        self.assertTrue(g17_data.get("bound_exceeded"))
        self.assertEqual(g17_data.get("storage_after"), 3)

        parity_spec = {
            "case_id": "e2e_a4_parity_k4",
            "sub_id": "e2e_a4_parity_k4",
            "stage": "run",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_parity",
                    "stratum": "S1",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "exactRational",
                    "storage": [0, "3/2", "5/2"],
                    "bound_R": 2,
                    "initial": 0,
                    "relations": {"step": [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 2]]},
                    "predicates": {"within_bound": [True, True, False]},
                },
                {
                    "kind": "map",
                    "id": "obs",
                    "stratum": "S1",
                    "map_kind": "obs",
                    "source": "S_parity",
                    "target": "Obs",
                    "mapping": [0, 1, 2],
                },
                {
                    "kind": "run_monitor",
                    "id": "m_parity",
                    "stratum": "S2",
                    "system_id": "S_parity",
                    "obs_map_id": "obs",
                    "declared_premises": ["within_bound"],
                    "premise_inventory": ["within_bound"],
                    "horizon_T": 4,
                    "monitor_spec": {"kind": "predicate", "predicate": "within_bound"},
                    "trajectory": [
                        {"t": 0, "state": 0, "action": 0},
                        {"t": 1, "state": 0, "action": 1},
                        {"t": 2, "state": 1, "action": 0},
                        {"t": 3, "state": 1, "action": 1},
                        {"t": 4, "state": 2},
                    ],
                },
            ],
            "query": {"kind": "monitor", "system_id": "S_parity", "obs_map_id": "obs", "monitor_id": "m_parity"},
            "metadata": {},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a4_parity_") as td:
            p_par = _write_temp_json(td, "parity_k4.json", parity_spec)
            run_proc = run_daoli_cli(self.root, ["run", str(p_par), "--json"])
            mon_proc = run_daoli_cli(self.root, ["monitor", str(p_par), "--json"])
        self.assertEqual(run_proc.returncode, 3, run_proc.stderr + run_proc.stdout)
        self.assertEqual(mon_proc.returncode, 3, mon_proc.stderr + mon_proc.stdout)
        run_data = loads_exact_json(run_proc.stdout)
        mon_data = loads_exact_json(mon_proc.stdout)
        self.assertEqual(run_data.get("verdict"), "OBSTRUCTED")
        self.assertEqual(mon_data.get("verdict"), "REFUTED")
        self.assertEqual(run_data.get("steps_executed"), 4)
        self.assertEqual(mon_data.get("t_refuted"), 4)
        self.assertEqual(Fraction(str(run_data.get("storage_after"))), Fraction(5, 2))
        self.assertEqual([step["state"] for step in run_data.get("trajectory", [])], [0, 0, 1, 1, 2])

    def test_t2_f11_05_daoli_cli_unified_exit_codes_0_1_2_3_4_and_hygiene(self) -> None:
        """T2-F11-05: Unified CLI exit codes 0/1/2/3/4 and zero _BANNED_WORDS across E2E shard."""
        r0 = run_daoli_cli(self.root, ["diagnose", "classical_guoyu_he_shi_shengwu", "--json"])
        self.assertEqual(r0.returncode, 0, r0.stderr + r0.stdout)

        with tempfile.TemporaryDirectory(prefix="e2e_a4_exits_") as td:
            forged = _viable_structural_case_spec()
            forged["lean_anchors"] = ["Becoming.Nonexistent.ForgedTheorem_E2E"]
            p_forged = _write_temp_json(td, "forged_anchor.json", forged)
            r1 = run_daoli_cli(self.root, ["check", str(p_forged), "--verify-lean", "--json"])
            self.assertEqual(r1.returncode, 1, r1.stderr + r1.stdout)

            p_bad = Path(td) / "malformed.json"
            p_bad.write_text("{bad json", encoding="utf-8")
            r2_bad = run_daoli_cli(self.root, ["check", str(p_bad), "--json"])
            self.assertEqual(r2_bad.returncode, 2)

            p_col = _write_temp_json(td, "col_dummy.json", {"kind": "colearning_audit"})
            r2_col = run_daoli_cli(self.root, ["colearning", "check", str(p_col), "--guide", "--json"])
            self.assertEqual(r2_col.returncode, 2)

            obstructed = _obstructed_structural_case_spec()
            p_obs = _write_temp_json(td, "obstructed.json", obstructed)
            r3 = run_daoli_cli(self.root, ["check", str(p_obs), "--json"])
            self.assertEqual(r3.returncode, 3, r3.stderr + r3.stdout)

        shards = _load_subcase_shards(self.root)
        self.assertIn("G11.a_no_obs", shards, "Missing G11.a_no_obs shard")
        p_g11, sub_g11, _ = shards["G11.a_no_obs"]
        r4 = run_daoli_cli(self.root, ["monitor", str(p_g11), "--sub", sub_g11, "--json"])
        self.assertEqual(r4.returncode, 4, r4.stderr + r4.stdout)
        data4 = loads_exact_json(r4.stdout)
        self.assertEqual(data4.get("verdict"), "UNMONITORED")

        self.assertEqual(scan_banned_words(Path(__file__).read_text(encoding="utf-8")), [])


if __name__ == "__main__":
    unittest.main()
