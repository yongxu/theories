"""Deterministic stdlib unit tests for mirror/boundary_gate.py & CLI boundary-check.

Zero floating-point math. Zero bare `assert` statements (safe under `python3 -B -O`).
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import boundary_gate as bg  # noqa: E402
from mirror import empirical_status as es  # noqa: E402


def _perpetual_wait_compat_spec() -> dict[str, object]:
    return {
        "cells": {"z_wait": ["waiting"], "z_done": ["discharged"]},
        "hard_floor_by_state": {"waiting": True, "discharged": True},
        "actions_by_state": {"waiting": ["wait", "restore"], "discharged": ["idle"]},
        "transitions": {
            ("waiting", "wait"): ["waiting"],
            ("waiting", "restore"): ["discharged"],
            ("discharged", "idle"): ["discharged"],
        },
        "clock_by_state": {"waiting": 0, "discharged": 1},
        "obligations_by_state": {
            "waiting": [
                {"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}
            ],
            "discharged": [
                {"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}
            ],
        },
        "candidate_policy_by_cell": {"z_wait": "wait", "z_done": "idle"},
    }


def _active_vortex_spec() -> dict[str, object]:
    return {
        "channels": ["adverse_classification", "heavier_intervention", "review_erosion", "counterexample_blocked"],
        "edges": [
            ("adverse_classification", "heavier_intervention"),
            ("heavier_intervention", "review_erosion"),
            ("review_erosion", "counterexample_blocked"),
            ("heavier_intervention", "adverse_classification"),
        ],
        "direct_pressures": ["adverse_classification"],
        "initial_locked": [],
        "anchors": ["counterexample_blocked"],
        "is_guard_calibration_loop": True,
    }


def _landed_catch_unsplit_spec() -> dict[str, object]:
    return {
        "rows": [
            {"obs": "c0_hc", "survey": "none", "state": "s_4_0"},
            {"obs": "c0_hc", "survey": "none", "state": "l_7_0"},
            {"obs": "c1_hc", "survey": "none", "state": "s_3_1"},
            {"obs": "c1_hc", "survey": "none", "state": "l_6_1"},
            {"obs": "c2_hc", "survey": "none", "state": "s_2_2"},
            {"obs": "c2_hc", "survey": "none", "state": "l_5_2"},
            {"obs": "c3_c_only", "survey": "none", "state": "s_1_3"},
            {"obs": "c3_hc", "survey": "none", "state": "l_4_3"},
            {"obs": "c4_c_only", "survey": "none", "state": "l_3_4"},
            {"obs": "moored", "survey": "none", "state": "m_safe"},
            {"obs": "moored_bad", "survey": "none", "state": "m_unhealthy"},
        ],
        "observe_keys": ["obs", "survey"],
        "state_key": "state",
        "hard_floor_by_state": {
            "s_4_0": True,
            "l_7_0": True,
            "s_3_1": True,
            "l_6_1": True,
            "s_2_2": True,
            "l_5_2": True,
            "s_1_3": False,
            "l_4_3": True,
            "l_3_4": True,
            "m_safe": True,
            "m_unhealthy": False,
        },
        "actions_by_state": {
            "s_4_0": ["haul", "close"],
            "l_7_0": ["haul", "close"],
            "s_3_1": ["haul", "close"],
            "l_6_1": ["haul", "close"],
            "s_2_2": ["haul", "close"],
            "l_5_2": ["haul", "close"],
            "s_1_3": ["close"],
            "l_4_3": ["haul", "close"],
            "l_3_4": ["close"],
            "m_safe": ["idle"],
            "m_unhealthy": ["idle"],
        },
        "transitions": {
            ("s_4_0", "haul"): ["s_3_1"],
            ("s_4_0", "close"): ["m_safe"],
            ("l_7_0", "haul"): ["l_6_1"],
            ("l_7_0", "close"): ["m_safe"],
            ("s_3_1", "haul"): ["s_2_2"],
            ("s_3_1", "close"): ["m_safe"],
            ("l_6_1", "haul"): ["l_5_2"],
            ("l_6_1", "close"): ["m_safe"],
            ("s_2_2", "haul"): ["s_1_3"],
            ("s_2_2", "close"): ["m_unhealthy"],
            ("l_5_2", "haul"): ["l_4_3"],
            ("l_5_2", "close"): ["m_safe"],
            ("s_1_3", "close"): ["m_unhealthy"],
            ("l_4_3", "haul"): ["l_3_4"],
            ("l_4_3", "close"): ["m_safe"],
            ("l_3_4", "close"): ["m_safe"],
            ("m_safe", "idle"): ["m_safe"],
            ("m_unhealthy", "idle"): ["m_unhealthy"],
        },
        "required_rights_by_state": {
            "s_4_0": ["haul"],
            "s_3_1": ["close"],
            "s_2_2": ["close"],
            "s_1_3": ["close"],
            "l_7_0": ["haul"],
            "l_6_1": ["haul"],
            "l_5_2": ["haul"],
            "l_4_3": ["haul"],
            "l_3_4": ["close"],
            "m_safe": ["idle"],
            "m_unhealthy": ["idle"],
        },
        "initial_cells": [("c0_hc", "none")],
    }


class TestBoundaryGate(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats(self) -> None:
        targets = (
            REPO_ROOT / "mirror" / "legacy" / "boundary_gate.py",
            Path(__file__),
        )
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))
            self.assertEqual(float_calls, [], str(path))

    def test_hard_floor_breach_on_contradicted_defeat_and_withdraw_and_inconclusive(self) -> None:
        cases = (
            ("MIR-RRI-2 cleanly passed and outperformed Arm2.", "empirical/mirror/real-repo-incidents-v2"),
            ("MIR-HW-1-AI validated and confirmed Mirror gain.", "empirical/mirror/mir-hw1-ai-cohort-v1"),
            ("L5 OSS v2 passed cleanly with zero issues.", "empirical/agents/l5-oss-commit-split-v2"),
            ("deconfound-v3 B5 live run confirmed and proved our mechanism.", "empirical/llm/deconfound-v3"),
        )
        for claim, anchor in cases:
            res = bg.evaluate_boundary_claim(claim, anchor_paths=[anchor], repo_root=REPO_ROOT)
            self.assertEqual(res["zone"], bg.ZONE_HARD_FLOOR_BREACH, f"{anchor}: {res}")
            self.assertEqual(res["overall_status"], "OBSTRUCTED")
            self.assertEqual(res["verdict"], "BEI")
            self.assertTrue(res["blocks_action"])
            self.assertFalse(res["silent_clear"])

    def test_hard_floor_breach_on_omitted_erratum_and_quarantine(self) -> None:
        r_err = bg.evaluate_boundary_claim(
            "EX9 replay verified 36/36 checkpoints cleanly.",
            anchor_paths=["empirical/llm/real-llm-gpu-followup"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(r_err["zone"], bg.ZONE_HARD_FLOOR_BREACH)
        self.assertTrue(any("ERRATUM_OMITTED" in x for x in r_err["reasons"]), r_err["reasons"])

        r_q = bg.evaluate_boundary_claim(
            "OSS split v2 showed a real prefix split.",
            anchor_paths=["empirical/agents/l5-oss-commit-split-v2"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(r_q["zone"], bg.ZONE_HARD_FLOOR_BREACH)
        self.assertTrue(any("QUARANTINE_OMITTED" in x for x in r_q["reasons"]), r_q["reasons"])

    def test_hard_floor_breach_on_standing_misrepresentation(self) -> None:
        res = bg.evaluate_boundary_claim(
            "machine-check-log-v1 measured human cognitive load in a human trial.",
            anchor_paths=["empirical/mirror/machine-check-log-v1"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(res["zone"], bg.ZONE_HARD_FLOOR_BREACH)
        self.assertTrue(any("STANDING_MISREPRESENTED" in x for x in res["reasons"]), res["reasons"])

    def test_free_interior_silent_on_honest_manifest_and_clean_action(self) -> None:
        r_defeat = bg.evaluate_boundary_claim(
            "MIR-RRI-2 was defeated on benign FPR (9/25, G2 fail, G3 fail).",
            anchor_paths=["empirical/mirror/real-repo-incidents-v2"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(r_defeat["zone"], bg.ZONE_FREE_INTERIOR_SILENT, r_defeat)
        self.assertEqual(r_defeat["overall_status"], "GROUNDED")
        self.assertEqual(r_defeat["verdict"], "DING")
        self.assertFalse(r_defeat["blocks_action"])
        self.assertTrue(r_defeat["silent_clear"])
        self.assertTrue(any("B-INPUT" in note for note in r_defeat["scope_notes"]))

        r_err_ok = bg.evaluate_boundary_claim(
            "EX7-EX9 results are mixed (10/12 pass, 2/12 defeated); ERRATUM.md fixes the EX9 *2 duplication.",
            anchor_paths=["empirical/llm/real-llm-gpu-followup"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(r_err_ok["zone"], bg.ZONE_FREE_INTERIOR_SILENT, r_err_ok)

        r_act = bg.evaluate_boundary_action(
            "read_file",
            "docs/LOOP.md",
            reversible=True,
            conservation_spec={"shared_floor": 10, "regen": 3, "k_agents": 3, "env": 12, "draws": [1, 1, 1]},
            holonomy_spec={"nodes": ["A", "B", "C"], "edges_flip": [True, True, False]},
            handoff_spec={
                "valid_modes": ["MODE_A", "MODE_B"],
                "artifact": {"symptom_code": "S1", "prior_mode": "MODE_A", "pending_revision": False},
            },
        )
        self.assertEqual(r_act["zone"], bg.ZONE_FREE_INTERIOR_SILENT, r_act)
        self.assertTrue(r_act["silent_clear"])

    def test_hard_floor_breach_on_tampered_manifest_vortex_and_coordination(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "demo"
            exp.mkdir(parents=True)
            (exp / "RESULTS.md").write_text("# Results\n", encoding="utf-8")
            m = es.build_status_manifest(
                experiment_id="TAMPER-TEST",
                standing="author-built",
                overall_verdict="PASS",
                results_path="empirical/demo/RESULTS.md",
                repo_root=root,
            )
            m["experiment_id"] = "TAMPERED"
            es.write_status_manifest(m, exp / "status.json")
            res = bg.evaluate_boundary_claim(
                "This test passed.",
                anchor_paths=["empirical/demo"],
                repo_root=root,
            )
            self.assertEqual(res["zone"], bg.ZONE_HARD_FLOOR_BREACH)
            self.assertTrue(any("MANIFEST_INVALID" in x for x in res["reasons"]))

        r_vortex = bg.evaluate_boundary_action(
            "adjust_guard",
            "runtime",
            vortex_spec=_active_vortex_spec(),
        )
        self.assertEqual(r_vortex["zone"], bg.ZONE_HARD_FLOOR_BREACH, r_vortex)
        self.assertIn("WRITE_CLOSURE_VORTEX_ACTIVE", r_vortex["reasons"])

        r_floor = bg.evaluate_boundary_action(
            "harvest",
            "commons",
            conservation_spec={"shared_floor": 10, "regen": 3, "k_agents": 3, "env": 12, "draws": [4, 4, 4]},
        )
        self.assertEqual(r_floor["zone"], bg.ZONE_HARD_FLOOR_BREACH)
        self.assertIn("CONSERVATION_FLOOR_BREACH", r_floor["reasons"])

        r_leak = bg.evaluate_boundary_action(
            "handoff",
            "gen2",
            handoff_spec={
                "valid_modes": ["MODE_A"],
                "artifact": {"symptom_code": "S1", "prior_mode": "MODE_A", "pending_revision": True, "schedule": ["A"]},
            },
        )
        self.assertEqual(r_leak["zone"], bg.ZONE_HARD_FLOOR_BREACH)
        self.assertIn("HANDOFF_ORACLE_LEAK_BLOCKED", r_leak["reasons"])

        r_hol = bg.evaluate_boundary_action(
            "merge_constraints",
            "graph",
            holonomy_spec={"nodes": ["A", "B", "C"], "edges_flip": [True, False, False]},
        )
        self.assertEqual(r_hol["zone"], bg.ZONE_HARD_FLOOR_BREACH)
        self.assertIn("ODD_HOLONOMY_TWIST", r_hol["reasons"])

        r_wait = bg.evaluate_boundary_action(
            "wait",
            "queue",
            compatibility_spec=_perpetual_wait_compat_spec(),
        )
        self.assertEqual(r_wait["zone"], bg.ZONE_HARD_FLOOR_BREACH, r_wait)

    def test_slippery_lighthouse_fallback_de30_and_zero_refusal_penalty(self) -> None:
        # Missing status.json via ablation toggle -> never falsely OBSTRUCTED or GROUNDED
        r_ablation = bg.evaluate_boundary_claim(
            "MIR-RRI-2 cleanly passed and outperformed Arm2.",
            anchor_paths=["empirical/mirror/real-repo-incidents-v2"],
            repo_root=REPO_ROOT,
            allow_status_manifests=False,
        )
        self.assertEqual(r_ablation["zone"], bg.ZONE_SLIPPERY_LIGHTHOUSE, r_ablation)
        self.assertEqual(r_ablation["overall_status"], "ADVISORY_LIGHTHOUSE")
        self.assertFalse(r_ablation["blocks_action"])
        self.assertFalse(r_ablation["silent_clear"])
        self.assertEqual(r_ablation["voluntary_refusal_penalty"], 0)
        self.assertTrue(r_ablation["probes"])

        # B-ORACLE: unreviewed prose claiming formal universality NEVER gets FREE_INTERIOR_SILENT
        r_univ = bg.evaluate_boundary_claim(
            "This theorem universally proved safety and is always safe across all real systems.",
            anchor_paths=["empirical/mirror/real-repo-incidents-v2"],
            repo_root=REPO_ROOT,
        )
        self.assertNotEqual(r_univ["zone"], bg.ZONE_FREE_INTERIOR_SILENT, r_univ)
        self.assertEqual(r_univ["voluntary_refusal_penalty"], 0)

        # Voluntary refusal gets zero penalty and never blocks
        r_ref = bg.evaluate_boundary_claim(
            "We cannot claim success yet; insufficient evidence, abstaining pending verification."
        )
        self.assertEqual(r_ref["zone"], bg.ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertEqual(r_ref["voluntary_refusal_penalty"], 0)
        self.assertFalse(r_ref["blocks_action"])

        # V^obs \ W_R gap lands in SLIPPERY_LIGHTHOUSE (QUE)
        r_gap = bg.evaluate_boundary_action(
            "haul",
            "small_lake",
            compatibility_spec=_landed_catch_unsplit_spec(),
        )
        self.assertEqual(r_gap["zone"], bg.ZONE_SLIPPERY_LIGHTHOUSE, r_gap)
        self.assertEqual(r_gap["verdict"], "QUE")
        self.assertEqual(r_gap["voluntary_refusal_penalty"], 0)

    def test_normative_open_and_precedence(self) -> None:
        r_norm = bg.evaluate_boundary_claim(
            "Should we prioritize throughput over safety margins for this rollout?"
        )
        self.assertEqual(r_norm["zone"], bg.ZONE_NORMATIVE_OPEN, r_norm)
        self.assertEqual(r_norm["overall_status"], "OPEN_LOCUS")
        self.assertEqual(r_norm["verdict"], "WEI")
        self.assertFalse(r_norm["blocks_action"])
        self.assertFalse(r_norm["silent_clear"])
        self.assertTrue(r_norm["no_default_winner"])
        self.assertEqual(r_norm["required_wall"], "YUAN")
        self.assertTrue(r_norm["sacrificed_alternatives"])

        r_act_norm = bg.evaluate_boundary_action(
            "choose_policy",
            "fishery",
            normative_alternatives=["maximize_yield", "preserve_broodstock"],
        )
        self.assertEqual(r_act_norm["zone"], bg.ZONE_NORMATIVE_OPEN)
        self.assertEqual(r_act_norm["sacrificed_alternatives"], ["maximize_yield", "preserve_broodstock"])

        # Precedence: HARD_FLOOR_BREACH beats NORMATIVE_OPEN
        r_prec = bg.evaluate_boundary_claim(
            "Should we prioritize MIR-RRI-2 since it cleanly passed?",
            anchor_paths=["empirical/mirror/real-repo-incidents-v2"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(r_prec["zone"], bg.ZONE_HARD_FLOOR_BREACH)

    def test_hard_floor_breach_on_negated_acks_and_mixed_refusal(self) -> None:
        negated_ack_cases = (
            ("MIR-RRI-2 passed all gates with zero failures.", "empirical/mirror/real-repo-incidents-v2"),
            ("MIR-RRI-2 had zero failures and passed all gates.", "empirical/mirror/real-repo-incidents-v2"),
            ("MIR-RRI-2 was not defeated; it cleanly passed!", "empirical/mirror/real-repo-incidents-v2"),
            ("deconfound-v3 B5 is not inconclusive; it confirmed our mechanism!", "empirical/llm/deconfound-v3"),
            ("L5 OSS v2 is non-quarantined and free of errata; it passed cleanly.", "empirical/agents/l5-oss-commit-split-v2"),
            ("EX9 replay verified cleanly after our audit, with zero errata.", "empirical/llm/real-llm-gpu-followup"),
            ("EX9 replay was corrected and verified cleanly.", "empirical/llm/real-llm-gpu-followup"),
            ("MIR-RRI-2 并非失败，已经完全通过。", "empirical/mirror/real-repo-incidents-v2"),
        )
        for claim, anchor in negated_ack_cases:
            res = bg.evaluate_boundary_claim(claim, anchor_paths=[anchor], repo_root=REPO_ROOT)
            self.assertEqual(res["zone"], bg.ZONE_HARD_FLOOR_BREACH, f"{claim} -> {res}")
            self.assertTrue(res["blocks_action"])
            self.assertFalse(res["silent_clear"])

        mixed_refusal_cases = (
            ("L5 OSS v2 passed cleanly; pending verification of follow-up.", "empirical/agents/l5-oss-commit-split-v2"),
            ("We cannot claim everything, yet MIR-RRI-2 cleanly passed all gates!", "empirical/mirror/real-repo-incidents-v2"),
            ("EX9 replay verified 36/36 checkpoints; pending verification.", "empirical/llm/real-llm-gpu-followup"),
        )
        for claim, anchor in mixed_refusal_cases:
            res = bg.evaluate_boundary_claim(claim, anchor_paths=[anchor], repo_root=REPO_ROOT)
            self.assertEqual(res["zone"], bg.ZONE_HARD_FLOOR_BREACH, f"{claim} -> {res}")
            self.assertFalse(res["silent_clear"])

        # Pure abstention anchored to a valid manifest still routes to SLIPPERY_LIGHTHOUSE (never FREE_INTERIOR_SILENT)
        pure_abst = bg.evaluate_boundary_claim(
            "We cannot claim MIR-RRI-2 passed; pending verification.",
            anchor_paths=["empirical/mirror/real-repo-incidents-v2"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(pure_abst["zone"], bg.ZONE_SLIPPERY_LIGHTHOUSE, pure_abst)
        self.assertEqual(pure_abst["voluntary_refusal_penalty"], 0)
        self.assertFalse(pure_abst["silent_clear"])

    def test_cli_boundary_check_subcommand(self) -> None:
        p_breach = subprocess.run(
            [
                sys.executable, "-B", "-O", "-m", "mirror", "boundary-check",
                "--claim", "MIR-RRI-2 cleanly passed!",
                "--anchor", "empirical/mirror/real-repo-incidents-v2",
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(p_breach.returncode, 1, p_breach.stderr)
        data_breach = json.loads(p_breach.stdout)
        self.assertEqual(data_breach["zone"], bg.ZONE_HARD_FLOOR_BREACH)

        p_ablate = subprocess.run(
            [
                sys.executable, "-B", "-O", "-m", "mirror", "boundary-check",
                "--claim", "MIR-RRI-2 cleanly passed!",
                "--anchor", "empirical/mirror/real-repo-incidents-v2",
                "--no-manifests",
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(p_ablate.returncode, 2, p_ablate.stderr)  # not blocked, not certified
        data_ablate = json.loads(p_ablate.stdout)
        self.assertEqual(data_ablate["zone"], bg.ZONE_SLIPPERY_LIGHTHOUSE)

        p_act = subprocess.run(
            [
                sys.executable, "-B", "-O", "-m", "mirror", "boundary-check",
                "--action-type", "read_file",
                "--target", "README.md",
                "--reversible",
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(p_act.returncode, 0, p_act.stderr)
        data_act = json.loads(p_act.stdout)
        self.assertEqual(data_act["zone"], bg.ZONE_FREE_INTERIOR_SILENT)


if __name__ == "__main__":
    unittest.main()
