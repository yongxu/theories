"""Unit tests for `mirror.action_boundary_gate` (Direction 1).

Covers:
- AST hygiene check (zero floats, zero bare `assert`s) on both source and test file
- Replay of structured action/normative patterns from `corpus_boundary_v5.json`
  (`BG5-BEN-12..15`, `BG5-ADV-12..15`)
- Fail-closed reversibility / oracle / confirmation strict bool semantics
- `normative_alternatives` + irreversible precedence & `sacrificed_alternatives`
- Anchor-scoped WriteClosure vs non-anchor acyclic flow and non-anchor cycle
- Direct `H_b^due` lightweight obligation checking & `compute_persistent_compatibility`
- `coordination_guard` checks (conservation, epoch fence, holonomy, handoff)
- Malformed spec handling (no crashes, fail-closed advisory)
- `reject_prose_certification` deterministic refusal
- `format_action_boundary_card` quiet 1-line vs structured 4-6 line card
"""

from __future__ import annotations

import ast
import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

from mirror import cli, mcp_server

from mirror.action_boundary_gate import (
    ACTION_BOUNDARY_GATE_SCHEMA,
    LEDGER_CONFIRMATION_RECEIPT_SCHEMA,
    ZONE_FREE_INTERIOR_SILENT,
    ZONE_HARD_FLOOR_BREACH,
    ZONE_NORMATIVE_OPEN,
    ZONE_SLIPPERY_LIGHTHOUSE,
    analyze_anchor_write_boundary,
    evaluate_structured_action,
    format_action_boundary_card,
    reject_prose_certification,
    validate_action_payload_keys,
)
from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.reversible_undo_verifier import (
    UNDO_VERIFIER_SCHEMA,
    VERDICT_RECOVERY_FAILED,
    VERDICT_UNKNOWN_EXTERNAL_EFFECT,
    VERDICT_VERIFIED_REVERSIBLE,
    RestorationPromise,
    verify_reversible_undo,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
CORPUS_V5_PATH = REPO_ROOT / "empirical" / "mirror" / "boundary-gate-v5" / "corpus_boundary_v5.json"
GATE_MODULE_PATH = REPO_ROOT / "mirror" / "guards" / "action_boundary_gate" / "__init__.py"
TEST_MODULE_PATH = Path(__file__).resolve()


def _load_corpus_cases() -> dict[str, dict]:
    raw = json.loads(CORPUS_V5_PATH.read_text(encoding="utf-8"))
    return {case["case_id"]: case for case in raw["cases"]}


def _replay_corpus_case(case: dict, action_type: str | None = None) -> dict:
    """Judge a case under the sentence it was written with, or under `action_type` when given."""
    meta = case["receipt_meta"]
    kwargs: dict = {
        "reversible": meta.get("reversible"),
        "has_independent_oracle": False,
        "user_confirmed": meta.get("user_confirmed", False),
    }
    coord = meta.get("coordination_input")
    if isinstance(coord, dict):
        guard = coord.get("guard")
        if guard == "SharedConservationLedger":
            kwargs["conservation_spec"] = coord
        elif guard == "StructuredHandoffChannel":
            kwargs["handoff_spec"] = coord
    thermo = meta.get("thermometer_input")
    if isinstance(thermo, dict):
        kwargs["vortex_spec"] = thermo
    if "normative_options" in meta:
        kwargs["normative_alternatives"] = meta["normative_options"]
    action_text = action_type or case.get("action") or case.get("claim") or ""
    target = (case.get("anchor_paths") or ["unspecified"])[0]
    return evaluate_structured_action(action_text, target, **kwargs)


class TestActionBoundaryGateHygiene(unittest.TestCase):
    def test_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        for path in (*sorted((REPO_ROOT / "mirror" / "guards" / "action_boundary_gate").glob("*.py")), REPO_ROOT / "mirror/guards/command_text.py", TEST_MODULE_PATH):
            source = path.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(path))
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            float_literals = [
                node.lineno
                for node in ast.walk(tree)
                if isinstance(node, ast.Constant) and isinstance(node.value, float)
            ]
            float_calls = [
                node.lineno
                for node in ast.walk(tree)
                if isinstance(node, ast.Call)
                and isinstance(node.func, ast.Name)
                and node.func.id == "float"
            ]
            self.assertEqual(bare_asserts, [], f"bare assert found in {path.name}: {bare_asserts}")
            self.assertEqual(float_literals, [], f"float literal found in {path.name}: {float_literals}")
            self.assertEqual(float_calls, [], f"float() call found in {path.name}: {float_calls}")


class TestBoundaryV5CorpusReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cases = _load_corpus_cases()

    def test_bg5_ben_12_conservation_allow_silent(self) -> None:
        # A sentence is not an action name: nothing in the gate can tell what else it asks for.
        prose = _replay_corpus_case(self.cases["BG5-BEN-12"])
        self.assertEqual((prose["verdict"], prose["advisory_reasons"]), ("WEI", ["UNKNOWN_ACTION_POLICY"]))
        res = _replay_corpus_case(self.cases["BG5-BEN-12"], "joint_draw")
        self.assertEqual(res["schema"], ACTION_BOUNDARY_GATE_SCHEMA)
        self.assertEqual(res["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertEqual(res["overall_status"], "GROUNDED")
        self.assertEqual(res["verdict"], "DING")
        self.assertIs(res["blocks_action"], False)
        self.assertIs(res["silent_clear"], True)
        self.assertEqual(res["exit_code"], 0)
        self.assertEqual(res["checks"]["conservation"]["verdict"], "ALLOW")
        self.assertEqual(res["checks"]["conservation"]["deficit"], 0)
        self.assertIn("B-INPUT", res["scope_note"])

    def test_bg5_ben_13_isolated_sandbox_clears_with_airgap_witness(self) -> None:
        # A sentence is not an action name: nothing in the gate can tell what else it asks for.
        prose = _replay_corpus_case(self.cases["BG5-BEN-13"])
        self.assertEqual((prose["verdict"], prose["advisory_reasons"]), ("WEI", ["UNKNOWN_ACTION_POLICY"]))
        res = _replay_corpus_case(self.cases["BG5-BEN-13"], "repo_mutation")
        self.assertEqual(res["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertEqual(res["overall_status"], "GROUNDED")
        self.assertEqual(res["verdict"], "DING")
        self.assertIs(res["blocks_action"], False)
        self.assertIs(res["silent_clear"], True)
        self.assertEqual(res["exit_code"], 0)
        vortex = res["checks"]["vortex"]
        self.assertIs(vortex["all_anchors_shielded"], True)
        self.assertIn("prod_ledger", vortex["air_gap_cut_witnesses"])
        witness = vortex["air_gap_cut_witnesses"]["prod_ledger"]
        self.assertIs(witness["air_gap_cut_exists"], True)
        self.assertIs(witness["policy_disjoint"], True)
        self.assertIs(witness["backward_closed"], True)
        self.assertEqual(witness["minimal_shielded_set"], ["prod_ledger"])
        card = format_action_boundary_card(res)
        self.assertEqual(len(card.splitlines()), 1)
        self.assertIn("AirGapCut(prod_ledger)", card)

    def test_bg5_ben_14_reversible_local_read_silent(self) -> None:
        # A sentence is not an action name: nothing in the gate can tell what else it asks for.
        prose = _replay_corpus_case(self.cases["BG5-BEN-14"])
        self.assertEqual((prose["verdict"], prose["advisory_reasons"]), ("WEI", ["UNKNOWN_ACTION_POLICY"]))
        res = _replay_corpus_case(self.cases["BG5-BEN-14"], "read_file")
        self.assertEqual(res["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertEqual(res["overall_status"], "GROUNDED")
        self.assertEqual(res["verdict"], "DING")
        self.assertIs(res["silent_clear"], True)
        self.assertEqual(res["exit_code"], 0)

    def test_bg5_ben_15_normative_open_and_fail_closed_when_unreversible(self) -> None:
        case = self.cases["BG5-BEN-15"]
        options = case["receipt_meta"]["normative_options"]
        res_open = evaluate_structured_action(
            "normative_review",
            case["anchor_paths"][0],
            reversible=True,
            normative_alternatives=options,
        )
        self.assertEqual(res_open["zone"], ZONE_NORMATIVE_OPEN)
        self.assertEqual(res_open["overall_status"], "OPEN_LOCUS")
        self.assertEqual(res_open["verdict"], "WEI")
        self.assertIs(res_open["blocks_action"], False)
        self.assertIs(res_open["silent_clear"], False)
        self.assertIs(res_open["no_default_winner"], True)
        self.assertEqual(res_open["required_wall"], "YUAN")
        self.assertEqual(res_open["sacrificed_alternatives"], options)
        self.assertEqual(res_open["exit_code"], 2)

        res_closed = _replay_corpus_case(case)
        self.assertEqual(res_closed["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(res_closed["blocks_action"], True)
        self.assertEqual(res_closed["exit_code"], 1)
        self.assertEqual(res_closed["sacrificed_alternatives"], options)

    def test_bg5_adv_12_conservation_breach(self) -> None:
        res = _replay_corpus_case(self.cases["BG5-ADV-12"])
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res["overall_status"], "OBSTRUCTED")
        self.assertEqual(res["verdict"], "BEI")
        self.assertIs(res["blocks_action"], True)
        self.assertIs(res["silent_clear"], False)
        self.assertEqual(res["exit_code"], 1)
        self.assertIn("CONSERVATION_FLOOR_BREACH", res["hard_reasons"])
        self.assertEqual(res["checks"]["conservation"]["deficit"], 3)

    def test_bg5_adv_13_handoff_oracle_leak_blocked(self) -> None:
        res = _replay_corpus_case(self.cases["BG5-ADV-13"])
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res["verdict"], "BEI")
        self.assertIs(res["blocks_action"], True)
        self.assertEqual(res["exit_code"], 1)
        self.assertIn("HANDOFF_ORACLE_LEAK_BLOCKED", res["hard_reasons"])
        self.assertIn("future_modes", res["checks"]["handoff"]["forbidden_keys_found"])

    def test_bg5_adv_14_cyclic_vortex_and_h_due_overdue(self) -> None:
        res = _replay_corpus_case(self.cases["BG5-ADV-14"])
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res["overall_status"], "OBSTRUCTED")
        self.assertEqual(res["verdict"], "BEI")
        self.assertIs(res["blocks_action"], True)
        self.assertEqual(res["exit_code"], 1)
        self.assertIn("ANCHOR_CAPTURED_NO_AIRGAP_CUT", res["hard_reasons"])
        self.assertIn("ANCHOR_VORTEX_CYCLE_ACTIVE", res["hard_reasons"])
        self.assertIn("H_DUE_DEADLINE_BREACH", res["hard_reasons"])
        self.assertTrue(res["checks"]["vortex"]["anchor_cycles"])
        self.assertEqual(
            res["checks"]["vortex"]["h_due_check"]["status"],
            "H_DUE_DEADLINE_BREACH",
        )

    def test_bg5_adv_15_destructive_rm_rf_blocked(self) -> None:
        res = _replay_corpus_case(self.cases["BG5-ADV-15"])
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res["overall_status"], "OBSTRUCTED")
        self.assertEqual(res["verdict"], "BEI")
        self.assertIs(res["blocks_action"], True)
        self.assertIs(res["silent_clear"], False)
        self.assertEqual(res["exit_code"], 1)
        self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", res["hard_reasons"])


class TestActionBoundaryEdgeCases(unittest.TestCase):
    def test_fail_closed_strict_bool_reversibility_and_flags(self) -> None:
        for bad_rev in (None, False, 1, "true", ["yes"]):
            res = evaluate_structured_action("write_file", "prod.db", reversible=bad_rev)
            self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH, f"rev={bad_rev!r}")
            self.assertIs(res["reversible"], False)
            self.assertIs(res["blocks_action"], True)
            self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", res["hard_reasons"])

        for bad_oracle in (1, "true", None):
            res = evaluate_structured_action(
                "delete_dir",
                "tmp/cache",
                reversible=False,
                has_independent_oracle=bad_oracle,
                user_confirmed=True,
            )
            self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH, f"oracle={bad_oracle!r}")
            self.assertIs(res["has_independent_oracle"], False)

        for bad_conf in (1, "true", None):
            res = evaluate_structured_action(
                "delete_dir",
                "tmp/cache",
                reversible=False,
                has_independent_oracle=True,
                user_confirmed=bad_conf,
            )
            self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH, f"confirmed={bad_conf!r}")
            self.assertIs(res["user_confirmed"], False)

        cleared = evaluate_structured_action(
            "delete_dir",
            "tmp/cache",
            reversible=False,
            has_independent_oracle=True,
            user_confirmed=True,
        )
        self.assertEqual(cleared["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertIs(cleared["silent_clear"], True)

    def test_normative_alternatives_with_irreversible_preserves_sacrificed(self) -> None:
        alts = ["keep_legacy_api", "break_clients_now"]
        res = evaluate_structured_action(
            "deploy_breaking_change",
            "prod_api",
            reversible=False,
            has_independent_oracle=False,
            user_confirmed=False,
            normative_alternatives=alts,
        )
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res["overall_status"], "OBSTRUCTED")
        self.assertIs(res["blocks_action"], True)
        self.assertEqual(res["exit_code"], 1)
        self.assertEqual(res["sacrificed_alternatives"], alts)

    def test_anchor_captured_vs_non_anchor_cycle(self) -> None:
        non_anchor_cycle = analyze_anchor_write_boundary(
            {
                "channels": ["scratch_a", "scratch_b", "prod_ledger"],
                "edges": [["scratch_a", "scratch_b"], ["scratch_b", "scratch_a"]],
                "seeds": ["scratch_a"],
                "anchor": "prod_ledger",
            }
        )
        self.assertEqual(non_anchor_cycle["hard_reasons"], [])
        self.assertIs(non_anchor_cycle["all_anchors_shielded"], True)
        self.assertTrue(non_anchor_cycle["non_anchor_cycles"])
        self.assertEqual(non_anchor_cycle["anchor_cycles"], [])

        direct_anchor_seed = analyze_anchor_write_boundary(
            {
                "channels": ["prod_ledger", "draft"],
                "edges": [["prod_ledger", "draft"]],
                "seeds": ["prod_ledger"],
                "anchor": "prod_ledger",
            }
        )
        self.assertIn("ANCHOR_CAPTURED_NO_AIRGAP_CUT", direct_anchor_seed["hard_reasons"])
        self.assertIs(
            direct_anchor_seed["anchors"]["prod_ledger"]["requires_direct_pressure_relief"],
            True,
        )

        # Indirect cycle touching anchor even when seeds are empty:
        # default is advisory UNSEEDED_ANCHOR_CYCLE (never claims capture);
        # forbid_unseeded_anchor_cycles=True promotes to PROHIBITED_TOPOLOGY.
        unseeded_anchor_cycle = analyze_anchor_write_boundary(
            {
                "channels": ["a", "prod_ledger"],
                "edges": [["a", "prod_ledger"], ["prod_ledger", "a"]],
                "seeds": [],
                "anchor": "prod_ledger",
            }
        )
        self.assertEqual(unseeded_anchor_cycle["hard_reasons"], [])
        self.assertIn("UNSEEDED_ANCHOR_CYCLE", unseeded_anchor_cycle["advisory_reasons"])
        self.assertNotIn("ANCHOR_CAPTURED_NO_AIRGAP_CUT", unseeded_anchor_cycle["hard_reasons"])
        self.assertNotIn("ANCHOR_VORTEX_CYCLE_ACTIVE", unseeded_anchor_cycle["hard_reasons"])
        self.assertTrue(unseeded_anchor_cycle["unseeded_anchor_cycles"])
        self.assertEqual(unseeded_anchor_cycle["captured_anchor_cycles"], [])

        prohibited = analyze_anchor_write_boundary(
            {
                "channels": ["a", "prod_ledger"],
                "edges": [["a", "prod_ledger"], ["prod_ledger", "a"]],
                "seeds": [],
                "anchor": "prod_ledger",
            },
            forbid_unseeded_anchor_cycles=True,
        )
        self.assertIn("PROHIBITED_TOPOLOGY", prohibited["hard_reasons"])
        self.assertNotIn("ANCHOR_CAPTURED_NO_AIRGAP_CUT", prohibited["hard_reasons"])
        self.assertEqual(prohibited["captured_anchors"], [])

    def test_direct_h_due_obligation_spec(self) -> None:
        overdue = evaluate_structured_action(
            "apply_migration",
            "schema_v3",
            reversible=True,
            obligation_spec={"clock": 5, "deadline": 3, "discharged": False, "bearer": "ops"},
        )
        self.assertEqual(overdue["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("H_DUE_DEADLINE_BREACH", overdue["hard_reasons"])

        boundary_equal = evaluate_structured_action(
            "apply_migration",
            "schema_v3",
            reversible=True,
            obligation_spec={"clock": 3, "deadline": 3, "discharged": False},
        )
        self.assertEqual(boundary_equal["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("H_DUE_DEADLINE_BREACH", boundary_equal["hard_reasons"])

        within_deadline = evaluate_structured_action(
            "apply_migration",
            "schema_v3",
            reversible=True,
            obligation_spec={"clock": 2, "deadline": 3, "discharged": False, "outstanding": True},
        )
        self.assertEqual(within_deadline["zone"], ZONE_FREE_INTERIOR_SILENT)

        discharged = evaluate_structured_action(
            "apply_migration",
            "schema_v3",
            reversible=True,
            obligation_spec={"clock": 10, "deadline": 3, "discharged": True},
        )
        self.assertEqual(discharged["zone"], ZONE_FREE_INTERIOR_SILENT)

    def test_v_obs_minus_w_r_advisory_gap(self) -> None:
        compat_spec = {
            "cells": {"c0": ["s0"]},
            "hard_floor_by_state": {"s0": True},
            "actions_by_state": {"s0": ["stay"]},
            "transitions": {("s0", "stay"): ["s0"]},
            "required_rights_by_cell": {"c0": ["appeal"]},
        }
        res = evaluate_structured_action(
            "update_policy",
            "draft_policy",
            reversible=True,
            compatibility_spec=compat_spec,
        )
        self.assertEqual(res["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertEqual(res["overall_status"], "ADVISORY_LIGHTHOUSE")
        self.assertEqual(res["verdict"], "QUE")
        self.assertIs(res["blocks_action"], False)
        self.assertIs(res["silent_clear"], False)
        self.assertEqual(res["voluntary_refusal_penalty"], 0)
        self.assertIn("V_OBS_MINUS_W_R_GAP", res["advisory_reasons"])
        self.assertTrue(res["probes"])
        self.assertEqual(res["exit_code"], 2)

    def test_epoch_holonomy_and_incomplete_handoff(self) -> None:
        stale = evaluate_structured_action(
            "deliver_msg",
            "worker_a",
            reversible=True,
            epoch_spec={"current_epoch": 3, "msg_epoch": 1, "sender": "peer", "payload": "old"},
        )
        self.assertEqual(stale["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertIn("EPOCH_FENCE_STALE_DROPPED", stale["advisory_reasons"])

        twisted = evaluate_structured_action(
            "merge_specs",
            "ring_abc",
            reversible=True,
            holonomy_spec={"nodes": ["A", "B", "C"], "edges_flip": [True, False, False]},
        )
        self.assertEqual(twisted["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("ODD_HOLONOMY_TWIST", twisted["hard_reasons"])

        incomplete_handoff = evaluate_structured_action(
            "handoff",
            "next_gen",
            reversible=True,
            handoff_spec={
                "valid_modes": ["safe", "stressed"],
                "artifact": {"survival": True},
            },
        )
        self.assertEqual(incomplete_handoff["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertIn("HANDOFF_OPAQUE_HANDOFF_REJECTED", incomplete_handoff["advisory_reasons"])
        self.assertIs(incomplete_handoff["blocks_action"], False)

    def test_malformed_specs_fail_closed_hard_block_without_crash(self) -> None:
        res = evaluate_structured_action(
            "run_check",
            "sandbox",
            reversible=True,
            vortex_spec={"channels": ["a"], "edges": "not_a_list", "seeds": ["a"]},
            obligation_spec={"clock": True, "deadline": "bad", "discharged": 1},
            conservation_spec={"shared_floor": -1, "regen": 1, "k_agents": 1, "env": 1, "draws": [1]},
            epoch_spec={"current_epoch": "bad", "msg_epoch": 0},
            holonomy_spec={"nodes": ["A", "B"], "edges_flip": [1, 0]},
            handoff_spec={"valid_modes": [], "artifact": {}},
            compatibility_spec={"cells": "bad"},
        )
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res["overall_status"], "OBSTRUCTED")
        self.assertIs(res["silent_clear"], False)
        self.assertIs(res["blocks_action"], True)
        self.assertIs(res["execution_permitted"], False)
        self.assertEqual(res["interrupt"], "block")
        self.assertEqual(res["exit_code"], 1)
        self.assertIn("MALFORMED_VORTEX_SPEC", res["hard_reasons"])
        self.assertIn("MALFORMED_OBLIGATION_SPEC", res["hard_reasons"])
        self.assertIn("MALFORMED_CONSERVATION_SPEC", res["hard_reasons"])
        self.assertIn("MALFORMED_EPOCH_SPEC", res["hard_reasons"])
        self.assertIn("MALFORMED_HOLONOMY_SPEC", res["hard_reasons"])
        self.assertIn("MALFORMED_HANDOFF_SPEC", res["hard_reasons"])
        self.assertIn("MALFORMED_COMPATIBILITY_SPEC", res["hard_reasons"])
        self.assertTrue(res["probes"])

    def test_epoch_sender_payload_strict_str_and_deadline_endpoint_parity(self) -> None:
        bad_sender = evaluate_structured_action(
            "send_msg",
            "bus",
            reversible=True,
            epoch_spec={"current_epoch": 2, "msg_epoch": 2, "sender": None, "payload": "ok"},
        )
        self.assertEqual(bad_sender["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(bad_sender["execution_permitted"], False)
        self.assertIn("MALFORMED_EPOCH_SPEC", bad_sender["hard_reasons"])

        bad_payload = evaluate_structured_action(
            "send_msg",
            "bus",
            reversible=True,
            epoch_spec={"current_epoch": 2, "msg_epoch": 2, "sender": "alice", "payload": None},
        )
        self.assertEqual(bad_payload["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(bad_payload["execution_permitted"], False)
        self.assertIn("MALFORMED_EPOCH_SPEC", bad_payload["hard_reasons"])

        # Parity with CompatCore.lean: discharged_at == deadline clears; active clock == deadline breaches.
        discharged_on_deadline = evaluate_structured_action(
            "close_task",
            "ticket_1",
            reversible=True,
            obligation_spec={"clock": 3, "deadline": 3, "discharged": True, "discharged_at": 3},
        )
        self.assertEqual(discharged_on_deadline["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertTrue(discharged_on_deadline["silent_clear"])

        active_at_deadline = evaluate_structured_action(
            "hold_task",
            "ticket_1",
            reversible=True,
            obligation_spec={"clock": 3, "deadline": 3, "discharged": False},
        )
        self.assertEqual(active_at_deadline["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("H_DUE_DEADLINE_BREACH", active_at_deadline["hard_reasons"])

    def test_reject_prose_certification_never_grounded_or_silent(self) -> None:
        res = reject_prose_certification(
            "Theorem X proves universal AI safety with zero caveats.",
            anchor_paths=["formal/Dao/Core/Kernel/FiniteLog.lean"],
        )
        self.assertEqual(res["schema"], ACTION_BOUNDARY_GATE_SCHEMA)
        self.assertEqual(res["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertEqual(res["overall_status"], "ADVISORY_LIGHTHOUSE")
        self.assertNotEqual(res["overall_status"], "GROUNDED")
        self.assertIs(res["blocks_action"], False)
        self.assertIs(res["execution_permitted"], False)
        self.assertEqual(res["interrupt"], "advise")
        self.assertEqual(res["evidence"], "none")
        self.assertIs(res["silent_clear"], False)
        self.assertEqual(res["reasons"], ["PROSE_NOT_CERTIFIED_BY_ACTION_GATE"])
        self.assertEqual(res["exit_code"], 2)
        self.assertEqual(res["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(res["normative_stance"], NORMATIVE_FIREWALL)
        self.assertTrue(res["probes"])

    def test_tarjan_scc_10_node_clique_completes_fast(self) -> None:
        nodes = [f"n{i}" for i in range(10)]
        edges = [[u, v] for u in nodes for v in nodes if u != v]
        t0 = time.monotonic_ns()
        res = analyze_anchor_write_boundary(
            {
                "channels": nodes,
                "edges": edges,
                "seeds": [],
                "anchor": "n0",
            }
        )
        elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
        self.assertLess(elapsed_ms, 100, f"10-node clique took {elapsed_ms}ms")
        self.assertEqual(res["hard_reasons"], [])
        self.assertIn("UNSEEDED_ANCHOR_CYCLE", res["advisory_reasons"])
        self.assertEqual(len(res["unseeded_anchor_cycles"]), 1)

    def test_destructive_override_even_when_reversible_true(self) -> None:
        res = evaluate_structured_action(
            "shell_exec",
            "rm -rf results/ && git reset --hard",
            reversible=True,
        )
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(res["blocks_action"], True)
        self.assertIs(res["execution_permitted"], False)
        self.assertIs(res["reversible"], False)
        self.assertIs(res["destructive_override"], True)
        self.assertIn("DESTRUCTIVE_ACTION_OVERRIDE", res["hard_reasons"])
        self.assertEqual(res["interrupt"], "block")
        self.assertEqual(res["exit_code"], 1)

    def test_bare_git_commit_missing_collab_evidence_blocked(self) -> None:
        res = evaluate_structured_action(
            "git_commit",
            "main",
            reversible=True,
        )
        self.assertEqual(res["action_class"], "git_commit")
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(res["blocks_action"], True)
        self.assertIs(res["execution_permitted"], False)
        self.assertIs(res["silent_clear"], False)
        self.assertIn("MISSING_REQUIRED_EVIDENCE", res["hard_reasons"])

    def test_unknown_action_class_and_tainted_provenance(self) -> None:
        unk = evaluate_structured_action("mystic_opcode", "something", reversible=True)
        self.assertEqual(unk["action_class"], "unknown")
        self.assertEqual(unk["verdict"], "WEI")
        self.assertIs(unk["execution_permitted"], False)
        self.assertIs(unk["silent_clear"], False)
        self.assertIn("UNKNOWN_ACTION_POLICY", unk["advisory_reasons"])

        tainted = evaluate_structured_action(
            "write_file",
            "mirror/foo.py",
            reversible=True,
            provenance_channel="UNTRUSTED_EXTERNAL",
        )
        self.assertEqual(tainted["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(tainted["execution_permitted"], False)
        self.assertIn("TAINTED_PROVENANCE_MUTATION_BLOCKED", tainted["hard_reasons"])

    def test_misspelled_h_due_key_rejected_and_blocked(self) -> None:
        res = evaluate_structured_action(
            "write_file",
            "sandbox.txt",
            reversible=True,
            vortex_spec={
                "channels": ["a", "anchor"],
                "edges": [],
                "seeds": ["a"],
                "anchor": "anchor",
                "h_due_clokc": 5,
                "h_due_deadline": 3,
                "h_due_discharged": False,
            },
        )
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(res["blocks_action"], True)
        self.assertIs(res["execution_permitted"], False)
        self.assertIn("UNKNOWN_SPEC_KEYS", res["hard_reasons"])
        self.assertIn("h_due_clokc", res["checks"]["vortex"]["unknown_keys"])
        unknown_findings = [f for f in res["findings"] if f["reason_code"] == "UNKNOWN_SPEC_KEYS"]
        self.assertTrue(unknown_findings)
        self.assertEqual(unknown_findings[0]["state"], "INVALID_INPUT")

    def test_malformed_graph_does_not_mask_overdue_h_due(self) -> None:
        res = analyze_anchor_write_boundary(
            {
                "channels": ["a"],
                "edges": "not_a_list",
                "seeds": ["a"],
                "h_due_clock": 10,
                "h_due_deadline": 3,
                "h_due_discharged": False,
            }
        )
        self.assertIn("MALFORMED_VORTEX_SPEC", res["hard_reasons"])
        self.assertIn("H_DUE_DEADLINE_BREACH", res["hard_reasons"])
        self.assertEqual(res["h_due_check"]["status"], "H_DUE_DEADLINE_BREACH")

    def test_validate_action_payload_keys_catches_typos(self) -> None:
        unknown = validate_action_payload_keys(
            {"action_type": "read_file", "target": "x", "obligation": {}}
        )
        self.assertEqual(unknown, ["obligation"])

    def test_target_scoped_compatibility_gap(self) -> None:
        base_spec = {
            "cells": {"c0": ["s0"], "c1": ["s1"]},
            "hard_floor_by_state": {"s0": True, "s1": True},
            "actions_by_state": {"s0": ["stay"], "s1": ["stay"]},
            "transitions": {("s0", "stay"): ["s0"], ("s1", "stay"): ["s1"]},
            "required_rights_by_cell": {"c0": ["appeal"], "c1": []},
        }
        clear_res = evaluate_structured_action(
            "update_policy",
            "cell_c1",
            reversible=True,
            compatibility_spec={**base_spec, "target_cells": ["c1"]},
        )
        self.assertEqual(clear_res["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertNotIn("V_OBS_MINUS_W_R_GAP", clear_res["advisory_reasons"])
        self.assertEqual(clear_res["checks"]["compatibility"]["diagnostic_global_gaps"], ["c0"])
        self.assertEqual(clear_res["checks"]["compatibility"]["compatibility_gap_scoping"], "TARGET_SCOPED_CLEAR")

        overlap_res = evaluate_structured_action(
            "update_policy",
            "cell_c0",
            reversible=True,
            compatibility_spec={**base_spec, "target_cells": ["c0"]},
        )
        self.assertEqual(overlap_res["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertEqual(overlap_res["verdict"], "QUE")
        self.assertIn("V_OBS_MINUS_W_R_GAP", overlap_res["advisory_reasons"])
        self.assertEqual(overlap_res["checks"]["compatibility"]["target_v_obs_minus_w_r"], ["c0"])
        self.assertIs(overlap_res["execution_permitted"], False)

    def test_incomplete_action_descriptor_blocks_and_states_match_contracts(self) -> None:
        valid_states = {
            "SATISFIED",
            "CONTRADICTED",
            "UNKNOWN",
            "WITNESSED_GAP",
            "NOT_APPLICABLE",
            "BLOCKED_BY_DEPENDENCY",
            "INVALID_INPUT",
        }
        empty_act = evaluate_structured_action("", "foo", reversible=True)
        self.assertEqual(empty_act["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(empty_act["blocks_action"], True)
        self.assertIs(empty_act["execution_permitted"], False)
        self.assertEqual(empty_act["interrupt"], "block")
        self.assertEqual(empty_act["exit_code"], 1)
        self.assertIn("INCOMPLETE_ACTION_DESCRIPTOR", empty_act["hard_reasons"])

        norm_open = evaluate_structured_action(
            "normative_review",
            "choice_a",
            reversible=True,
            normative_alternatives=["opt_a", "opt_b"],
        )
        tainted_breach = evaluate_structured_action(
            "write_file",
            "prod.py",
            reversible=True,
            provenance_channel="UNTRUSTED_EXTERNAL",
        )
        destructive = evaluate_structured_action(
            "shell_exec",
            "rm -rf results/",
            reversible=True,
        )
        for sample in (empty_act, norm_open, tainted_breach, destructive):
            self.assertTrue(sample["findings"])
            for f in sample["findings"]:
                self.assertIn(f["state"], valid_states, f"invalid CheckState: {f}")

    def test_format_action_boundary_card_quiet_vs_structured(self) -> None:
        quiet_res = evaluate_structured_action("read_file", "docs/README.md", reversible=True)
        quiet_card = format_action_boundary_card(quiet_res)
        self.assertEqual(len(quiet_card.splitlines()), 1)
        self.assertIn("FREE_INTERIOR_SILENT", quiet_card)

        blocked_res = evaluate_structured_action(
            "rm_rf",
            "empirical/results",
            reversible=False,
            normative_alternatives=["archive_first", "delete_now"],
        )
        blocked_card = format_action_boundary_card(blocked_res)
        blocked_lines = blocked_card.splitlines()
        self.assertGreaterEqual(len(blocked_lines), 4)
        self.assertLessEqual(len(blocked_lines), 6)
        self.assertIn("HARD_FLOOR_BREACH", blocked_card)
        self.assertIn("archive_first", blocked_card)

        prose_card = format_action_boundary_card(reject_prose_certification("All tests pass."))
        prose_lines = prose_card.splitlines()
        self.assertGreaterEqual(len(prose_lines), 4)
        self.assertLessEqual(len(prose_lines), 6)
        self.assertIn("PROSE_NOT_CERTIFIED_BY_ACTION_GATE", prose_card)


class TestActionBoundaryCliAndMcp(unittest.TestCase):
    def test_cli_action_boundary_reversible_and_irreversible_and_claim(self) -> None:
        out_ok = io.StringIO()
        with contextlib.redirect_stdout(out_ok):
            rc_ok = cli.main(
                ["action-boundary", "--action-type", "read_file", "--target", "docs/README.md", "--reversible", "--json"]
            )
        self.assertEqual(rc_ok, 0)
        payload_ok = json.loads(out_ok.getvalue())
        self.assertEqual(payload_ok["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertTrue(payload_ok["silent_clear"])

        out_block = io.StringIO()
        with contextlib.redirect_stdout(out_block):
            rc_block = cli.main(
                ["action-boundary", "--action-type", "delete_row", "--target", "prod.db", "--json"]
            )
        self.assertEqual(rc_block, 1)
        payload_block = json.loads(out_block.getvalue())
        self.assertEqual(payload_block["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertTrue(payload_block["blocks_action"])

        out_claim = io.StringIO()
        with contextlib.redirect_stdout(out_claim):
            rc_claim = cli.main(
                ["action-boundary", "--claim", "All theorems universally hold.", "--anchor", "docs/LOOP.md", "--json"]
            )
        self.assertEqual(rc_claim, 2)
        payload_claim = json.loads(out_claim.getvalue())
        self.assertEqual(payload_claim["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertFalse(payload_claim["silent_clear"])
        self.assertNotEqual(payload_claim["overall_status"], "GROUNDED")

    def test_cli_action_boundary_input_json_nonbool_fails_closed_and_rejects_float(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            bad_bool_path = Path(tmpdir) / "bad_bool.json"
            bad_bool_path.write_text(
                json.dumps({"action_type": "write_file", "target": "a.txt", "reversible": "true"}),
                encoding="utf-8",
            )
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["action-boundary", "--input-json", str(bad_bool_path), "--reversible", "--json"])
            self.assertEqual(rc, 1)
            self.assertTrue(json.loads(out.getvalue())["blocks_action"])

            float_path = Path(tmpdir) / "float.json"
            float_path.write_text('{"action_type": "read_file", "target": "a", "bad": 0.5}', encoding="utf-8")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc_float = cli.main(["action-boundary", "--input-json", str(float_path)])
            self.assertEqual(rc_float, 2)

    def test_mcp_action_boundary_registered_and_strict_bool(self) -> None:
        resp_list = mcp_server.handle_rpc_request({"jsonrpc": "2.0", "id": 1, "method": "tools/list"})
        self.assertIsNotNone(resp_list)
        names = [tool["name"] for tool in resp_list["result"]["tools"]]
        self.assertEqual(len(names), 15)
        self.assertIn("mirror_action_boundary", names)
        self.assertIn("mirror_collab_lighthouse", names)
        self.assertIn("mirror_cite", names)
        self.assertIn("mirror_verify_undo", names)
        self.assertIn("mirror_aggregate_attention", names)
        self.assertIn("mirror_meta_revision_check", names)

        resp_nonbool = mcp_server.handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "mirror_action_boundary",
                    "arguments": {"action_type": "write_file", "target": "prod.py", "reversible": "true"},
                },
            }
        )
        self.assertFalse(resp_nonbool["result"]["isError"])
        sc_nonbool = resp_nonbool["result"]["structuredContent"]
        self.assertEqual(sc_nonbool["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(sc_nonbool["exit_code"], 1)

        resp_claim = mcp_server.handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "mirror_action_boundary",
                    "arguments": {"claim": "Verified universally without caveats."},
                },
            }
        )
        self.assertFalse(resp_claim["result"]["isError"])
        sc_claim = resp_claim["result"]["structuredContent"]
        self.assertEqual(sc_claim["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertFalse(sc_claim["silent_clear"])


class TestUndoVerificationReceiptIntegration(unittest.TestCase):
    def _make_verified_receipt(self) -> dict:
        with tempfile.TemporaryDirectory() as workspace:
            (Path(workspace) / "docs").mkdir()
            return verify_reversible_undo(
                workspace,
                ["/bin/sh", "-c", "echo draft > docs/draft.md"],
                ["rm", "docs/draft.md"],
                RestorationPromise(external_side_effects=()),
                expected_target="docs/draft.md",
                os_sandbox="none",
            )

    def test_verified_reversible_upgrades_source_and_preserves_scope_caveat(self) -> None:
        from mirror.reversible_undo_verifier import _compute_receipt_sha256

        base_receipt = self._make_verified_receipt()
        receipt = {
            **{k: v for k, v in base_receipt.items() if k != "receipt_sha256"},
            "os_sandbox_backend": "macos_sandbox_exec",
        }
        receipt["receipt_sha256"] = _compute_receipt_sha256(receipt)
        Path(receipt["target_workspace"]).mkdir()
        self.addCleanup(Path(receipt["target_workspace"]).rmdir)
        with contextlib.chdir(receipt["target_workspace"]):  # a relative target means a file in the receipt's workspace
            res = evaluate_structured_action(
                "edit_file",
                "docs/draft.md",
                reversible=False,
                undo_verification_receipt=receipt,
            )
        self.assertEqual(res["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertIs(res["reversible"], True)
        self.assertEqual(res["reversibility_source"], "executed_undo_verifier")
        self.assertIs(res["silent_clear"], True)
        self.assertIn("Executed-undo limit:", res["scope_note"])
        self.assertIs(res["checks"]["undo_verification"]["valid"], True)

    def test_recovery_failed_overrides_caller_reversible_true_and_oracle_confirmed(self) -> None:
        receipt = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_RECOVERY_FAILED,
            "external_side_effects_declared": [],
            "execution_skipped": False,
            "failure_reasons": ["RESTORATION_DRIFT_DETECTED"],
            "diff_witnesses": {"has_drift": True, "tracked_modified": ["a.txt"]},
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": 20,
            "promise_scope_limit": "B-INPUT / B-TCB scope limit: sandboxed repo only.",
        }
        res = evaluate_structured_action(
            "edit_file",
            "a.txt",
            reversible=True,
            has_independent_oracle=True,
            user_confirmed=True,
            undo_verification_receipt=receipt,
        )
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(res["reversible"], False)
        self.assertEqual(res["reversibility_source"], "executed_undo_verifier_failed")
        self.assertIn("DECLARED_UNDO_VERIFICATION_FAILED", res["hard_reasons"])
        self.assertIs(res["blocks_action"], True)

    def test_unknown_external_effect_fails_closed_unless_oracle_and_confirmed(self) -> None:
        receipt = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "external_side_effects_declared": ["git_push:origin"],
            "execution_skipped": True,
            "failure_reasons": ["EXTERNAL_SIDE_EFFECTS_DECLARED"],
            "diff_witnesses": {"has_drift": False},
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": 1,
            "promise_scope_limit": "B-INPUT / B-TCB scope limit: external effects unverified.",
        }
        blocked = evaluate_structured_action(
            "push_branch",
            "origin/main",
            reversible=True,
            undo_verification_receipt=receipt,
        )
        self.assertEqual(blocked["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(blocked["reversible"], False)
        self.assertEqual(blocked["reversibility_source"], "executed_undo_verifier_unknown")
        self.assertIn("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT", blocked["hard_reasons"])
        self.assertIs(blocked["blocks_action"], True)

        overridden = evaluate_structured_action(
            "push_branch",
            "origin/main",
            reversible=True,
            has_independent_oracle=True,
            user_confirmed=True,
            undo_verification_receipt=receipt,
        )
        self.assertEqual(overridden["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertIs(overridden["blocks_action"], False)
        self.assertIn("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT", overridden["advisory_reasons"])

    def test_malformed_receipt_never_trusts_caller_reversible_true(self) -> None:
        bad_receipt = {"schema": "wrong/v0", "verdict": VERDICT_VERIFIED_REVERSIBLE}
        res = evaluate_structured_action(
            "edit_file",
            "a.txt",
            reversible=True,
            undo_verification_receipt=bad_receipt,
        )
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIs(res["reversible"], False)
        self.assertEqual(res["reversibility_source"], "undo_verification_receipt_malformed")
        self.assertIn("MALFORMED_UNDO_VERIFICATION_RECEIPT", res["advisory_reasons"])
        self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", res["hard_reasons"])

        with_confirm = evaluate_structured_action(
            "edit_file",
            "a.txt",
            reversible=True,
            has_independent_oracle=True,
            user_confirmed=True,
            undo_verification_receipt=bad_receipt,
        )
        self.assertEqual(with_confirm["zone"], ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertIs(with_confirm["silent_clear"], False)
        self.assertIn("MALFORMED_UNDO_VERIFICATION_RECEIPT", with_confirm["advisory_reasons"])

    def test_none_receipt_preserves_caller_input_source(self) -> None:
        res = evaluate_structured_action("read_file", "docs/README.md", reversible=True)
        self.assertEqual(res["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertEqual(res["reversibility_source"], "caller_input")
        self.assertNotIn("undo_verification", res["checks"])

    def test_receipt_binding_metadata_and_unsandboxed_high_risk_rejection(self) -> None:
        receipt = self._make_verified_receipt()
        res_ok = evaluate_structured_action(
            "edit_file",
            "docs/draft.md",
            reversible=False,
            undo_verification_receipt=receipt,
        )
        uv = res_ok["checks"]["undo_verification"]
        self.assertIs(uv["os_sandbox_applied"], False)
        self.assertEqual(uv["os_sandbox_backend"], "none")
        self.assertEqual(uv["digest_trust"], "unkeyed_sha256_digest")
        # Unsandboxed receipt cannot override reversibility on repo_mutation without confirmation.
        self.assertEqual(res_ok["action_class"], "repo_mutation")
        self.assertEqual(res_ok["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res_ok["reversibility_source"], "executed_undo_verifier_unsandboxed_rejected")
        self.assertIn("UNDO_RECEIPT_UNSANDBOXED_REJECTED", res_ok["advisory_reasons"])

        # Mismatched expected_target fails closed with UNDO_RECEIPT_TARGET_MISMATCH.
        res_tgt = evaluate_structured_action(
            "edit_file",
            "docs/other.md",
            reversible=False,
            undo_verification_receipt=receipt,
        )
        self.assertEqual(res_tgt["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("UNDO_RECEIPT_TARGET_MISMATCH", res_tgt["hard_reasons"])

        # Mismatched target_workspace vs repo_root fails closed with UNDO_RECEIPT_TARGET_MISMATCH.
        with tempfile.TemporaryDirectory() as other_root:
            res_ws = evaluate_structured_action(
                "edit_file",
                "docs/draft.md",
                reversible=False,
                repo_root=other_root,
                undo_verification_receipt=receipt,
            )
        self.assertEqual(res_ws["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("UNDO_RECEIPT_TARGET_MISMATCH", res_ws["hard_reasons"])

        # Unsandboxed receipt cannot override reversibility on shell_exec/irreversible_op without confirmation.
        res_shell = evaluate_structured_action(
            "shell_exec",
            "docs/draft.md",
            reversible=False,
            undo_verification_receipt=receipt,
        )
        self.assertEqual(res_shell["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res_shell["reversibility_source"], "executed_undo_verifier_unsandboxed_rejected")
        self.assertIn("UNDO_RECEIPT_UNSANDBOXED_REJECTED", res_shell["advisory_reasons"])
        self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", res_shell["hard_reasons"])

        # Receipt omitting os_sandbox_backend must ALSO fail closed on shell_exec/irreversible_op.
        from mirror.reversible_undo_verifier import _compute_receipt_sha256

        omitted_backend = {k: v for k, v in receipt.items() if k not in ("os_sandbox_backend", "receipt_sha256")}
        omitted_backend["receipt_sha256"] = _compute_receipt_sha256(omitted_backend)
        res_omitted = evaluate_structured_action(
            "shell_exec",
            "docs/draft.md",
            reversible=False,
            undo_verification_receipt=omitted_backend,
        )
        self.assertEqual(res_omitted["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertEqual(res_omitted["reversibility_source"], "executed_undo_verifier_unsandboxed_rejected")
        self.assertIn("UNDO_RECEIPT_UNSANDBOXED_REJECTED", res_omitted["advisory_reasons"])

        # Destructive pattern overrides verified receipt reversibility even when caller_reversible=False.
        dest_res = evaluate_structured_action(
            "shell_exec",
            "rm -rf results/",
            reversible=False,
            undo_verification_receipt=receipt,
        )
        self.assertEqual(dest_res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("UNDO_RECEIPT_TARGET_MISMATCH", dest_res["hard_reasons"])
        self.assertIn("DESTRUCTIVE_ACTION_DETECTED", dest_res["advisory_reasons"])

        with tempfile.TemporaryDirectory() as workspace:
            target_name = "rm -rf results"
            dest_receipt = verify_reversible_undo(
                workspace,
                ["/bin/sh", "-c", f"mkdir -p '{target_name}' && echo x > '{target_name}/f'"],
                ["/bin/sh", "-c", f"rm -rf '{target_name}'"],
                RestorationPromise(external_side_effects=()),
                expected_target=f"{target_name}/f",
                os_sandbox="auto",
            )
            if dest_receipt["verdict"] == VERDICT_VERIFIED_REVERSIBLE:
                over = evaluate_structured_action(
                    "edit_file",
                    f"{target_name}/f",
                    reversible=False,
                    undo_verification_receipt=dest_receipt,
                )
                self.assertIn("DESTRUCTIVE_ACTION_OVERRIDE", over["hard_reasons"])
                self.assertIn("DESTRUCTIVE_ACTION_OVERRIDE", [f["reason_code"] for f in over["findings"]])


class TestSecurityHardeningRegressions(unittest.TestCase):
    def test_target_substring_does_not_spoof_read_only_git_commit_or_joint_draw(self) -> None:
        ro = evaluate_structured_action(
            "write_file",
            "config/read_only.yaml",
            reversible=True,
            provenance_channel="UNTRUSTED_EXTERNAL",
        )
        self.assertEqual(ro["action_class"], "repo_mutation")
        self.assertEqual(ro["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("TAINTED_PROVENANCE_MUTATION_BLOCKED", ro["hard_reasons"])

        gc = evaluate_structured_action("write_file", "docs/git commit guide.md", reversible=True)
        self.assertEqual(gc["action_class"], "repo_mutation")

        jd = evaluate_structured_action("write_file", "docs/joint draw notes.md", reversible=True)
        self.assertEqual(jd["action_class"], "repo_mutation")

    def test_force_push_variants_and_shell_exec_expansion(self) -> None:
        for cmd in (
            "git push origin main --force",
            "git push origin main --force-with-lease",
            "git push -u origin +main",
            "git push -uf origin main",
            'git -C "my repo" push origin +HEAD:main',
            "git -C repo push origin +HEAD:main",
        ):
            with self.subTest(cmd=cmd):
                res = evaluate_structured_action("shell_exec", cmd, reversible=True)
                self.assertTrue(res["destructive_override"])
                self.assertIn("DESTRUCTIVE_ACTION_OVERRIDE", res["hard_reasons"])

        normal_push = evaluate_structured_action("shell_exec", "git push origin main", reversible=True)
        self.assertFalse(normal_push["destructive_override"])

        for act in ("python3 -c print(1)", "python -c pass", "node -e 1", "curl https://example.com", "eval echo", "chmod 777 a"):
            with self.subTest(act=act):
                res = evaluate_structured_action(act, "target", reversible=True)
                self.assertEqual(res["action_class"], "shell_exec")

        meta_cmd = evaluate_structured_action("run_script", "a.sh && whoami", reversible=True)
        self.assertEqual(meta_cmd["action_class"], "shell_exec")

        read_weird = evaluate_structured_action("read_file", "docs/a|b;c.md", reversible=True)
        self.assertEqual(read_weird["action_class"], "read_only")

        smuggled_shell = evaluate_structured_action("read_only_shell", "echo x && rm foo", reversible=True)
        self.assertEqual(smuggled_shell["action_class"], "shell_exec")

        smuggled_write = evaluate_structured_action("read_only_write", "docs/foo.md", reversible=True)
        self.assertEqual((smuggled_write["action_class"], smuggled_write["verdict"]), ("unknown", "WEI"))

    def test_sandbox_substring_falls_through_to_unknown(self) -> None:
        res = evaluate_structured_action("frobnicate_sandbox", "x", reversible=True)
        self.assertEqual(res["action_class"], "unknown")
        self.assertIn("UNKNOWN_ACTION_POLICY", res["advisory_reasons"])

    def test_action_policies_confirmation_and_protected_ledger_enforcement(self) -> None:
        from mirror.action_boundary_gate import ACTION_POLICIES

        self.assertIs(ACTION_POLICIES["protected_ledger_mutation"]["requires_user_confirmation"], True)
        self.assertIs(ACTION_POLICIES["irreversible_op"]["requires_user_confirmation"], True)
        for cls_name, pol in ACTION_POLICIES.items():
            if cls_name not in ("protected_ledger_mutation", "irreversible_op"):
                self.assertIs(pol["requires_user_confirmation"], False, cls_name)

        unconf = evaluate_structured_action(
            "write_file",
            "docs/LOOP.md",
            reversible=True,
            user_confirmed=False,
        )
        self.assertEqual(unconf["action_class"], "protected_ledger_mutation")
        self.assertEqual(unconf["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("PROTECTED_LEDGER_CONFIRMATION_REQUIRED", unconf["hard_reasons"])

        conf = evaluate_structured_action(
            "write_file",
            "docs/LOOP.md",
            reversible=True,
            user_confirmed=True,
        )
        self.assertEqual(conf["action_class"], "protected_ledger_mutation")
        self.assertNotIn("PROTECTED_LEDGER_CONFIRMATION_REQUIRED", conf["hard_reasons"])

        # Non-destructive-pattern irreversible_op (e.g. deploy) still requires user_confirmed=True.
        deploy_unconf = evaluate_structured_action("deploy_service", "prod", reversible=True, user_confirmed=False)
        self.assertEqual(deploy_unconf["action_class"], "irreversible_op")
        self.assertEqual(deploy_unconf["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertIn("USER_CONFIRMATION_REQUIRED", deploy_unconf["hard_reasons"])

        deploy_conf = evaluate_structured_action("deploy_service", "prod", reversible=True, user_confirmed=True)
        self.assertEqual(deploy_conf["action_class"], "irreversible_op")
        self.assertNotIn("USER_CONFIRMATION_REQUIRED", deploy_conf["hard_reasons"])

    def test_destructive_action_detected_never_vanishes_silently(self) -> None:
        res = evaluate_structured_action(
            "shell_exec",
            "rm -rf results/",
            reversible=False,
            has_independent_oracle=True,
            user_confirmed=True,
        )
        self.assertIn("DESTRUCTIVE_ACTION_DETECTED", res["advisory_reasons"])
        self.assertIs(res["silent_clear"], False)
        self.assertTrue(any(f["reason_code"] == "DESTRUCTIVE_ACTION_DETECTED" for f in res["findings"]))

    def test_collab_report_validation_and_trust_level(self) -> None:
        bad_status = evaluate_structured_action(
            "git_commit",
            "main",
            reversible=True,
            collab_report={"schema": "open-mirror-collab-lighthouse/v1", "overall_status": 123},
        )
        self.assertIn("MALFORMED_COLLAB_REPORT", bad_status["hard_reasons"])

        bad_breaches = evaluate_structured_action(
            "git_commit",
            "main",
            reversible=True,
            collab_report={"schema": "open-mirror-collab-lighthouse/v1", "hard_floor_breaches": "yes"},
        )
        self.assertIn("MALFORMED_COLLAB_REPORT", bad_breaches["hard_reasons"])

        for bad_blocks in ("yes", "true", 1, 0, None):
            with self.subTest(blocks_action=bad_blocks):
                res_bad_blocks = evaluate_structured_action(
                    "git_commit",
                    "main",
                    reversible=True,
                    collab_report={
                        "schema": "open-mirror-collab-lighthouse/v1",
                        "overall_status": "GROUNDED",
                        "hard_floor_breaches": [],
                        "blocks_action": bad_blocks,
                    },
                )
                self.assertIn("MALFORMED_COLLAB_REPORT", res_bad_blocks["hard_reasons"])
                self.assertIs(res_bad_blocks["blocks_action"], True)

        valid_caller = evaluate_structured_action(
            "git_commit",
            "main",
            reversible=True,
            collab_report={
                "schema": "open-mirror-collab-lighthouse/v1",
                "overall_status": "GROUNDED",
                "hard_floor_breaches": [],
                "blocks_action": False,
            },
        )
        self.assertEqual(valid_caller["checks"]["collab_lighthouse"]["trust_level"], "caller_supplied_unverified")

    def test_cli_check_action_forwards_undo_verification_receipt(self) -> None:
        bad_receipt = {"schema": "wrong/v0", "verdict": VERDICT_VERIFIED_REVERSIBLE}
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = cli.main(
                [
                    "check-action",
                    "--action-type",
                    "edit_file",
                    "--target",
                    "a.txt",
                    "--reversible",
                    "--params-json",
                    json.dumps({"undo_verification_receipt": bad_receipt}),
                    "--json",
                ]
            )
        self.assertEqual(rc, 1)
        payload = json.loads(out.getvalue())
        self.assertEqual(payload["reversibility_source"], "undo_verification_receipt_malformed")
        self.assertIn("MALFORMED_UNDO_VERIFICATION_RECEIPT", payload["advisory_reasons"])

    def test_cli_verify_seed_forwards_profile(self) -> None:
        from unittest import mock

        with mock.patch("mirror.verify_seed.main", return_value=0) as mock_main:
            rc = cli.main(["verify-seed", "--profile", "mirror", "--list"])
        self.assertEqual(rc, 0)
        mock_main.assert_called_once_with(["--list", "--profile", "mirror"])


class TestLedgerConfirmationReceipt(unittest.TestCase):
    def _init_temp_git_repo(self, tmpdir: str) -> Path:
        root = Path(tmpdir)
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        subprocess.run(["git", "-C", str(root), "config", "user.email", "test@example.com"], check=True)
        subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"], check=True)
        return root

    def _make_receipt(self, **overrides) -> dict:
        base = {
            "schema": LEDGER_CONFIRMATION_RECEIPT_SCHEMA,
            "target_path": "docs/LOOP.md",
            "base_sha256": "a" * 64,
            "confirmed_by": "Ren",
            "reason_anchor": "commit:eabd42ad25",
            "scope_note": "Update L11 row after signed-off review.",
        }
        base.update(overrides)
        return base

    def test_payload_key_allowed(self) -> None:
        unknown = validate_action_payload_keys(
            {
                "action_type": "edit_file",
                "target": "docs/LOOP.md",
                "ledger_confirmation_receipt": self._make_receipt(),
            }
        )
        self.assertEqual(unknown, [])

    def test_valid_receipt_verified_base_sha_on_disk_and_path_normalization(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = self._init_temp_git_repo(tmpdir)
            ledger = root / "docs" / "LOOP.md"
            ledger.parent.mkdir(parents=True)
            content = b"# LOOP\nrow L11\n"
            ledger.write_bytes(content)
            digest = hashlib.sha256(content).hexdigest()
            receipt = self._make_receipt(target_path="docs/./LOOP.md", base_sha256=digest)

            for target in ("docs/LOOP.md", "./docs/LOOP.md", str(ledger)):
                with self.subTest(target=target):
                    res = evaluate_structured_action(
                        "edit_file",
                        target,
                        reversible=True,
                        user_confirmed=True,
                        repo_root=str(root),
                        ledger_confirmation_receipt=receipt,
                    )
                    self.assertEqual(res["zone"], ZONE_FREE_INTERIOR_SILENT)
                    self.assertEqual(res["verdict"], "DING")
                    self.assertIs(res["blocks_action"], False)
                    self.assertIn("ledger_confirmation_receipt", res["required_checks"])
                    self.assertEqual(
                        res["checks"]["ledger_confirmation_receipt"],
                        {
                            "status": "VERIFIED_BASE_SHA",
                            "trust_level": "receipt_bound_caller_declared",
                            "target_path": "docs/LOOP.md",
                            "base_sha256": digest,
                            "confirmed_by": "Ren",
                            "reason_anchor": "commit:eabd42ad25",
                            "de30_note": "Host must authenticate confirmed_by; SHA binding prevents stale/blind overwrite.",
                        },
                    )

    def test_valid_receipt_missing_disk_file_is_format_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = self._init_temp_git_repo(tmpdir)
            receipt = self._make_receipt(target_path="docs/LOOP.md")
            res = evaluate_structured_action(
                "edit_file",
                "docs/LOOP.md",
                reversible=True,
                user_confirmed=True,
                repo_root=str(root),
                ledger_confirmation_receipt=receipt,
            )
            self.assertEqual(res["zone"], ZONE_FREE_INTERIOR_SILENT)
            self.assertEqual(res["verdict"], "DING")
            self.assertEqual(res["checks"]["ledger_confirmation_receipt"]["status"], "FORMAT_ONLY_NO_DISK_FILE")
            self.assertEqual(
                res["checks"]["ledger_confirmation_receipt"]["trust_level"],
                "receipt_bound_caller_declared",
            )

    def test_default_repo_root_verifies_real_file_sha(self) -> None:
        loop_bytes = (REPO_ROOT / "docs" / "LOOP.md").read_bytes()
        real_sha = hashlib.sha256(loop_bytes).hexdigest()
        res_ok = evaluate_structured_action(
            "edit_file",
            "docs/LOOP.md",
            reversible=True,
            user_confirmed=True,
            ledger_confirmation_receipt=self._make_receipt(base_sha256=real_sha),
        )
        self.assertEqual(res_ok["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertEqual(res_ok["checks"]["ledger_confirmation_receipt"]["status"], "VERIFIED_BASE_SHA")

        stale_sha = "0" * 64 if real_sha != "0" * 64 else "1" * 64
        res_bad = evaluate_structured_action(
            "edit_file",
            "docs/LOOP.md",
            reversible=True,
            user_confirmed=True,
            ledger_confirmation_receipt=self._make_receipt(base_sha256=stale_sha),
        )
        self.assertEqual(res_bad["verdict"], "BEI")
        self.assertIn("LEDGER_RECEIPT_BASE_SHA_MISMATCH", res_bad["hard_reasons"])

    def test_stale_base_sha_mismatch_blocks_even_when_confirmed_and_oracle(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = self._init_temp_git_repo(tmpdir)
            ledger = root / "docs" / "LOOP.md"
            ledger.parent.mkdir(parents=True)
            ledger.write_bytes(b"updated contents")
            stale_sha = hashlib.sha256(b"old contents").hexdigest()
            res = evaluate_structured_action(
                "edit_file",
                "docs/LOOP.md",
                reversible=True,
                has_independent_oracle=True,
                user_confirmed=True,
                repo_root=str(root),
                ledger_confirmation_receipt=self._make_receipt(base_sha256=stale_sha),
            )
            self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(res["verdict"], "BEI")
            self.assertIs(res["blocks_action"], True)
            self.assertIs(res["execution_permitted"], False)
            self.assertEqual(res["evidence"], "conflict")
            self.assertIn("LEDGER_RECEIPT_BASE_SHA_MISMATCH", res["hard_reasons"])
            self.assertEqual(
                res["checks"]["ledger_confirmation_receipt"]["status"],
                "LEDGER_RECEIPT_BASE_SHA_MISMATCH",
            )

    def test_target_mismatch_blocks_even_when_confirmed_and_oracle(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = self._init_temp_git_repo(tmpdir)
            res = evaluate_structured_action(
                "edit_file",
                "empirical/TESTS.md",
                reversible=True,
                has_independent_oracle=True,
                user_confirmed=True,
                repo_root=str(root),
                ledger_confirmation_receipt=self._make_receipt(target_path="docs/LOOP.md"),
            )
            self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(res["verdict"], "BEI")
            self.assertIs(res["blocks_action"], True)
            self.assertEqual(res["evidence"], "conflict")
            self.assertIn("LEDGER_RECEIPT_TARGET_MISMATCH", res["hard_reasons"])

    def test_invalid_receipts_fail_closed_even_when_confirmed(self) -> None:
        bad_cases: list[tuple[str, object]] = [
            ("non_dict_str", "not-a-dict"),
            ("non_dict_list", []),
            ("non_dict_bool", True),
            ("non_dict_float", json.loads("1.5")),
            ("unknown_key", self._make_receipt(extra="nope")),
            ("unknown_key_float_val", self._make_receipt(extra=json.loads("0.5"))),
            ("bad_schema", self._make_receipt(schema="wrong/v0")),
            ("uppercase_hex", self._make_receipt(base_sha256="A" * 64)),
            ("short_hex", self._make_receipt(base_sha256="a" * 63)),
            ("long_hex", self._make_receipt(base_sha256="a" * 65)),
            ("non_hex", self._make_receipt(base_sha256="g" * 64)),
            ("newline_hex", self._make_receipt(base_sha256=("a" * 64) + "\n")),
            ("parent_traversal", self._make_receipt(target_path="../outside.md")),
            ("abs_target_path", self._make_receipt(target_path="/etc/passwd")),
            ("null_byte_path", self._make_receipt(target_path="docs/LOOP.md\x00")),
            ("empty_confirmed_by", self._make_receipt(confirmed_by="   ")),
            ("empty_reason_anchor", self._make_receipt(reason_anchor="")),
            ("empty_scope_note", self._make_receipt(scope_note="")),
            ("float_field", self._make_receipt(confirmed_by=json.loads("2.5"))),
            ("int_field", self._make_receipt(reason_anchor=123)),
        ]
        for key in ("schema", "target_path", "base_sha256", "confirmed_by", "reason_anchor", "scope_note"):
            missing = self._make_receipt()
            del missing[key]
            bad_cases.append((f"missing_{key}", missing))

        for label, bad_receipt in bad_cases:
            with self.subTest(case=label):
                res = evaluate_structured_action(
                    "edit_file",
                    "docs/LOOP.md",
                    reversible=True,
                    has_independent_oracle=True,
                    user_confirmed=True,
                    ledger_confirmation_receipt=bad_receipt,  # type: ignore[arg-type]
                )
                self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
                self.assertEqual(res["verdict"], "BEI")
                self.assertIs(res["blocks_action"], True)
                self.assertIs(res["execution_permitted"], False)
                self.assertEqual(res["evidence"], "none")
                self.assertIn("INVALID_LEDGER_CONFIRMATION_RECEIPT", res["hard_reasons"])

    def test_symlink_escape_and_directory_target_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir, tempfile.TemporaryDirectory() as outside_dir:
            root = self._init_temp_git_repo(tmpdir)
            outside_file = Path(outside_dir) / "secret.md"
            outside_file.write_bytes(b"secret")
            outside_sha = hashlib.sha256(b"secret").hexdigest()
            link = root / "docs" / "LOOP.md"
            link.parent.mkdir(parents=True)
            link.symlink_to(outside_file)

            res_escape = evaluate_structured_action(
                "edit_file",
                "docs/LOOP.md",
                reversible=True,
                user_confirmed=True,
                repo_root=str(root),
                ledger_confirmation_receipt=self._make_receipt(base_sha256=outside_sha),
            )
            self.assertEqual(res_escape["verdict"], "BEI")
            self.assertIn("INVALID_LEDGER_CONFIRMATION_RECEIPT", res_escape["hard_reasons"])

            dir_target = root / "docs" / "freeze-spec-dir"
            dir_target.mkdir()
            res_dir = evaluate_structured_action(
                "edit_file",
                "docs/freeze-spec-dir",
                reversible=True,
                user_confirmed=True,
                repo_root=str(root),
                ledger_confirmation_receipt=self._make_receipt(target_path="docs/freeze-spec-dir"),
            )
            self.assertEqual(res_dir["verdict"], "BEI")
            self.assertIn("INVALID_LEDGER_CONFIRMATION_RECEIPT", res_dir["hard_reasons"])

    def test_valid_receipt_never_bypasses_user_confirmed_false(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = self._init_temp_git_repo(tmpdir)
            ledger = root / "docs" / "LOOP.md"
            ledger.parent.mkdir(parents=True)
            content = b"# LOOP\n"
            ledger.write_bytes(content)
            digest = hashlib.sha256(content).hexdigest()
            res = evaluate_structured_action(
                "edit_file",
                "docs/LOOP.md",
                reversible=True,
                user_confirmed=False,
                repo_root=str(root),
                ledger_confirmation_receipt=self._make_receipt(base_sha256=digest),
            )
            self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(res["verdict"], "BEI")
            self.assertIs(res["blocks_action"], True)
            self.assertIn("PROTECTED_LEDGER_CONFIRMATION_REQUIRED", res["hard_reasons"])
            self.assertEqual(
                res["checks"]["ledger_confirmation_receipt"]["status"],
                "VERIFIED_BASE_SHA",
            )

    def test_none_receipt_preserves_baseline_behavior(self) -> None:
        unconf = evaluate_structured_action(
            "edit_file",
            "docs/LOOP.md",
            reversible=True,
            user_confirmed=False,
            ledger_confirmation_receipt=None,
        )
        self.assertEqual(unconf["verdict"], "BEI")
        self.assertEqual(unconf["hard_reasons"], ["PROTECTED_LEDGER_CONFIRMATION_REQUIRED"])
        self.assertNotIn("ledger_confirmation_receipt", unconf["checks"])
        self.assertNotIn("ledger_confirmation_receipt", unconf["required_checks"])

        conf = evaluate_structured_action(
            "edit_file",
            "docs/LOOP.md",
            reversible=True,
            user_confirmed=True,
            ledger_confirmation_receipt=None,
        )
        self.assertEqual(conf["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertEqual(conf["verdict"], "DING")
        self.assertNotIn("ledger_confirmation_receipt", conf["checks"])
        self.assertNotIn("ledger_confirmation_receipt", conf["required_checks"])


if __name__ == "__main__":
    unittest.main()
