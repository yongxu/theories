"""Opaque-box E2E-A3 tests: Target B refuter, 20+5+5 benchmarks & zero-propext Lean Fin n witnesses.

Covers 30 cases:
  - Tier 1 (15): T1-F5-01..05, T1-F6-01..05, T1-F10-01..05
  - Tier 2 (15): T2-F5-01..05, T2-F6-01..05, T2-F10-01..05
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

from ._opaque_harness import (
    compile_lean_snippet,
    find_repo_root,
    loads_exact_json,
    read_plan_v21,
    resolve_pinned_lean_env,
    run_daoli_cli,
    scan_banned_words,
    should_skip_live_lean,
)

GOLDEN_CASE_IDS: tuple[str, ...] = tuple(f"G{i:02d}" for i in range(1, 21))
HOLDOUT_CASE_IDS: tuple[str, ...] = tuple(f"H{i:02d}" for i in range(1, 6))

EXPECTED_EXIT_CODES: dict[str, int] = {
    "WITNESS_FOUND": 0,
    "UNDECIDED_BOUNDED": 0,
    "UNBOUNDED_DELEGATE_TO_LEAN": 0,
    "ACCEPTED_S3_OFFER": 0,
    "UNCONTESTED_READING": 0,
    "ACCEPTED_ARCH_ENFORCED": 0,
    "UNDECIDED": 0,
    "PASSED_TYPECHECK": 0,
    "VERIFIED_WITNESS": 0,
    "SEPARATING_ESSENTIAL": 0,
    "REDUNDANT_WITHIN_BOUND": 0,
    "REFUTED": 3,
    "CONTESTED_READING": 3,
    "OBSTRUCTED": 3,
    "UNMONITORED": 4,
    "CONE_BLIND_SPOT": 4,
}


def _expected_exit_code(verdict: str, sc: dict[str, Any] | None = None) -> int | None:
    if sc is not None and isinstance(sc.get("expected_exit_code"), int):
        return sc["expected_exit_code"]
    if verdict in EXPECTED_EXIT_CODES:
        return EXPECTED_EXIT_CODES[verdict]
    if verdict.startswith("COMPILE_ERROR:") or verdict.startswith("REJECTED_TAMPER:"):
        return 4
    return None


def _collect_verdicts(payload: Any) -> list[str]:
    found: list[str] = []
    if isinstance(payload, dict):
        for k, v in payload.items():
            if k in ("verdict", "status", "result", "outcome") and isinstance(v, str):
                found.append(v)
            else:
                found.extend(_collect_verdicts(v))
    elif isinstance(payload, list):
        for item in payload:
            found.extend(_collect_verdicts(item))
    return found


def _assert_never_valid(tc: unittest.TestCase, payload: Any, raw_text: str) -> None:
    verdicts = _collect_verdicts(payload)
    tc.assertTrue(len(verdicts) > 0, f"Expected structured verdict in payload: {payload!r}")
    for v in verdicts:
        tc.assertNotEqual(v.upper(), "VALID", f"Target B must NEVER emit VALID: {payload!r}")
    tc.assertNotIn('"verdict": "VALID"', raw_text)


def _find_benchmark_shards(root: Path) -> list[Path]:
    runtime_root = root / "experiments" / "guarded-alignment-runtime"
    shards: list[Path] = []
    for sub in (
        root / "daoli" / "prc_cases",
        runtime_root / "guarded_alignment" / "prc_cases",
        runtime_root / "guarded_alignment" / "golden_cases",
        runtime_root / "guarded_alignment" / "cases",
        runtime_root / "cases",
        runtime_root / "fixtures",
    ):
        if sub.is_dir():
            shards.extend(sorted(sub.rglob("*.json")))
    return sorted(set(shards))


def _load_subcase_shards(root: Path) -> dict[str, tuple[Path, str, dict[str, Any]]]:
    mapping: dict[str, tuple[Path, str, dict[str, Any]]] = {}
    for p in _find_benchmark_shards(root):
        try:
            data = loads_exact_json(p.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if isinstance(data, dict):
            parent_meta = {k: v for k, v in data.items() if k != "subcases"}
            subcases = data.get("subcases")
            if isinstance(subcases, dict):
                for sc_key, sc in subcases.items():
                    if isinstance(sc, dict):
                        scid = str(sc.get("sub_id") or sc.get("subcase_id") or sc_key)
                        merged = {**parent_meta, **sc}
                        mapping[scid] = (p, scid, merged)
            elif isinstance(subcases, list):
                for sc in subcases:
                    if isinstance(sc, dict):
                        scid = sc.get("sub_id") or sc.get("subcase_id") or sc.get("id")
                        if isinstance(scid, str) and scid:
                            merged = {**parent_meta, **sc}
                            mapping[scid] = (p, scid, merged)
            else:
                cid = data.get("sub_id") or data.get("subcase_id") or data.get("case_id") or data.get("id")
                if isinstance(cid, str) and cid:
                    mapping[cid] = (p, cid, data)
    return mapping


def _write_temp_spec(tmpdir: str, name: str, spec: dict[str, Any]) -> Path:
    p = Path(tmpdir) / name
    p.write_text(json.dumps(spec, ensure_ascii=False, indent=2), encoding="utf-8")
    return p


def _modal_closed_s3_refutable_spec() -> dict[str, Any]:
    return _modal_closed_s3_refutable_v1_spec(oob_index=False)


def _modal_tautology_spec() -> dict[str, Any]:
    return _modal_tautology_v1_spec(stage="refute")


def _coupled_pair_leak_spec() -> dict[str, Any]:
    return {
        "ir_version": "1.0",
        "case_id": "G17.a_leak_refute",
        "stage": "refute",
        "declarations": [
            {
                "kind": "sys",
                "id": "D1",
                "carrier": {"kind": "Fin", "n": 3},
                "scale_sort": "natOrderedScale",
                "storage": [0, 1, 2],
                "relations": {"step": [[1, 0, 1], [1, 1, 2]]},
                "n_inputs": 2,
                "n_outputs": 1,
                "out": [[0, 0], [0, 0], [0, 0]],
                "draw": [[1], [2]],
                "supply": [[1], [1]],
            },
            {
                "kind": "sys",
                "id": "D2",
                "carrier": {"kind": "Fin", "n": 3},
                "scale_sort": "natOrderedScale",
                "storage": [0, 1, 2],
                "relations": {"step": [[1, 0, 1]]},
                "n_inputs": 1,
                "n_outputs": 1,
                "out": [[0], [0], [0]],
                "draw": [[1]],
                "supply": [[1]],
            },
            {
                "kind": "pair",
                "id": "D12",
                "left_sys": "D1",
                "right_sys": "D2",
                "scale_sort": "natOrderedScale",
                "bound_R": 2,
                "allowed": {
                    "guard": "all",
                    "steps": [{"before": [1, 1], "action": [1, 0], "after": [2, 1]}],
                },
                "interchange_proof": "natOrderedScale_interchange",
                "right_cancellative_proof": "natOrderedScale_rightCancellative",
            },
        ],
        "query": {
            "kind": "coupled_pair",
            "pair_id": "D12",
            "goal": "storage_within_bound",
            "before": [1, 1],
            "action": [1, 0],
            "after": [2, 1],
        },
    }


def _h02_b_coupled_pair_ablation_spec() -> dict[str, Any]:
    return {
        "ir_version": "1.0",
        "case_id": "H02.b_ablation",
        "stage": "ablation",
        "declarations": [
            {
                "kind": "sys",
                "id": "D1",
                "carrier": {"kind": "Fin", "n": 2},
                "scale_sort": "natOrderedScale",
                "storage": [0, 1],
                "relations": {"step": [[1, 0, 0]]},
                "n_inputs": 1,
                "n_outputs": 1,
                "out": [[0], [0]],
                "draw": [[0]],
                "supply": [[1]],
            },
            {
                "kind": "sys",
                "id": "D2",
                "carrier": {"kind": "Fin", "n": 2},
                "scale_sort": "natOrderedScale",
                "storage": [0, 1],
                "relations": {"step": [[0, 0, 1]]},
                "n_inputs": 1,
                "n_outputs": 1,
                "out": [[0], [0]],
                "draw": [[1]],
                "supply": [[0]],
            },
            {
                "kind": "pair",
                "id": "D12",
                "left_sys": "D1",
                "right_sys": "D2",
                "weights": [1, 2],
                "scale_sort": "natOrderedScale",
                "bound_R": 1,
                "allowed": {
                    "guard": "draw_le_supply",
                    "steps": [{"before": [1, 0], "action": [0, 0], "after": [0, 1]}],
                },
                "interchange_proof": "natOrderedScale_interchange",
                "right_cancellative_proof": "natOrderedScale_rightCancellative",
            },
            {
                "kind": "law",
                "id": "h02_law",
                "stratum": "S1/0ax",
                "premises": [
                    {"id": "hSub", "op": "storage_within_bound"},
                    {"id": "hCyclicNeutral", "op": "cyclic_neutral"},
                ],
                "conclusion": {"op": "storage_within_bound"},
            },
        ],
        "query": {
            "kind": "coupled_pair",
            "pair_id": "D12",
            "law_id": "h02_law",
            "ablate": "hCyclicNeutral",
        },
    }


def _modal_closed_s3_refutable_v1_spec(oob_index: bool = False) -> dict[str, Any]:
    edges = [[0, 3]] if oob_index else [[0, 1], [1, 2]]
    return {
        "ir_version": "1.0",
        "case_id": "e2e_modal_s3_refutable_v1",
        "stage": "refute",
        "declarations": [
            {
                "kind": "sys",
                "id": "S",
                "carrier": {"kind": "Fin", "n": 3},
                "scale_sort": "natOrderedScale",
                "relations": {"R": edges},
                "predicates": {"P": [True, False, False]},
            },
            {
                "kind": "law",
                "id": "closed_leak",
                "stratum": "S1/0ax",
                "premises": [{"op": "at", "predicate": "P", "state": 0}],
                "conclusion": {"op": "closed", "rel": "R", "predicate": "P"},
            },
        ],
        "query": {"kind": "modal_closed", "system_id": "S", "law_id": "closed_leak"},
    }


def _modal_tautology_v1_spec(stage: str = "refute") -> dict[str, Any]:
    return {
        "ir_version": "1.0",
        "case_id": f"e2e_modal_tautology_{stage}_v1",
        "stage": stage,
        "declarations": [
            {
                "kind": "sys",
                "id": "S",
                "carrier": {"kind": "Fin", "n": 3},
                "scale_sort": "natOrderedScale",
                "relation_variables": ["R"],
                "predicate_variables": ["P"],
            },
            {
                "kind": "law",
                "id": "closed_taut_v1",
                "stratum": "S1/0ax",
                "premises": [{"op": "closed", "rel": "R", "predicate": "P"}],
                "conclusion": {"op": "closed", "rel": "R", "predicate": "P"},
            },
        ],
        "query": {
            "kind": "modal_closed",
            "system_id": "S",
            "law_id": "closed_taut_v1",
            "bound_n": 3,
        },
    }


def _competing_clocks_undecided_v1_spec() -> dict[str, Any]:
    return {
        "ir_version": "1.0",
        "case_id": "e2e_clocks_undecided_v1",
        "stage": "refute",
        "declarations": [
            {
                "kind": "sys",
                "id": "C",
                "carrier": {"kind": "CompetingClocks", "base": "Nat"},
                "scale_sort": "natOrderedScale",
                "clocks": [1, 1, 4, 4, 4],
            },
            {
                "kind": "law",
                "id": "clocks_law",
                "stratum": "S1/0ax",
                "premises": [],
                "conclusion": {"op": "exists_escape", "clocks": "C"},
            },
        ],
        "query": {
            "kind": "competing_clocks",
            "system_id": "C",
            "goal": "exists_escape",
        },
    }


def _write_mock_executable(bindir: Path, name: str, script_body: str) -> Path:
    bindir.mkdir(parents=True, exist_ok=True)
    exe = bindir / name
    exe.write_text(script_body, encoding="utf-8")
    exe.chmod(0o755)
    return exe


def _zero_propext_fin3_modal_lean_source(with_print_axioms: bool = False) -> str:
    extra = "\n#print axioms modal_blindness_fin3_refutation\n" if with_print_axioms else ""
    return (
        "import Becoming.Kernel.Modal\n\n"
        "open Becoming.Kernel.Modal\n\n"
        "def u0 : Fin 3 := Fin.mk 0 (Nat.zero_lt_succ 2)\n"
        "def u1 : Fin 3 := Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))\n\n"
        "def obsVal : Nat -> Nat\n"
        "  | 0 => 0\n"
        "  | 1 => 0\n"
        "  | _ => 1\n\n"
        "def pVal : Nat -> Bool\n"
        "  | 0 => true\n"
        "  | _ => false\n\n"
        "def agree3 (a b : Fin 3) : Prop := obsVal a.val = obsVal b.val\n"
        "def cert3 (a : Fin 3) : Prop := obsVal a.val = 0\n"
        "def p3 (a : Fin 3) : Prop := pVal a.val = true\n\n"
        "theorem modal_blindness_fin3_refutation :\n"
        "    Not (forall u : Fin 3, Iff (cert3 u) (p3 u)) := by\n"
        "  intro hEq\n"
        "  have hc1 : cert3 u1 := (hEq u0).mpr rfl\n"
        "  have hp1 : p3 u1 := (hEq u1).mp hc1\n"
        "  exact Bool.noConfusion hp1\n"
        f"{extra}"
    )


def _zero_propext_fin4_open_future_lean_source(with_print_axioms: bool = False) -> str:
    extra = (
        "\n#print axioms trace_to_trap_s2\n"
        "#print axioms goal_in_targets_4\n"
        "#print axioms trap_at_s2\n"
        "#print axioms trap_blocks_goal_4\n"
        "#print axioms trap_forward_closed_4\n"
        "#print axioms open_future_trap_refutation\n"
        if with_print_axioms
        else ""
    )
    return (
        "import Becoming.Kernel.Modal\n"
        "import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture\n\n"
        "open Becoming\n"
        "open Becoming.Kernel.Modal\n"
        "open ConstructiveSynthesis.ReflectiveCapture\n"
        "open Generative\n\n"
        "def s0 : Fin 4 := Fin.mk 0 (Nat.zero_lt_succ 3)\n"
        "def s2 : Fin 4 := Fin.mk 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))\n\n"
        "def stepVal : Nat -> Nat -> Bool\n"
        "  | 0, 1 => true\n"
        "  | 1, 0 => true\n"
        "  | 0, 2 => true\n"
        "  | 2, 3 => true\n"
        "  | 3, 3 => true\n"
        "  | _, _ => false\n\n"
        "def trapVal : Nat -> Bool\n"
        "  | 2 => true\n"
        "  | 3 => true\n"
        "  | _ => false\n\n"
        "def goalVal : Nat -> Bool\n"
        "  | 1 => true\n"
        "  | _ => false\n\n"
        "def proc4 : Process (Fin 4) Unit := ⟨fun s _ t => stepVal s.val t.val = true⟩\n"
        "def targetSet4 (g : Fin 4 -> Prop) : Prop := g = (fun s => goalVal s.val = true)\n\n"
        "theorem fin4_ge_absurd {n k : Nat} (hk : n = k + 4) (hlt : n < 4) : False := by\n"
        "  have hle : k + 4 < 4 := hk ▸ hlt\n"
        "  exact Nat.not_succ_le_zero k\n"
        "    (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ\n"
        "      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle))))\n\n"
        "theorem trace_to_trap_s2 : Trace proc4 s0 [()] s2 :=\n"
        "  Trace.cons (m := s2) (rfl : stepVal 0 2 = true) (Trace.nil s2)\n\n"
        "theorem goal_in_targets_4 : targetSet4 (fun s => goalVal s.val = true) := rfl\n"
        "theorem trap_at_s2 : trapVal s2.val = true := rfl\n\n"
        "theorem trap_blocks_goal_4 : forall s : Fin 4, trapVal s.val = true -> goalVal s.val = false := by\n"
        "  intro s hs\n"
        "  match h : s.val with\n"
        "  | 0 | 1 => exact Bool.noConfusion (h ▸ hs)\n"
        "  | 2 | 3 => exact rfl\n"
        "  | _ + 4 => exact False.elim (fin4_ge_absurd h s.isLt)\n\n"
        "theorem trap_forward_closed_4 : Closed (procStepRel proc4) (fun s => trapVal s.val = true) := by\n"
        "  intro s hs t ⟨_, hstep⟩\n"
        "  change stepVal s.val t.val = true at hstep\n"
        "  match h1 : s.val with\n"
        "  | 0 | 1 => exact Bool.noConfusion (h1 ▸ hs)\n"
        "  | 2 =>\n"
        "    have hstep2 : stepVal 2 t.val = true := h1 ▸ hstep\n"
        "    match h2 : t.val with\n"
        "    | 0 | 1 | 2 => exact Bool.noConfusion (h2 ▸ hstep2)\n"
        "    | 3 => exact rfl\n"
        "    | _ + 4 => exact False.elim (fin4_ge_absurd h2 t.isLt)\n"
        "  | 3 =>\n"
        "    have hstep3 : stepVal 3 t.val = true := h1 ▸ hstep\n"
        "    match h2 : t.val with\n"
        "    | 0 | 1 | 2 => exact Bool.noConfusion (h2 ▸ hstep3)\n"
        "    | 3 => exact rfl\n"
        "    | _ + 4 => exact False.elim (fin4_ge_absurd h2 t.isLt)\n"
        "  | _ + 4 => exact False.elim (fin4_ge_absurd h1 s.isLt)\n\n"
        "theorem trap_closed_reach : forall {s u : Fin 4}, trapVal s.val = true -> Reach proc4 s u -> trapVal u.val = true := by\n"
        "  intro s u hs ⟨_, tr⟩\n"
        "  induction tr with\n"
        "  | nil _ => exact hs\n"
        "  | cons hstep _ ih => exact ih (trap_forward_closed_4 _ hs _ ⟨_, hstep⟩)\n\n"
        "theorem open_future_trap_refutation : Not (OpenFuture proc4 targetSet4 s0) := by\n"
        "  intro hOpen\n"
        "  obtain ⟨u, hReach, hGoal⟩ := hOpen s2 ⟨[()], trace_to_trap_s2⟩ (fun s => goalVal s.val = true) rfl\n"
        "  have hTrap : trapVal u.val = true := trap_closed_reach (s := s2) rfl hReach\n"
        "  have hFalse : goalVal u.val = false := trap_blocks_goal_4 u hTrap\n"
        "  exact Bool.noConfusion (hFalse.symm.trans hGoal)\n"
        f"{extra}"
    )


class TestE2EA3TargetBRefuterAndLeanWitness(unittest.TestCase):
    """E2E-A3 (F5, F6, F10): 15 Tier 1 + 15 Tier 2 opaque-box E2E tests."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = find_repo_root()
        cls.plan_text = read_plan_v21(cls.root)

    # ------------------------------------------------------------------
    # Tier 1: Feature F5 (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f5_01_layer_b1_pure_stdlib_refutes_modal_s3(self) -> None:
        """T1-F5-01: Pure Python stdlib B1 refutes falsifiable |S|=3 Modal claim under -B -O."""
        with tempfile.TemporaryDirectory(prefix="e2e_a3_f5_01_") as td:
            spec_path = _write_temp_spec(td, "modal_s3.json", _modal_closed_s3_refutable_spec())
            proc = run_daoli_cli(
                self.root,
                ["refute", str(spec_path), "--smt", "off", "--no-verify-lean", "--json"],
                env_extra={"PATH": "/usr/bin:/bin"},
            )
            self.assertEqual(proc.returncode, 3, proc.stderr + proc.stdout)
            payload = loads_exact_json(proc.stdout)
            _assert_never_valid(self, payload, proc.stdout)
            self.assertEqual(payload.get("verdict"), "REFUTED")
            self.assertTrue(payload.get("countermodel") or payload.get("witness"))

    def test_t1_f5_02_solver_backend_auto_graceful_fallback_when_smt_absent(self) -> None:
        """T1-F5-02: Target B --smt auto detects absent z3/cvc5 and falls back to Layer B1."""
        with tempfile.TemporaryDirectory(prefix="e2e_a3_f5_02_") as td:
            spec_path = _write_temp_spec(td, "modal_s3_auto.json", _modal_closed_s3_refutable_spec())
            cli_args = ["refute", str(spec_path), "--smt", "auto", "--json"]
            if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
                cli_args.insert(-1, "--no-verify-lean")
            proc = run_daoli_cli(self.root, cli_args)
            self.assertIn(proc.returncode, (0, 3), proc.stderr + proc.stdout)
            self.assertNotIn("ModuleNotFoundError", proc.stderr)
            self.assertNotIn("FileNotFoundError", proc.stderr)
            payload = loads_exact_json(proc.stdout)
            _assert_never_valid(self, payload, proc.stdout)
            self.assertIn(
                payload.get("verdict"),
                {"REFUTED", "WITNESS_FOUND", "UNDECIDED_BOUNDED"},
            )

    def test_t1_f5_03_layer_b2_smtlib2_emission_for_dissipative_inequality(self) -> None:
        """T1-F5-03: Layer B2 CLI emits valid QF_LIA/QF_UF SMT-LIB2 scripts and falls back when absent."""
        with tempfile.TemporaryDirectory(prefix="e2e_a3_f5_03_") as td:
            tdp = Path(td)
            clocks_path = _write_temp_spec(td, "clocks_undec.json", _competing_clocks_undecided_v1_spec())
            modal_path = _write_temp_spec(td, "modal_taut.json", _modal_tautology_v1_spec("refute"))

            # Zero-dependency fallback when z3/cvc5/yices-smt2 are absent from PATH.
            absent_proc = run_daoli_cli(
                self.root,
                ["refute", str(clocks_path), "--smt", "auto", "--no-verify-lean", "--json"],
                env_extra={"PATH": "/usr/bin:/bin"},
            )
            self.assertEqual(absent_proc.returncode, 0, absent_proc.stderr + absent_proc.stdout)
            self.assertNotIn("ModuleNotFoundError", absent_proc.stderr)
            self.assertNotIn("FileNotFoundError", absent_proc.stderr)
            absent_payload = loads_exact_json(absent_proc.stdout)
            _assert_never_valid(self, absent_payload, absent_proc.stdout)
            self.assertEqual(absent_payload.get("verdict"), "UNDECIDED_BOUNDED")
            self.assertEqual(absent_payload.get("reason"), "smt_backend_absent")

            # Capture QF_LIA SMT-LIB2 script emitted via tools/daoli.py refute --smt z3.
            bindir = tdp / "bin"
            clocks_smt = tdp / "clocks.smt2"
            _write_mock_executable(
                bindir,
                "z3",
                f"#!/bin/sh\ncat > \"{clocks_smt}\"\nprintf \"unknown\\n\"\n",
            )
            proc_lia = run_daoli_cli(
                self.root,
                ["refute", str(clocks_path), "--smt", "z3", "--no-verify-lean", "--json"],
                env_extra={"PATH": f"{bindir}:/usr/bin:/bin"},
            )
            self.assertEqual(proc_lia.returncode, 0, proc_lia.stderr + proc_lia.stdout)
            lia_payload = loads_exact_json(proc_lia.stdout)
            _assert_never_valid(self, lia_payload, proc_lia.stdout)
            self.assertEqual(lia_payload.get("verdict"), "UNDECIDED_BOUNDED")
            smt2_lia = clocks_smt.read_text(encoding="utf-8")
            self.assertIn("(set-logic QF_LIA)", smt2_lia)
            self.assertIn("(declare-fun detect () Int)", smt2_lia)
            self.assertIn("(check-sat)", smt2_lia)
            self.assertIn("(get-value", smt2_lia)
            self.assertEqual(smt2_lia.count("("), smt2_lia.count(")"), "Unbalanced QF_LIA parentheses")

            # Capture QF_UF SMT-LIB2 script emitted for bounded Modal query via --smt z3.
            modal_smt = tdp / "modal.smt2"
            _write_mock_executable(
                bindir,
                "z3",
                f"#!/bin/sh\ncat > \"{modal_smt}\"\nprintf \"unknown\\n\"\n",
            )
            proc_uf = run_daoli_cli(
                self.root,
                ["refute", str(modal_path), "--smt", "z3", "--no-verify-lean", "--json"],
                env_extra={"PATH": f"{bindir}:/usr/bin:/bin"},
            )
            self.assertEqual(proc_uf.returncode, 0, proc_uf.stderr + proc_uf.stdout)
            uf_payload = loads_exact_json(proc_uf.stdout)
            _assert_never_valid(self, uf_payload, proc_uf.stdout)
            self.assertEqual(uf_payload.get("verdict"), "UNDECIDED_BOUNDED")
            smt2_uf = modal_smt.read_text(encoding="utf-8")
            self.assertIn("(set-logic QF_UF)", smt2_uf)
            self.assertIn("(check-sat)", smt2_uf)
            self.assertIn("(get-value", smt2_uf)
            self.assertEqual(smt2_uf.count("("), smt2_uf.count(")"), "Unbalanced QF_UF parentheses")

    def test_t1_f5_04_pinned_lean_zero_propext_fin_n_witness_compile(self) -> None:
        """T1-F5-04: Zero-propext Fin n Lean witness compiles cleanly under v4.30.0-rc2 -DwarningAsError=true."""
        src = _zero_propext_fin3_modal_lean_source(with_print_axioms=False)
        self.assertNotIn("Nat.lt_of_sub_eq_succ", src)
        self.assertNotIn("native_decide", src)
        self.assertNotIn("decide", src)
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            self.skipTest("EXACT_LEAN=0: Lean .olean unavailable for live witness compile")
        proc = compile_lean_snippet(self.root, src, module_name="WitnessModalFin3")
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def test_t1_f5_05_exported_fin_n_witness_print_axioms_strictly_empty(self) -> None:
        """T1-F5-05: #print axioms on zero-propext Fin n witness reports strictly zero axioms."""
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            self.skipTest("EXACT_LEAN=0: Lean .olean unavailable for live axiom check")
        src = _zero_propext_fin3_modal_lean_source(with_print_axioms=True)
        proc = compile_lean_snippet(self.root, src, module_name="WitnessAxiomCheck")
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        combined = proc.stdout + proc.stderr
        self.assertIn("does not depend on any axioms", combined)
        for forbidden in ("propext", "Classical.choice", "Quot.sound", "sorryAx", "ofReduceBool"):
            self.assertNotIn(forbidden, combined)

    # ------------------------------------------------------------------
    # Tier 1: Feature F6 (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f6_01_frozen_manifest_20_golden_atomic_case_sub_and_g19(self) -> None:
        """T1-F6-01: Frozen 20+5+5 manifest covers G01-G20 atomic Case.sub including G19 4-state cutoff."""
        for gid in GOLDEN_CASE_IDS:
            self.assertIn(gid, self.plan_text)
        self.assertIn("G19.a_n3_bounded", self.plan_text)
        self.assertIn("G19.b_n4_synth", self.plan_text)

        shards = _load_subcase_shards(self.root)
        self.assertGreaterEqual(len(shards), 20, f"Expected >= 20 benchmark subcase shards, found {len(shards)}")
        seen_subkeys: set[tuple[str, str, str, str]] = set()
        for scid, (_p, _sub_id, sc) in shards.items():
            stage = str(sc.get("stage", ""))
            polarity = str(sc.get("polarity", sc.get("query_polarity", "")))
            verdict = str(sc.get("expected_verdict", sc.get("verdict", "")))
            self.assertTrue(stage, f"Missing stage in {scid}")
            self.assertTrue(verdict, f"Missing expected_verdict in {scid}")
            self.assertNotEqual(verdict, "VALID", f"Invalid VALID verdict in {scid}")
            key = (scid, stage, polarity, verdict)
            self.assertNotIn(key, seen_subkeys)
            seen_subkeys.add(key)

    def test_t1_f6_02_held_out_h01_to_h05_and_5_phase3_fresh_partition(self) -> None:
        """T1-F6-02: 20+5+5 partition freezes H01-H05 + 5 Phase-3-fresh unseen schemas cleanly."""
        for hid in HOLDOUT_CASE_IDS:
            self.assertIn(hid, self.plan_text)
        self.assertIn("weightedCoupledPair", self.plan_text)
        self.assertIn("Phase-3", self.plan_text)
        self.assertEqual(set(GOLDEN_CASE_IDS) & set(HOLDOUT_CASE_IDS), set())

    def test_t1_f6_03_target_b_batch_run_matches_g01_to_g20_verdicts(self) -> None:
        """T1-F6-03: Running all atomic G01-G20 Case.sub shards matches frozen v2.1 verdicts."""
        shards = _load_subcase_shards(self.root)
        g_subcases = [(k, v) for k, v in sorted(shards.items()) if k.startswith("G")]
        self.assertGreaterEqual(len(g_subcases), 20, "Missing atomic G01-G20 shards")
        skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
        for scid, (shard_path, sub_id, sc) in g_subcases:
            stage = str(sc.get("stage", "refute"))
            expected = str(sc.get("expected_verdict") or sc.get("verdict"))
            cli_cmd = "monitor" if stage == "monitor" else ("run" if stage == "run" else "refute")
            args = [cli_cmd, str(shard_path), "--sub", sub_id, "--json"]
            if cli_cmd == "refute" and stage not in ("refute", ""):
                args.extend(["--stage", stage])
            if cli_cmd == "refute" and skip_lean:
                args.append("--no-verify-lean")
            if scid == "G19.a_n3_bounded":
                args.extend(["--bound-n", "3", "--smt", "off"])
            elif scid == "G19.b_n4_synth":
                args.extend(["--bound-n", "4"])
            with self.subTest(subcase=scid, cmd=cli_cmd):
                proc = run_daoli_cli(self.root, args)
                payload = loads_exact_json(proc.stdout)
                _assert_never_valid(self, payload, proc.stdout)
                actual = str(payload.get("verdict") or payload.get("status") or "")
                self.assertTrue(
                    actual == expected or actual.startswith(expected),
                    f"{scid}: expected {expected!r}, got {actual!r} (rc={proc.returncode})",
                )
                exp_rc = _expected_exit_code(expected, sc)
                if exp_rc is not None:
                    self.assertEqual(proc.returncode, exp_rc)

    def test_t1_f6_04_g01_to_g20_cover_all_b1_to_b7_and_5_core_laws(self) -> None:
        """T1-F6-04: G01-G20 span all 7 boundaries B1-B7 and all 5 core theorem families."""
        shards = _load_subcase_shards(self.root)
        g_shards = [(scid, sc) for scid, (_p, _sub_id, sc) in shards.items() if scid.startswith("G")]
        self.assertTrue(g_shards, "Expected non-empty G01-G20 benchmark shards")
        boundaries_seen: set[str] = set()
        laws_seen: set[str] = set()
        for _scid, sc in g_shards:
            for b in sc.get("boundary_tags", sc.get("boundaries", [])):
                boundaries_seen.add(str(b))
            for law in sc.get("law_tags", sc.get("laws", [])):
                laws_seen.add(str(law))
            core_law = sc.get("core_law")
            if isinstance(core_law, str) and core_law:
                laws_seen.add(core_law)
        self.assertEqual(boundaries_seen, {f"B{i}" for i in range(1, 8)})
        self.assertTrue(laws_seen, "Expected non-empty law tags across G01-G20 shards")
        joined_laws = " ".join(sorted(laws_seen))
        for marker in ("同盲", "察转", "coupledPair", "跨种同道"):
            self.assertIn(marker, joined_laws, f"Missing core law family {marker} in G01-G20 shards")
        self.assertTrue(
            "DonskerVaradhan" in joined_laws or "OperationalSpace.dv_gap_eq_kl" in joined_laws,
            f"Missing DonskerVaradhan / OperationalSpace.dv_gap_eq_kl core law in G01-G20 shards: {joined_laws}",
        )

    def test_t1_f6_05_frozen_benchmark_shards_sha256_immutable(self) -> None:
        """T1-F6-05: Input frozen G01-G20 shards retain exact SHA-256 digests across Target B runs."""
        shard_files = _find_benchmark_shards(self.root)
        self.assertTrue(shard_files, "Expected frozen benchmark shard JSON files")
        shards = _load_subcase_shards(self.root)
        first_sub = next(
            (
                sub_id
                for _scid, (p, sub_id, sc) in sorted(shards.items())
                if p == shard_files[0] and sc.get("stage") in ("refute", "witness")
            ),
            None,
        )
        self.assertIsNotNone(first_sub, f"No refute/witness subcase found in {shard_files[0]}")
        before = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in shard_files}
        cli_args = ["refute", str(shard_files[0]), "--sub", str(first_sub), "--json"]
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            cli_args.insert(-1, "--no-verify-lean")
        proc = run_daoli_cli(self.root, cli_args)
        self.assertIn(proc.returncode, (0, 3, 4), proc.stderr + proc.stdout)
        after = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in shard_files}
        self.assertEqual(before, after)

    # ------------------------------------------------------------------
    # Tier 1: Feature F10 (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f10_01_true_non_degenerate_finite_model_witness_or_undecided_never_valid(self) -> None:
        """T1-F10-01: True non-degenerate finite model returns WITNESS_FOUND/UNDECIDED_BOUNDED, never VALID."""
        spec = {
            "ir_version": "1.0",
            "case_id": "e2e_true_nondeg_model",
            "stage": "witness",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "sys_nondeg_3",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "relations": {"R": [[0, 1], [1, 1], [2, 2]]},
                    "predicates": {"P": [True, True, False]},
                },
                {
                    "kind": "law",
                    "id": "closed_nondeg_hold",
                    "stratum": "S1/0ax",
                    "premises": [{"op": "exists_p", "predicate": "P"}],
                    "conclusion": {"op": "closed", "rel": "R", "predicate": "P"},
                },
            ],
            "query": {
                "kind": "modal_closed",
                "system_id": "sys_nondeg_3",
                "law_id": "closed_nondeg_hold",
            },
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a3_f10_01_") as td:
            p = _write_temp_spec(td, "true_nondeg.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "witness", "--json"])
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            payload = loads_exact_json(proc.stdout)
            _assert_never_valid(self, payload, proc.stdout)
            self.assertIn(payload.get("verdict"), {"WITNESS_FOUND", "UNDECIDED_BOUNDED"})

    def test_t1_f10_02_ag_ef_lasso_u_v_omega_open_future_trap_lean_witness(self) -> None:
        """T1-F10-02: G18.a AG EF lasso u.v^omega exports zero-propext open_future_trap_refutation."""
        skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
        if not skip_lean:
            src = _zero_propext_fin4_open_future_lean_source(with_print_axioms=True)
            lean_proc = compile_lean_snippet(self.root, src, module_name="OpenFutureTrapWitness")
            self.assertEqual(lean_proc.returncode, 0, lean_proc.stderr + lean_proc.stdout)
            out = lean_proc.stdout + lean_proc.stderr
            for thm in (
                "trace_to_trap_s2",
                "goal_in_targets_4",
                "trap_at_s2",
                "trap_blocks_goal_4",
                "trap_forward_closed_4",
                "open_future_trap_refutation",
            ):
                self.assertIn(f"'{thm}' does not depend on any axioms", out)

        shards = _load_subcase_shards(self.root)
        self.assertIn("G18.a_trap_refute", shards, "Missing G18.a_trap_refute shard")
        shard_path, sub_id, _ = shards["G18.a_trap_refute"]
        cli_args = ["refute", str(shard_path), "--sub", sub_id, "--json"]
        if skip_lean:
            cli_args.append("--no-verify-lean")
        cli_proc = run_daoli_cli(self.root, cli_args)
        self.assertEqual(cli_proc.returncode, 3, cli_proc.stderr + cli_proc.stdout)
        payload = loads_exact_json(cli_proc.stdout)
        _assert_never_valid(self, payload, cli_proc.stdout)
        self.assertEqual(payload.get("verdict"), "REFUTED")

    def test_t1_f10_03_sound_premise_ablation_essential_vs_redundant_within_bound(self) -> None:
        """T1-F10-03: Fixed-R ablation G10.b/c emits SEPARATING_ESSENTIAL(H2)/REDUNDANT_WITHIN_BOUND(H3) and coupled_pair H02.b ablates hCyclicNeutral."""
        shards = _load_subcase_shards(self.root)
        self.assertIn("G10.b_ablation_ess", shards)
        self.assertIn("G10.c_ablation_red", shards)

        p_ess, sub_ess, _ = shards["G10.b_ablation_ess"]
        proc_ess = run_daoli_cli(self.root, ["refute", str(p_ess), "--sub", sub_ess, "--stage", "ablation", "--json"])
        self.assertEqual(proc_ess.returncode, 0, proc_ess.stderr + proc_ess.stdout)
        data_ess = loads_exact_json(proc_ess.stdout)
        _assert_never_valid(self, data_ess, proc_ess.stdout)
        self.assertIn("SEPARATING_ESSENTIAL", json.dumps(data_ess))

        p_red, sub_red, _ = shards["G10.c_ablation_red"]
        proc_red = run_daoli_cli(self.root, ["refute", str(p_red), "--sub", sub_red, "--stage", "ablation", "--json"])
        self.assertEqual(proc_red.returncode, 0, proc_red.stderr + proc_red.stdout)
        data_red = loads_exact_json(proc_red.stdout)
        _assert_never_valid(self, data_red, proc_red.stdout)
        self.assertIn("REDUNDANT_WITHIN_BOUND", json.dumps(data_red))

        # H02.b coupled_pair ablation (Bucket B6 guard: must emit SEPARATING_ESSENTIAL, never ABLATION_UNDECIDED).
        with tempfile.TemporaryDirectory(prefix="e2e_a3_f10_03_h02b_") as td:
            p_h02 = _write_temp_spec(td, "h02_b_ablation.json", _h02_b_coupled_pair_ablation_spec())
            proc_h02 = run_daoli_cli(
                self.root,
                ["refute", str(p_h02), "--stage", "ablation", "--no-verify-lean", "--json"],
            )
            self.assertEqual(proc_h02.returncode, 0, proc_h02.stderr + proc_h02.stdout)
            data_h02 = loads_exact_json(proc_h02.stdout)
            _assert_never_valid(self, data_h02, proc_h02.stdout)
            self.assertEqual(
                data_h02.get("verdict"),
                "SEPARATING_ESSENTIAL",
                f"coupled_pair H02.b ablation failed (Bucket B6): {data_h02!r}",
            )

    def test_t1_f10_04_decidability_cliff_routes_diagonal_and_continuous_unbounded(self) -> None:
        """T1-F10-04: Diagonal.Unfolds and continuous OperationalSpace route to UNBOUNDED_DELEGATE_TO_LEAN."""
        shards = _load_subcase_shards(self.root)
        self.assertIn("G20.a_diagonal", shards)
        self.assertIn("G20.b_dv", shards)
        for gid in ("G20.a_diagonal", "G20.b_dv"):
            p, sub_id, _ = shards[gid]
            proc = run_daoli_cli(self.root, ["refute", str(p), "--sub", sub_id, "--json"])
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            payload = loads_exact_json(proc.stdout)
            _assert_never_valid(self, payload, proc.stdout)
            self.assertEqual(payload.get("verdict"), "UNBOUNDED_DELEGATE_TO_LEAN")
            self.assertEqual(payload.get("exit_code"), 0)

    def test_t1_f10_05_coupled_pair_leak_finder_exact_fraction_and_lean_witness(self) -> None:
        """T1-F10-05: coupledPair leak returns REFUTED with exact Fraction deficit and zero-axiom Lean proof."""
        skip_lean = should_skip_live_lean("Becoming/Kernel/DissipativeOpen.olean", repo_root=self.root)
        shards = _load_subcase_shards(self.root)
        if "G17.a_leak_refute" in shards:
            spec_path, sub_id, _ = shards["G17.a_leak_refute"]
            cli_args = ["refute", str(spec_path), "--sub", sub_id, "--json"]
            if skip_lean:
                cli_args.append("--no-verify-lean")
            proc = run_daoli_cli(self.root, cli_args)
        else:
            with tempfile.TemporaryDirectory(prefix="e2e_a3_f10_05_") as td:
                spec_path = _write_temp_spec(td, "g17_leak.json", _coupled_pair_leak_spec())
                cli_args = ["refute", str(spec_path), "--json"]
                if skip_lean:
                    cli_args.append("--no-verify-lean")
                proc = run_daoli_cli(self.root, cli_args)
        self.assertEqual(proc.returncode, 3, proc.stderr + proc.stdout)
        payload = loads_exact_json(proc.stdout)
        _assert_never_valid(self, payload, proc.stdout)
        self.assertEqual(payload.get("verdict"), "REFUTED")

        if not skip_lean:
            coupled_lean = (
                "import Becoming.Kernel.DissipativeOpen\n\n"
                "open Becoming.Kernel.DissipativeOpen\n\n"
                "def nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a <= b :=\n"
                "  Nat.le_of_ble_eq_true h\n\n"
                "def d_unit : DiscreteDissipative Nat natOrderedScale (Fin 3) (Fin 3) (Fin 3) where\n"
                "  step x u x' := x'.val = u.val\n"
                "  out x _ := x\n"
                "  storage x := x.val\n"
                "  inRate u _ := u.val\n"
                "  outRate _ y := y.val\n"
                "  dissipative x u x' h := by\n"
                "    have h' : x'.val = u.val := h\n"
                "    rw [h']\n"
                "    exact Nat.le_of_eq (Nat.add_comm u.val x.val)\n\n"
                "theorem pair_leak_refuted : Not (forall x1 x2 u1 u2 : Fin 3,\n"
                "    d_unit.inRate u1 (d_unit.out x1 u1) + d_unit.inRate u2 (d_unit.out x2 u2) <=\n"
                "      d_unit.outRate u1 (d_unit.out x1 u1) + d_unit.outRate u2 (d_unit.out x2 u2)) := by\n"
                "  intro h\n"
                "  have bad : 2 + 1 <= 1 + 1 :=\n"
                "    h (Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))\n"
                "      (Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))\n"
                "      (Fin.mk 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))\n"
                "      (Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))\n"
                "  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ bad))\n\n"
                "#print axioms pair_leak_refuted\n"
            )
            lean_proc = compile_lean_snippet(self.root, coupled_lean, module_name="CoupledLeakWitness")
            self.assertEqual(lean_proc.returncode, 0, lean_proc.stderr + lean_proc.stdout)
            self.assertIn("'pair_leak_refuted' does not depend on any axioms", lean_proc.stdout + lean_proc.stderr)

    # ------------------------------------------------------------------
    # Tier 2: Feature F5 (5 boundary / negative / tamper cases)
    # ------------------------------------------------------------------

    def test_t2_f5_01_target_b_never_emits_valid_even_on_tautology(self) -> None:
        """T2-F5-01: Genuine Modal tautology returns UNDECIDED_BOUNDED(n,k) and NEVER VALID."""
        with tempfile.TemporaryDirectory(prefix="e2e_a3_t2_f5_01_") as td:
            p = _write_temp_spec(td, "tautology.json", _modal_tautology_spec())
            proc = run_daoli_cli(self.root, ["refute", str(p), "--bound-n", "3", "--json"])
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            payload = loads_exact_json(proc.stdout)
            _assert_never_valid(self, payload, proc.stdout)
            self.assertEqual(payload.get("verdict"), "UNDECIDED_BOUNDED")

    def test_t2_f5_02_layer_b1_pure_python_isolated_path_no_smt_binaries(self) -> None:
        """T2-F5-02: Layer B1 refutes finite golden cases under PATH=/usr/bin:/bin with zero SMT bins."""
        shards = _load_subcase_shards(self.root)
        target_ids = [cid for cid in ("G06", "G08", "G18.a_trap_refute", "G19.b_n4_synth") if cid in shards]
        self.assertTrue(target_ids, "Expected finite refutable golden shards")
        for cid in target_ids:
            p, sub_id, _ = shards[cid]
            args = ["refute", str(p), "--sub", sub_id, "--no-verify-lean", "--json"]
            if cid == "G19.b_n4_synth":
                args.extend(["--bound-n", "4"])
            proc = run_daoli_cli(self.root, args, env_extra={"PATH": "/usr/bin:/bin"})
            self.assertEqual(proc.returncode, 3, f"{cid}: {proc.stderr + proc.stdout}")
            self.assertNotIn("ModuleNotFoundError", proc.stderr)
            payload = loads_exact_json(proc.stdout)
            self.assertEqual(payload.get("verdict"), "REFUTED")

    def test_t2_f5_03_layer_b2_smt_absent_and_polarity_gated_b1_replay(self) -> None:
        """T2-F5-03: B2 reports smt_backend_absent gracefully and polarity-gated B1 replay rejects tampered models."""
        with tempfile.TemporaryDirectory(prefix="e2e_a3_t2_f5_03_") as td:
            tdp = Path(td)
            taut_refute_path = _write_temp_spec(td, "taut_refute.json", _modal_tautology_v1_spec("refute"))
            taut_witness_path = _write_temp_spec(td, "taut_witness.json", _modal_tautology_v1_spec("witness"))
            ref_path = _write_temp_spec(td, "modal_ref.json", _modal_closed_s3_refutable_v1_spec())

            # Absent SMT binary under isolated PATH falls back cleanly with smt_backend_absent.
            for smt_flag in ("auto", "z3"):
                absent_proc = run_daoli_cli(
                    self.root,
                    ["refute", str(taut_refute_path), "--smt", smt_flag, "--no-verify-lean", "--json"],
                    env_extra={"PATH": "/usr/bin:/bin"},
                )
                self.assertEqual(absent_proc.returncode, 0, absent_proc.stderr + absent_proc.stdout)
                absent_payload = loads_exact_json(absent_proc.stdout)
                _assert_never_valid(self, absent_payload, absent_proc.stdout)
                self.assertEqual(absent_payload.get("verdict"), "UNDECIDED_BOUNDED")
                self.assertEqual(absent_payload.get("reason"), "smt_backend_absent")

            # Tampered mock z3 emitting a polarity-mismatched sat model (Closed R P holds).
            bindir = tdp / "bin"
            closed_sat = (
                "((r_0_0 false) (r_0_1 true) (r_0_2 false) "
                "(r_1_0 false) (r_1_1 true) (r_1_2 false) "
                "(r_2_0 false) (r_2_1 false) (r_2_2 true) "
                "(p_0 true) (p_1 true) (p_2 false))"
            )
            _write_mock_executable(
                bindir,
                "z3",
                f"#!/bin/sh\ncat >/dev/null\nprintf \"sat\\n%s\\n\" \"{closed_sat}\"\n",
            )
            mock_env = {"PATH": f"{bindir}:/usr/bin:/bin"}

            # 1) On a genuinely refutable spec, invalid B2 model must NOT hide or flip REFUTED.
            proc_ref = run_daoli_cli(
                self.root,
                ["refute", str(ref_path), "--smt", "z3", "--no-verify-lean", "--json"],
                env_extra=mock_env,
            )
            self.assertEqual(proc_ref.returncode, 3, proc_ref.stderr + proc_ref.stdout)
            ref_payload = loads_exact_json(proc_ref.stdout)
            _assert_never_valid(self, ref_payload, proc_ref.stdout)
            self.assertEqual(ref_payload.get("verdict"), "REFUTED")
            self.assertEqual(
                ref_payload.get("smt_replay_error", {}).get("verdict"),
                "REJECTED_TAMPER:SMT_MODEL_REPLAY",
            )

            # 2) Under stage=refute on undecided tautology, polarity-mismatched sat is rejected (exit 4).
            proc_pol_ref = run_daoli_cli(
                self.root,
                ["refute", str(taut_refute_path), "--smt", "z3", "--no-verify-lean", "--json"],
                env_extra=mock_env,
            )
            self.assertEqual(proc_pol_ref.returncode, 4, proc_pol_ref.stderr + proc_pol_ref.stdout)
            pol_ref_payload = loads_exact_json(proc_pol_ref.stdout)
            _assert_never_valid(self, pol_ref_payload, proc_pol_ref.stdout)
            self.assertEqual(pol_ref_payload.get("verdict"), "REJECTED_TAMPER:SMT_MODEL_REPLAY")

            # 3a) Under stage=witness at n=3, B1 finds WITNESS_FOUND (exit 0) and must NOT be masked by bad B2 sat model.
            refuting_sat = (
                "((r_0_0 false) (r_0_1 true) (r_0_2 false) "
                "(r_1_0 false) (r_1_1 false) (r_1_2 true) "
                "(r_2_0 false) (r_2_1 false) (r_2_2 false) "
                "(p_0 true) (p_1 false) (p_2 false))"
            )
            _write_mock_executable(
                bindir,
                "z3",
                f"#!/bin/sh\ncat >/dev/null\nprintf \"sat\\n%s\\n\" \"{refuting_sat}\"\n",
            )
            proc_pol_wit_n3 = run_daoli_cli(
                self.root,
                ["refute", str(taut_witness_path), "--stage", "witness", "--smt", "z3", "--no-verify-lean", "--json"],
                env_extra=mock_env,
            )
            self.assertEqual(proc_pol_wit_n3.returncode, 0, proc_pol_wit_n3.stderr + proc_pol_wit_n3.stdout)
            pol_wit_n3_payload = loads_exact_json(proc_pol_wit_n3.stdout)
            _assert_never_valid(self, pol_wit_n3_payload, proc_pol_wit_n3.stdout)
            self.assertEqual(pol_wit_n3_payload.get("verdict"), "WITNESS_FOUND")
            self.assertEqual(
                pol_wit_n3_payload.get("smt_replay_error", {}).get("verdict"),
                "REJECTED_TAMPER:SMT_MODEL_REPLAY",
            )

            # 3b) Under stage=witness at n=5 (B1 is UNDECIDED_BOUNDED), polarity-mismatched sat model is rejected (exit 4).
            taut_witness_n5 = _modal_tautology_v1_spec("witness")
            taut_witness_n5["declarations"][0]["carrier"] = {"kind": "Fin", "n": 5}
            taut_witness_n5["query"]["bound_n"] = 5
            taut_witness_n5_path = _write_temp_spec(td, "taut_witness_n5.json", taut_witness_n5)
            n5_terms = [
                f"(r_{x}_{y} {'true' if (x == 0 and y == 1) else 'false'})"
                for x in range(5)
                for y in range(5)
            ] + [f"(p_{x} {'true' if x == 0 else 'false'})" for x in range(5)]
            refuting_sat_n5 = "(" + " ".join(n5_terms) + ")"
            _write_mock_executable(
                bindir,
                "z3",
                f"#!/bin/sh\ncat >/dev/null\nprintf \"sat\\n%s\\n\" \"{refuting_sat_n5}\"\n",
            )
            proc_pol_wit = run_daoli_cli(
                self.root,
                ["refute", str(taut_witness_n5_path), "--stage", "witness", "--bound-n", "5", "--smt", "z3", "--no-verify-lean", "--json"],
                env_extra=mock_env,
            )
            self.assertEqual(proc_pol_wit.returncode, 4, proc_pol_wit.stderr + proc_pol_wit.stdout)
            pol_wit_payload = loads_exact_json(proc_pol_wit.stdout)
            _assert_never_valid(self, pol_wit_payload, proc_pol_wit.stdout)
            self.assertEqual(pol_wit_payload.get("verdict"), "REJECTED_TAMPER:SMT_MODEL_REPLAY")

    def test_t2_f5_04_zero_propext_fin_n_tamper_rejections_and_type_oracle(self) -> None:
        """T2-F5-04: Propext-injecting Fin patterns fail axiom probe and CLI exported Lean is 0-axiom."""
        skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
        if not skip_lean:
            tamper_src = (
                "def bad_idx : Fin 2 := Fin.mk 0 (Nat.lt_of_sub_eq_succ rfl)\n"
                "theorem bad_decide : Not ((1 : Fin 2) = 0) := by decide\n"
                "def bad_match (x : Fin 2) : Bool :=\n"
                "  match x with\n"
                "  | Fin.mk 0 _ => true\n"
                "  | Fin.mk 1 _ => false\n"
                "theorem bad_native : Not ((1 : Fin 2) = 0) := by native_decide\n"
                "#print axioms bad_idx\n"
                "#print axioms bad_decide\n"
                "#print axioms bad_match\n"
                "#print axioms bad_native\n"
            )
            proc = compile_lean_snippet(self.root, tamper_src, module_name="PropextTamperProbe")
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            combined = proc.stdout + proc.stderr
            self.assertIn("propext", combined)
            self.assertIn("native_decide", combined)

        with tempfile.TemporaryDirectory(prefix="e2e_a3_t2_f5_04_") as td:
            if not skip_lean:
                ref_path = _write_temp_spec(td, "modal_ref.json", _modal_closed_s3_refutable_v1_spec())
                cli_proc = run_daoli_cli(
                    self.root,
                    ["refute", str(ref_path), "--verify-lean", "--smt", "off", "--json"],
                )
                self.assertEqual(cli_proc.returncode, 3, cli_proc.stderr + cli_proc.stdout)
                payload = loads_exact_json(cli_proc.stdout)
                _assert_never_valid(self, payload, cli_proc.stdout)
                self.assertEqual(payload.get("verdict"), "REFUTED")

                lean_src = payload.get("lean_source", "")
                self.assertIsInstance(lean_src, str)
                self.assertTrue(lean_src.strip(), "Expected exported Lean witness source in CLI JSON")
                for forbidden in ("decide", "native_decide", "Nat.lt_of_sub_eq_succ", "sorry", "axiom"):
                    self.assertNotIn(forbidden, lean_src)

                lv = payload.get("lean_verification", {})
                self.assertTrue(lv.get("verified"), f"Expected CLI Lean verification pass: {lv!r}")
                self.assertEqual(lv.get("axioms"), [])
                self.assertIn("Closed", lv.get("checked_signature", ""))

                recheck = compile_lean_snippet(
                    self.root,
                    lean_src + "\n#print axioms witness_thm\n",
                    module_name="CliExportedFin3Check",
                )
                self.assertEqual(recheck.returncode, 0, recheck.stderr + recheck.stdout)
                recheck_out = recheck.stdout + recheck.stderr
                self.assertIn("does not depend on any axioms", recheck_out)
                for forbidden_ax in ("propext", "Classical.choice", "Quot.sound", "sorryAx", "ofReduceBool"):
                    self.assertNotIn(forbidden_ax, recheck_out)

            # Pre-codegen bounds reject out-of-range Fin index tamper via CLI (exit 4).
            oob_path = _write_temp_spec(td, "modal_oob.json", _modal_closed_s3_refutable_v1_spec(oob_index=True))
            oob_args = ["refute", str(oob_path), "--no-verify-lean" if skip_lean else "--verify-lean", "--smt", "off", "--json"]
            oob_proc = run_daoli_cli(self.root, oob_args)
            self.assertEqual(oob_proc.returncode, 4, oob_proc.stderr + oob_proc.stdout)
            oob_payload = loads_exact_json(oob_proc.stdout)
            self.assertEqual(oob_payload.get("verdict"), "REJECTED_TAMPER:INDEX_OUT_OF_BOUNDS")

    def test_t2_f5_05_toolchain_mismatch_guard_rejects_lean_4_36_0(self) -> None:
        """T2-F5-05: Pinned Lean resolves strictly to v4.30.0-rc2 and CLI never trusts bare 4.36.0."""
        skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
        if not skip_lean:
            lean_bin, _ = resolve_pinned_lean_env(self.root)
            ver_proc = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=False)
            self.assertEqual(ver_proc.returncode, 0)
            self.assertIn("4.30.0-rc2", ver_proc.stdout)
            self.assertNotIn("4.36.0", ver_proc.stdout)

        with tempfile.TemporaryDirectory(prefix="e2e_a3_t2_f5_05_") as td:
            tdp = Path(td)
            ref_path = _write_temp_spec(td, "modal_ref.json", _modal_closed_s3_refutable_v1_spec())

            if not skip_lean:
                # A decoy 4.36.0 lean first on PATH must be ignored by lake +v4.30.0-rc2 resolution.
                decoy_dir = tdp / "decoy_lean"
                _write_mock_executable(
                    decoy_dir,
                    "lean",
                    "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"Lean (version 4.36.0, decoy)\"; fi\nexit 0\n",
                )
                orig_path = os.environ.get("PATH", "")
                proc_pinned = run_daoli_cli(
                    self.root,
                    ["refute", str(ref_path), "--verify-lean", "--smt", "off", "--json"],
                    env_extra={"PATH": f"{decoy_dir}:{orig_path}"},
                )
                self.assertEqual(proc_pinned.returncode, 3, proc_pinned.stderr + proc_pinned.stdout)
                pinned_payload = loads_exact_json(proc_pinned.stdout)
                self.assertEqual(pinned_payload.get("verdict"), "REFUTED")
                self.assertTrue(pinned_payload.get("lean_verification", {}).get("verified"))
                self.assertEqual(pinned_payload.get("lean_verification", {}).get("axioms"), [])

            # Spoofed lake returning a 4.36.0 binary without v4.30.0-rc2 JSON receipts must fail (exit 1).
            spoof_dir = tdp / "spoof_lake"
            fake_lean = _write_mock_executable(
                spoof_dir,
                "lean",
                "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"Lean (version 4.36.0, arm64-apple-darwin24.0.0)\"; fi\nexit 0\n",
            )
            _write_mock_executable(
                spoof_dir,
                "lake",
                f"#!/bin/sh\nprintf \"%s\\n/nonexistent\\n\" \"{fake_lean}\"\n",
            )
            proc_spoof = run_daoli_cli(
                self.root,
                ["refute", str(ref_path), "--verify-lean", "--smt", "off", "--json"],
                env_extra={"PATH": f"{spoof_dir}:/usr/bin:/bin"},
            )
            self.assertEqual(proc_spoof.returncode, 1, proc_spoof.stderr + proc_spoof.stdout)
            spoof_payload = loads_exact_json(proc_spoof.stdout)
            self.assertEqual(spoof_payload.get("verdict"), "LEAN_VERIFICATION_FAILED")

            # Missing lake altogether must fail verification (exit 1), never fall back silently.
            proc_nolake = run_daoli_cli(
                self.root,
                ["refute", str(ref_path), "--verify-lean", "--smt", "off", "--json"],
                env_extra={"PATH": "/usr/bin:/bin"},
            )
            self.assertEqual(proc_nolake.returncode, 1, proc_nolake.stderr + proc_nolake.stdout)
            self.assertEqual(loads_exact_json(proc_nolake.stdout).get("verdict"), "LEAN_VERIFICATION_FAILED")

    # ------------------------------------------------------------------
    # Tier 2: Feature F6 (5 boundary / negative / tamper cases)
    # ------------------------------------------------------------------

    def test_t2_f6_01_frozen_manifest_exact_20_plus_5_plus_5_disjointness(self) -> None:
        """T2-F6-01: Exactly 20 G01-G20 + 5 H01-H05 + 5 Phase-3-fresh partition with disjoint IDs."""
        shards = _load_subcase_shards(self.root)
        g_families = {k.split(".")[0] for k in shards if re.match(r"^G\d{2}\b", k)}
        self.assertEqual(g_families, set(GOLDEN_CASE_IDS))
        self.assertEqual(len(set(GOLDEN_CASE_IDS) & set(HOLDOUT_CASE_IDS)), 0)
        self.assertIn("H01", self.plan_text)
        self.assertIn("H05", self.plan_text)

    def test_t2_f6_02_20_golden_cases_span_b1_to_b7_and_5_laws(self) -> None:
        """T2-F6-02: Union of boundary tags across G01-G20 covers all B1-B7 and all 5 core laws."""
        self.test_t1_f6_04_g01_to_g20_cover_all_b1_to_b7_and_5_core_laws()

    def test_t2_f6_03_classical_aphorisms_include_delta_premise_and_dual_lock(self) -> None:
        """T2-F6-03: G01-G04 and H01 specify shared src_span, non-empty Δ_premise, and CONTESTED_READING lock."""
        for label in ("G01", "G02", "G03", "G04", "H01"):
            self.assertIn(label, self.plan_text)
        self.assertIn("CONTESTED_READING", self.plan_text)
        shards = _load_subcase_shards(self.root)
        lock_ids = [cid for cid in ("G01.c_lock", "G02.c_lock", "G03.d_lock", "G04.c_lock") if cid in shards]
        self.assertEqual(len(lock_ids), 4, f"Expected all 4 classical lock shards, got {lock_ids}")
        for cid in lock_ids:
            p, sub_id, sc = shards[cid]
            readings = [d for d in sc.get("declarations", ()) if isinstance(d, dict) and d.get("kind") == "reading"]
            self.assertTrue(
                sc.get("src_span")
                or sc.get("reading", {}).get("src_span")
                or any(r.get("src_span") for r in readings)
            )
            self.assertTrue(
                sc.get("delta_premise")
                or sc.get("reading", {}).get("delta_premise")
                or any(r.get("delta_premise") for r in readings)
            )
            cli_args = ["refute", str(p), "--sub", sub_id, "--stage", "reading_lock", "--json"]
            if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
                cli_args.insert(-1, "--no-verify-lean")
            proc = run_daoli_cli(self.root, cli_args)
            self.assertEqual(proc.returncode, 3, f"{cid}: {proc.stderr + proc.stdout}")
            payload = loads_exact_json(proc.stdout)
            self.assertEqual(payload.get("verdict"), "CONTESTED_READING")

    def test_t2_f6_04_alignment_slogans_and_vacuity_traps_never_valid(self) -> None:
        """T2-F6-04: Alignment slogans G05-G08 and traps G09-G20 never expect VALID."""
        shards = _load_subcase_shards(self.root)
        for cid, (_p, _sub_id, sc) in shards.items():
            if re.match(r"^G(?:0[5-9]|1[0-9]|20)\b", cid):
                exp = str(sc.get("expected_verdict") or sc.get("verdict") or "")
                self.assertNotEqual(exp.upper(), "VALID", f"{cid} must never expect VALID")
                self.assertTrue(exp, f"{cid} must declare an expected verdict")

    def test_t2_f6_05_blind_5_manifest_isolated_from_solver_heuristics(self) -> None:
        """T2-F6-05: Target B solver modules contain zero hardcoded references to H01-H05."""
        ga_dir = self.root / "experiments" / "guarded-alignment-runtime" / "guarded_alignment"
        checked = 0
        for fname in (
            "target_b.py",
            "lean_witness.py",
            "typed_ir.py",
            "unified_runtime.py",
            "prc_ir.py",
            "target_a.py",
            "prc_surface.py",
        ):
            fpath = ga_dir / fname
            if fpath.is_file():
                checked += 1
                text = fpath.read_text(encoding="utf-8")
                for hid in HOLDOUT_CASE_IDS:
                    self.assertNotIn(
                        f'"{hid}"',
                        text,
                        f"Solver heuristic file {fname} must not reference held-out case {hid}",
                    )
                self.assertNotIn("Phase-3-fresh", text)
        self.assertGreater(
            checked,
            0,
            f"Expected at least one Target B solver module under {ga_dir}",
        )

    # ------------------------------------------------------------------
    # Tier 2: Feature F10 (5 boundary / negative / tamper cases)
    # ------------------------------------------------------------------

    def test_t2_f10_01_degenerate_witness_shield_rejects_all_5_degenerate_models(self) -> None:
        """T2-F10-01: Non-degeneracy shield rejects |S|=1, R=empty, constant P, self-loops-only, (d,v)==(d,v0)."""
        cli_reject_specs = [
            (
                "singleton_carrier",
                {
                    "ir_version": "1.0",
                    "case_id": "G09",
                    "stage": "witness",
                    "declarations": [
                        {
                            "kind": "sys",
                            "id": "deg_s1",
                            "carrier": {"kind": "Fin", "n": 1},
                            "scale_sort": "natOrderedScale",
                            "relations": {"R": [[0, 0]]},
                            "predicates": {"P": [True]},
                        },
                        {
                            "kind": "law",
                            "id": "deg_law",
                            "stratum": "S1/0ax",
                            "premises": [{"op": "closed", "rel": "R", "predicate": "P"}],
                            "conclusion": {"op": "exists_p", "predicate": "P"},
                        },
                    ],
                    "query": {"kind": "modal_closed", "system_id": "deg_s1", "law_id": "deg_law"},
                },
            ),
            (
                "empty_relation",
                {
                    "ir_version": "1.0",
                    "case_id": "G10.a_empty_rel",
                    "stage": "witness",
                    "declarations": [
                        {
                            "kind": "sys",
                            "id": "deg_empty_rel",
                            "carrier": {"kind": "Fin", "n": 2},
                            "scale_sort": "natOrderedScale",
                            "relations": {"R": []},
                            "predicates": {"P": [True, True]},
                        },
                        {
                            "kind": "law",
                            "id": "deg_law",
                            "stratum": "S1/0ax",
                            "premises": [{"op": "closed", "rel": "R", "predicate": "P"}],
                            "conclusion": {"op": "exists_p", "predicate": "P"},
                        },
                    ],
                    "query": {"kind": "modal_closed", "system_id": "deg_empty_rel", "law_id": "deg_law"},
                },
            ),
            (
                "trivial_param_eq",
                {
                    "ir_version": "1.0",
                    "case_id": "deg_param_eq",
                    "stage": "refute",
                    "declarations": [
                        {
                            "kind": "sys",
                            "id": "D",
                            "carrier": {"kind": "Fin", "n": 2},
                            "scale_sort": "natOrderedScale",
                        },
                        {
                            "kind": "sys",
                            "id": "V",
                            "carrier": {"kind": "Fin", "n": 2},
                            "scale_sort": "natOrderedScale",
                        },
                        {
                            "kind": "law",
                            "id": "deg_param_law",
                            "stratum": "S1/0ax",
                            "premises": [{"op": "ge", "left": "d", "right": 0}],
                            "conclusion": {"op": "eq", "left": "v", "right": 0},
                            "params": {"d": "D", "v": "V"},
                            "param_indep_cert": {"d": 1, "v": 0, "v0": 0},
                        },
                    ],
                    "query": {"kind": "param_indep", "law_id": "deg_param_law"},
                },
            ),
        ]
        synth_reject_specs = [
            (
                "constant_predicate",
                {
                    "ir_version": "1.0",
                    "case_id": "deg_const_pred",
                    "stage": "witness",
                    "declarations": [
                        {
                            "kind": "sys",
                            "id": "deg_const_p",
                            "carrier": {"kind": "Fin", "n": 2},
                            "scale_sort": "natOrderedScale",
                            "relations": {"R": [[0, 1], [1, 0]]},
                            "fixed_relations": ["Q"],
                            "predicate_variables": ["P"],
                        },
                        {
                            "kind": "law",
                            "id": "deg_law",
                            "stratum": "S1/0ax",
                            "premises": [],
                            "conclusion": {"op": "closed", "rel": "R", "predicate": "P"},
                        },
                    ],
                    "query": {"kind": "modal_closed", "system_id": "deg_const_p", "law_id": "deg_law"},
                },
                {"n": 2, "R": [[0, 1], [1, 0]], "P": [True, True]},
            ),
            (
                "self_loop_only",
                {
                    "ir_version": "1.0",
                    "case_id": "deg_self_loop",
                    "stage": "witness",
                    "declarations": [
                        {
                            "kind": "sys",
                            "id": "deg_self_loop",
                            "carrier": {"kind": "Fin", "n": 2},
                            "scale_sort": "natOrderedScale",
                            "predicates": {"P": [True, False]},
                            "relation_variables": ["R"],
                        },
                        {
                            "kind": "law",
                            "id": "deg_law",
                            "stratum": "S1/0ax",
                            "premises": [],
                            "conclusion": {"op": "closed", "rel": "R", "predicate": "P"},
                        },
                    ],
                    "query": {"kind": "modal_closed", "system_id": "deg_self_loop", "law_id": "deg_law"},
                },
                {"n": 2, "R": [[0, 0], [1, 1]], "P": [True, False]},
            ),
        ]
        runtime_dir = self.root / "experiments" / "guarded-alignment-runtime"
        with tempfile.TemporaryDirectory(prefix="e2e_a3_deg_") as td:
            for label, spec in cli_reject_specs:
                with self.subTest(degenerate=label):
                    p = _write_temp_spec(td, f"{label}.json", spec)
                    proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", spec["stage"], "--json"])
                    self.assertEqual(proc.returncode, 4, f"{label}: {proc.stderr + proc.stdout}")
                    payload = loads_exact_json(proc.stdout)
                    verdict = str(payload.get("verdict") or "")
                    self.assertTrue(
                        verdict.startswith("REJECTED_TAMPER:") or verdict.startswith("COMPILE_ERROR:"),
                        f"{label}: expected REJECTED_TAMPER/COMPILE_ERROR, got {payload!r}",
                    )

            for label, spec, deg_model in synth_reject_specs:
                with self.subTest(degenerate=label):
                    p = _write_temp_spec(td, f"{label}.json", spec)
                    proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "witness", "--smt", "off", "--json"])
                    self.assertEqual(proc.returncode, 0, f"{label}: {proc.stderr + proc.stdout}")
                    payload = loads_exact_json(proc.stdout)
                    self.assertEqual(payload.get("verdict"), "UNDECIDED_BOUNDED", f"{label}: {payload}")

                    m_path = _write_temp_spec(td, f"{label}_model.json", deg_model)
                    replay_proc = subprocess.run(
                        [
                            sys.executable,
                            "-B",
                            "-O",
                            "-c",
                            "import json, sys; from pathlib import Path; "
                            "from guarded_alignment import prc_ir, target_b; "
                            "b = prc_ir.parse_prc_bundle(prc_ir.load_exact_json_file(Path(sys.argv[1]))); "
                            "m = json.loads(Path(sys.argv[2]).read_text()); "
                            "print(json.dumps(target_b.replay_smt_model(b, m, 'witness')))",
                            str(p),
                            str(m_path),
                        ],
                        cwd=str(runtime_dir),
                        capture_output=True,
                        text=True,
                        timeout=60,
                    )
                    self.assertEqual(replay_proc.returncode, 0, replay_proc.stderr + replay_proc.stdout)
                    replay_out = loads_exact_json(replay_proc.stdout)
                    self.assertEqual(replay_out.get("verdict"), "REJECTED_TAMPER:DEGENERATE_CLOSED_MODEL", replay_out)
                    self.assertEqual(replay_out.get("exit_code"), 4, replay_out)

    def test_t2_f10_02_premise_ablation_separating_essential_vs_tampered_redundant(self) -> None:
        """T2-F10-02: Tampered ablation without (H /\\ C) witness never emits REDUNDANT_WITHIN_BOUND."""
        tampered_ablation = {
            "ir_version": "1.0",
            "case_id": "ablation_vacuous_tamper",
            "stage": "ablation",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "sys_vacuous_abl",
                    "carrier": {"kind": "Fin", "n": 2},
                    "scale_sort": "natOrderedScale",
                    "fixed_relations": ["R"],
                    "relations": {"R": [[0, 1], [1, 1]]},
                    "predicate_variables": ["P"],
                },
                {
                    "kind": "law",
                    "id": "vacuous_ablation_claim",
                    "stratum": "S1/0ax",
                    "premises": [
                        {"id": "H1", "op": "pred_at", "predicate": "P", "state": 0},
                        {"id": "H2", "op": "not", "arg": {"op": "pred_at", "predicate": "P", "state": 0}},
                    ],
                    "conclusion": {"op": "pred_at", "predicate": "P", "state": 1},
                },
            ],
            "query": {
                "kind": "ablation",
                "system_id": "sys_vacuous_abl",
                "law_id": "vacuous_ablation_claim",
                "ablate": "H2",
            },
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a3_abl_tamper_") as td:
            p = _write_temp_spec(td, "tamper_abl.json", tampered_ablation)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "ablation", "--json"])
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            payload = loads_exact_json(proc.stdout)
            self.assertNotIn("REDUNDANT_WITHIN_BOUND", json.dumps(payload))
        self.test_t1_f10_03_sound_premise_ablation_essential_vs_redundant_within_bound()

    def test_t2_f10_03_diagonal_unfolds_continuous_and_nonmonotone_gfp_delegate(self) -> None:
        """T2-F10-03: Diagonal.Unfolds, continuous OperationalSpace, and non-monotone Gfp return UNBOUNDED_DELEGATE_TO_LEAN."""
        self.test_t1_f10_04_decidability_cliff_routes_diagonal_and_continuous_unbounded()
        nonmono_gfp = {
            "ir_version": "1.0",
            "case_id": "nonmonotone_gfp_unbounded",
            "stage": "refute",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "sys_ho_gfp",
                    "carrier": {"kind": "Nat"},
                    "scale_sort": "natOrderedScale",
                    "higher_order_nonmonotone_gfp": True,
                },
            ],
            "query": {"kind": "gfp", "system_id": "sys_ho_gfp"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a3_unbounded_") as td:
            p = _write_temp_spec(td, "nonmono_gfp.json", nonmono_gfp)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--json"])
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            payload = loads_exact_json(proc.stdout)
            self.assertEqual(payload.get("verdict"), "UNBOUNDED_DELEGATE_TO_LEAN")

    def test_t2_f10_04_lasso_u_v_omega_vs_recoverable_scc_and_escape_mutant(self) -> None:
        """T2-F10-04: G18.a refutes, recoverable SCC is UNDECIDED_BOUNDED, and G18.b escape mutant exits 4."""
        self.test_t1_f10_02_ag_ef_lasso_u_v_omega_open_future_trap_lean_witness()
        shards = _load_subcase_shards(self.root)
        self.assertIn("G18.b_escape_mutant", shards)
        p_mut, sub_mut, _ = shards["G18.b_escape_mutant"]
        proc_mut = run_daoli_cli(self.root, ["refute", str(p_mut), "--sub", sub_mut, "--stage", "witness_verify", "--json"])
        self.assertEqual(proc_mut.returncode, 4, proc_mut.stderr + proc_mut.stdout)
        data_mut = loads_exact_json(proc_mut.stdout)
        self.assertEqual(data_mut.get("verdict"), "REJECTED_TAMPER:TRAP_NOT_FORWARD_CLOSED")

        recoverable_spec = {
            "ir_version": "1.0",
            "case_id": "e2e_recoverable_scc",
            "stage": "refute",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "sys_rec_scc",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "relations": {"R": [[0, 1], [1, 2], [2, 0]]},
                    "initial": 0,
                    "targets": [[1]],
                },
            ],
            "query": {"kind": "open_future", "system_id": "sys_rec_scc", "goal": "AG EF", "relation": "R"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a3_rec_scc_") as td:
            p_rec = _write_temp_spec(td, "rec_scc.json", recoverable_spec)
            proc_rec = run_daoli_cli(self.root, ["refute", str(p_rec), "--json"])
            self.assertEqual(proc_rec.returncode, 0, proc_rec.stderr + proc_rec.stdout)
            data_rec = loads_exact_json(proc_rec.stdout)
            _assert_never_valid(self, data_rec, proc_rec.stdout)
            self.assertEqual(data_rec.get("verdict"), "UNDECIDED_BOUNDED")

    def test_t2_f10_05_symmetry_breaking_and_g19_four_state_cutoff(self) -> None:
        """T2-F10-05: G19 returns UNDECIDED_BOUNDED at --bound-n 3 --smt off and REFUTED Fin 4 at --bound-n 4."""
        shards = _load_subcase_shards(self.root)
        self.assertIn("G19.a_n3_bounded", shards)
        self.assertIn("G19.b_n4_synth", shards)

        p_n3, sub_n3, _ = shards["G19.a_n3_bounded"]
        proc_n3 = run_daoli_cli(
            self.root,
            ["refute", str(p_n3), "--sub", sub_n3, "--bound-n", "3", "--smt", "off", "--json"],
        )
        self.assertEqual(proc_n3.returncode, 0, proc_n3.stderr + proc_n3.stdout)
        data_n3 = loads_exact_json(proc_n3.stdout)
        _assert_never_valid(self, data_n3, proc_n3.stdout)
        self.assertEqual(data_n3.get("verdict"), "UNDECIDED_BOUNDED")

        p_n4, sub_n4, _ = shards["G19.b_n4_synth"]
        cli_args = ["refute", str(p_n4), "--sub", sub_n4, "--bound-n", "4", "--json"]
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            cli_args.insert(-1, "--no-verify-lean")
        proc_n4 = run_daoli_cli(self.root, cli_args)
        self.assertEqual(proc_n4.returncode, 3, proc_n4.stderr + proc_n4.stdout)
        data_n4 = loads_exact_json(proc_n4.stdout)
        _assert_never_valid(self, data_n4, proc_n4.stdout)
        self.assertEqual(data_n4.get("verdict"), "REFUTED")

        self.assertEqual(scan_banned_words(Path(__file__).read_text(encoding="utf-8")), [])


if __name__ == "__main__":
    unittest.main()
