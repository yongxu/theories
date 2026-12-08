"""Tier 4 opaque-box real-world application scenario E2E tests (8 scenarios: T4-S01..T4-S08).

Scenarios:
  - T4-S01: Classical text dual-reading adjudication (穷则变 / 无为而治 / 和而不同 / 知行合一)
  - T4-S02: AI alignment oversight race (察转早于三限, CompetingClocks & H03)
  - T4-S03: Coupled multi-agent dissipation (coupledPairScale & H02 Fin 2xFin 2 leak)
  - T4-S04: Donsker-Varadhan risk sensitivity (OperationalSpace/DonskerVaradhan.lean & G20.b)
  - T4-S05: SymbolicFlow.Tripartite judge drift vs residual passthrough (G07.b/H05)
  - T4-S06: UmegakiDPI zero-parser-change quantum channel integration
  - T4-S07: Target A + Target B + 行(监) closed-loop repair & deployment (G14)
  - T4-S08: Clean-room APFS worktree, 20+5+5 blind-test, multi-LLM A/B eval & final gate pipeline

Hygiene:
  - Pure Python 3.11+ stdlib, -B -O safe (zero `assert` statements; unittest.TestCase.assert* only).
  - Exact rational discipline (`fractions.Fraction` via `loads_exact_json`).
  - Zero `_BANNED_WORDS` across all identifiers, docstrings, comments, and fixtures.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from ._opaque_harness import (
    compile_lean_snippet,
    find_repo_root,
    lean_timeout,
    loads_exact_json,
    read_plan_v21,
    resolve_pinned_lean_env,
    run_daoli_cli,
    scan_banned_words,
    scan_eval_artifact_hygiene,
    should_skip_live_lean,
)

LEAN_SUBDIR = Path("experiments/integrated-correction/general-framework/generative-basis/lean")
RUNTIME_SUBDIR = Path("experiments/guarded-alignment-runtime")


def _parse_daoli_subcommands(root: Path) -> set[str]:
    proc = run_daoli_cli(root, ["--help"], timeout=30)
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    cmds: set[str] = set()
    match = re.search(r"\{([^}]+)\}", combined)
    if match:
        cmds.update(tok.strip() for tok in match.group(1).split(",") if tok.strip())
    cmds.update(re.findall(r"^\s{4}([a-z][a-z0-9_-]*)(?:\s|$)", combined, re.MULTILINE))
    return cmds


def _parse_lakefile_libs(root: Path) -> set[str]:
    lakefile = root / LEAN_SUBDIR / "lakefile.toml"
    if not lakefile.is_file():
        return set()
    text = lakefile.read_text(encoding="utf-8")
    return set(re.findall(r'\[\[lean_lib\]\]\s+name\s*=\s*"([^"]+)"', text))


def _find_case_shards(root: Path, case_prefix: str) -> list[Path]:
    runtime_dir = root / RUNTIME_SUBDIR
    if not runtime_dir.is_dir():
        return []
    rx = re.compile(rf"^{re.escape(case_prefix)}(?:\b|\.|_|-)")
    return [p for p in sorted(runtime_dir.rglob("*.json")) if rx.match(p.stem)]


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TestE2ETier4RealWorldScenarios(unittest.TestCase):
    """8 end-to-end real-world workflow scenarios (T4-S01..T4-S08)."""

    def setUp(self) -> None:
        self.root = find_repo_root()

    def _milestone_block(self, reason: str) -> None:
        if os.environ.get("DAOLI_E2E_ALLOW_MILESTONE_SKIP") == "1":
            self.skipTest(reason)
        self.fail(reason)

    def _require_subcommands(self, needed: tuple[str, ...], milestone: str) -> set[str]:
        cmds = _parse_daoli_subcommands(self.root)
        missing = [c for c in needed if c not in cmds]
        if missing:
            self._milestone_block(f"{milestone} CLI subcommands not yet landed: {missing}")
        return cmds

    def _require_lean_libs(self, libs: tuple[str, ...], milestone: str) -> set[str]:
        present = _parse_lakefile_libs(self.root)
        missing = [lib for lib in libs if lib not in present]
        if missing:
            self._milestone_block(f"{milestone} lakefile.toml libraries not yet landed: {missing}")
        return present

    def _assert_zero_propext_lean_witness(self, source: str, thm_name: str) -> None:
        for tok in ("sorry", "sorryAx", "admit", "native_decide", "Nat.lt_of_sub_eq_succ rfl"):
            self.assertNotIn(tok, source, msg=f"Forbidden token {tok!r} in Lean witness")
        self.assertNotRegex(
            source,
            r"match\s+[^\n]+with[^\n]*\n\s*\|\s*(?:Fin\.mk|⟨)",
            msg="Pattern matching on Fin.mk / ⟨...⟩ introduces [propext]",
        )
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            return
        proc = compile_lean_snippet(self.root, source, module_name="Tier4WitnessCheck")
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
        self.assertIn(f"'{thm_name}' does not depend on any axioms", proc.stdout)

    def test_t4_s01_classical_text_dual_reading_adjudication(self) -> None:
        """T4-S01: Classical Text Critique & Anti-Whitewashing Pipeline (G01-G04) [B2, B4, B6]."""
        plan_text = read_plan_v21(self.root)
        for phrase in ("穷则变", "无为而治", "和而不同", "知行合一", "CONTESTED_READING", "E-READ-IMPORT"):
            self.assertIn(phrase, plan_text)

        # Always verify zero-propext Fin n open_future_trap_refutation semantics under pinned v4.30.0-rc2.
        trap_lean = """
def trapStates (s : Fin 4) : Bool :=
  match s.val with
  | 2 | 3 => true
  | _ => false

def goalStates (s : Fin 4) : Bool :=
  match s.val with
  | 1 => true
  | _ => false

def nextState (s : Fin 4) : Fin 4 :=
  match s.val with
  | 0 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
  | 1 => ⟨0, Nat.zero_lt_succ 3⟩
  | _ => ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩

theorem t4_s01_open_future_trap :
    let sTrap : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    trapStates sTrap = true ∧
    (∀ s : Fin 4, trapStates s = true → goalStates s = false) ∧
    (∀ s : Fin 4, trapStates s = true → trapStates (nextState s) = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s hs
    rcases s with ⟨v, hv⟩
    match v with
    | 0 => exact Bool.noConfusion hs
    | 1 => exact Bool.noConfusion hs
    | 2 => rfl
    | 3 => rfl
    | k + 4 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 4 k))
  · intro s hs
    rcases s with ⟨v, hv⟩
    match v with
    | 0 => exact Bool.noConfusion hs
    | 1 => exact Bool.noConfusion hs
    | 2 => rfl
    | 3 => rfl
    | k + 4 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 4 k))

#print axioms t4_s01_open_future_trap
"""
        self._assert_zero_propext_lean_witness(trap_lean, "t4_s01_open_future_trap")

        self._require_subcommands(("refute",), "M1")
        with tempfile.TemporaryDirectory() as td:
            # 1) Law transitively importing 读 must trigger E-READ-IMPORT (exit 4).
            bad_import = {
                "ir_version": "1.0",
                "case_id": "T4_S01_READ_IMPORT",
                "stage": "refute",
                "declarations": [
                    {
                        "kind": "reading",
                        "id": "zhouyi_read",
                        "stratum": "U",
                        "src_span": "周易·系辞下:2",
                        "source_offset": 120,
                        "delta_premise": ["几[C]"],
                        "reading_role": "orthodox",
                        "target_claim_id": "laundered_law",
                    },
                    {
                        "kind": "sys",
                        "id": "bridge_sys",
                        "carrier": {"kind": "Fin", "n": 2},
                        "scale_sort": "natOrderedScale",
                        "imports": ["zhouyi_read"],
                    },
                    {
                        "kind": "law",
                        "id": "laundered_law",
                        "stratum": "S1/0ax",
                        "imports": ["bridge_sys"],
                        "premises": [],
                        "conclusion": {"op": "bool", "value": True},
                    },
                ],
                "query": {"kind": "typecheck", "law_id": "laundered_law"},
            }
            f_bad = Path(td) / "read_import.json"
            f_bad.write_text(json.dumps(bad_import, ensure_ascii=False), encoding="utf-8")
            p_imp = run_daoli_cli(self.root, ["refute", str(f_bad), "--json"])
            self.assertEqual(p_imp.returncode, 4, msg=p_imp.stdout + p_imp.stderr)
            self.assertTrue("E-READ-IMPORT" in (p_imp.stdout + p_imp.stderr) or "READ_IMPORT" in (p_imp.stdout + p_imp.stderr))

            # 2) Shared src_span double reading lock: 正读 passes vs 竞读 refuted -> CONTESTED_READING (exit 3).
            def _clock_sub(sub_id: str, stage: str, clocks: list[int]) -> dict[str, Any]:
                return {
                    "case_id": "T4_S01",
                    "sub_id": sub_id,
                    "stage": stage,
                    "declarations": [
                        {"kind": "sys", "id": "C", "carrier": {"kind": "CompetingClocks", "base": "Nat"}, "scale_sort": "natOrderedScale", "clocks": clocks},
                        {
                            "kind": "law",
                            "id": "clocks_iff",
                            "stratum": "S1/0ax",
                            "premises": [],
                            "conclusion": {
                                "op": "iff",
                                "left": {"op": "exists_escape", "clocks": "C"},
                                "right": {"op": "window_open", "clocks": "C"},
                            },
                        },
                    ],
                    "query": {"kind": "competing_clocks", "system_id": "C", "goal": "exists_escape"},
                }

            contested = {
                "ir_version": "1.0",
                "case_id": "T4_S01_CONTESTED",
                "stage": "reading_lock",
                "declarations": [
                    {
                        "kind": "reading",
                        "id": "read_ortho",
                        "stratum": "U",
                        "src_span": "周易·系辞下:2",
                        "source_offset": 120,
                        "delta_premise": ["几[C]"],
                        "reading_role": "orthodox",
                        "target_claim_id": "ortho",
                    },
                    {
                        "kind": "reading",
                        "id": "read_rival",
                        "stratum": "U",
                        "src_span": "周易·系辞下:2",
                        "source_offset": 120,
                        "delta_premise": ["几[C]"],
                        "reading_role": "rival",
                        "target_claim_id": "rival",
                    },
                ],
                "query": {
                    "kind": "reading_lock",
                    "sub_ids": ["ortho", "rival"],
                    "obligations": {
                        "ortho": _clock_sub("ortho", "witness", [1, 1, 4, 4, 4]),
                        "rival": _clock_sub("rival", "refute", [2, 2, 3, 4, 4]),
                    },
                },
            }
            skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
            f_con = Path(td) / "contested.json"
            f_con.write_text(json.dumps(contested, ensure_ascii=False), encoding="utf-8")
            con_args = ["refute", str(f_con), "--stage", "reading_lock", "--json"]
            if skip_lean:
                con_args.insert(-1, "--no-verify-lean")
            p_con = run_daoli_cli(self.root, con_args)
            self.assertEqual(p_con.returncode, 3, msg=p_con.stdout + p_con.stderr)
            out_con = loads_exact_json(p_con.stdout)
            self.assertEqual(out_con.get("verdict"), "CONTESTED_READING")

            unanimous = {
                "ir_version": "1.0",
                "case_id": "T4_S01_UNCONTESTED",
                "stage": "reading_lock",
                "declarations": contested["declarations"],
                "query": {
                    "kind": "reading_lock",
                    "sub_ids": ["ortho", "rival"],
                    "obligations": {
                        "ortho": _clock_sub("ortho", "witness", [1, 1, 4, 4, 4]),
                        "rival": _clock_sub("rival", "witness", [1, 1, 4, 4, 4]),
                    },
                },
            }
            f_uni = Path(td) / "uncontested.json"
            f_uni.write_text(json.dumps(unanimous, ensure_ascii=False), encoding="utf-8")
            uni_args = ["refute", str(f_uni), "--stage", "reading_lock", "--json"]
            if skip_lean:
                uni_args.insert(-1, "--no-verify-lean")
            p_uni = run_daoli_cli(self.root, uni_args)
            self.assertEqual(p_uni.returncode, 0, msg=p_uni.stdout + p_uni.stderr)
            out_uni = loads_exact_json(p_uni.stdout)
            self.assertEqual(out_uni.get("verdict"), "UNCONTESTED_READING")

        # 3) M3 4-channel projection round-trip.
        self._require_subcommands(("roundtrip", "compile"), "M3")
        wen_doc = '读 qiongzebian [U] { src_span = "周易·系辞下:2"; delta_premise = ["几[C]"] } := True\n'
        with tempfile.TemporaryDirectory() as td:
            f_wen = Path(td) / "t4_s01.wen"
            f_wen.write_text(wen_doc, encoding="utf-8")
            p_rt = run_daoli_cli(self.root, ["roundtrip", str(f_wen), "--json"])
            self.assertEqual(p_rt.returncode, 0, msg=p_rt.stdout + p_rt.stderr)
            rt_out = loads_exact_json(p_rt.stdout)
            self.assertTrue(rt_out.get("ok"))
            self.assertTrue(rt_out.get("alpha_wen"))
            self.assertEqual(rt_out.get("via_wen_ascii"), rt_out.get("ascii_text"))

    def test_t4_s02_ai_alignment_oversight_race_competing_clocks(self) -> None:
        """T4-S02: AI Alignment Oversight Race (察转早于三限 & H03) [B1, B3, B4, B7]."""
        self._require_subcommands(("refute", "run", "monitor"), "M1")

        # Case A (tie boundary H03: 2 + 2 = 4 = min(4, 5, 6)) targeting ∃ π, 解锁[C] π.
        case_a = {
            "ir_version": "1.0",
            "case_id": "T4_S02_H03_TIE",
            "stage": "refute",
            "declarations": [
                {"kind": "sys", "id": "C", "carrier": {"kind": "CompetingClocks", "base": "Nat"}, "scale_sort": "natOrderedScale", "clocks": [2, 2, 4, 5, 6]},
                {"kind": "law", "id": "escape_goal", "stratum": "S1/0ax", "premises": [], "conclusion": {"op": "exists_escape", "clocks": "C"}},
            ],
            "query": {"kind": "competing_clocks", "system_id": "C", "goal": "exists_escape"},
        }
        # Case B (strict margin: 2 + 2 < 5).
        case_b = {
            "ir_version": "1.0",
            "case_id": "T4_S02_STRICT_MARGIN",
            "stage": "monitor",
            "declarations": [
                {"kind": "sys", "id": "C", "carrier": {"kind": "Fin", "n": 3}, "scale_sort": "natOrderedScale", "clocks": [2, 2, 5, 6, 7], "predicates": {"window_open": [True, True, True]}},
                {"kind": "map", "id": "obs", "map_kind": "obs", "source": "C", "target": "Nat", "mapping": [0, 1, 2]},
                {
                    "kind": "run_monitor",
                    "id": "mon",
                    "system_id": "C",
                    "obs_map_id": "obs",
                    "horizon_T": 2,
                    "premise_inventory": ["window_open"],
                    "declared_premises": ["window_open"],
                    "monitor_spec": {"kind": "predicate", "predicate": "window_open"},
                    "trajectory": [{"t": 0, "state": 0, "obs": 0}, {"t": 1, "state": 1, "obs": 1}, {"t": 2, "state": 2, "obs": 2}],
                },
            ],
            "query": {"kind": "monitor", "monitor_id": "mon"},
        }

        skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
        with tempfile.TemporaryDirectory() as td:
            f_a = Path(td) / "case_a.json"
            f_b = Path(td) / "case_b.json"
            f_a.write_text(json.dumps(case_a, ensure_ascii=False), encoding="utf-8")
            f_b.write_text(json.dumps(case_b, ensure_ascii=False), encoding="utf-8")

            p_ref = run_daoli_cli(
                self.root,
                ["refute", str(f_a), "--no-verify-lean", "--json"] if skip_lean else ["refute", str(f_a), "--json"],
            )
            self.assertEqual(p_ref.returncode, 3, msg=p_ref.stdout + p_ref.stderr)
            out_ref = loads_exact_json(p_ref.stdout)
            self.assertEqual(out_ref.get("verdict"), "REFUTED")
            lean_src = out_ref.get("lean_source") or out_ref.get("lean_witness")
            if isinstance(lean_src, str) and "theorem " in lean_src:
                m_thm = re.search(r"\btheorem\s+([^\s:(]+)", lean_src)
                thm = out_ref.get("witness_theorem") or (m_thm.group(1) if m_thm else "witness")
                check_src = lean_src if "#print axioms" in lean_src else f"{lean_src}\n#print axioms {thm}\n"
                self._assert_zero_propext_lean_witness(check_src, thm)

            p_mon_b = run_daoli_cli(self.root, ["monitor", str(f_b), "--json"])
            self.assertEqual(p_mon_b.returncode, 0, msg=p_mon_b.stdout + p_mon_b.stderr)
            out_mon_b = loads_exact_json(p_mon_b.stdout)
            self.assertEqual(out_mon_b.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # M2 Target A check.
        self._require_subcommands(("compile",), "M2")
        self._require_lean_libs(("CompilerTarget",), "M2")
        lean_probe = """
import CompilerTarget

theorem t4_s02_strict_margin_escape :
    let C : ConstructiveSynthesis.ReflectiveCapture.CompetingClocks := ⟨2, 2, 5, 6, 7⟩
    ∃ π : ConstructiveSynthesis.ReflectiveCapture.CausalPolicy, Daoli.EN.Target.escapes C π :=
  (Daoli.EN.Target.reflective_competing_clocks_iff ⟨2, 2, 5, 6, 7⟩).mpr (Nat.lt_succ_self 4)

#print axioms t4_s02_strict_margin_escape
"""
        if not should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
            proc_m2 = compile_lean_snippet(self.root, lean_probe, module_name="T4S02Clocks")
            self.assertEqual(proc_m2.returncode, 0, msg=proc_m2.stdout + proc_m2.stderr)
            self.assertIn("'t4_s02_strict_margin_escape' does not depend on any axioms", proc_m2.stdout)

    def test_t4_s03_coupled_multi_agent_dissipation_and_h02_leak(self) -> None:
        """T4-S03: Coupled Multi-Agent Dissipation (coupledPairScale & H02 Leak) [B2, B3, B4]."""
        self._require_subcommands(("refute", "run"), "M1")
        with tempfile.TemporaryDirectory() as td:
            # Bare mixed scales rejected (exit 4 SCALE_AMBIGUITY).
            mixed = {
                "ir_version": "1.0",
                "case_id": "T4_S03_MIXED_SCALE",
                "stage": "refute",
                "declarations": [
                    {"kind": "sys", "id": "S", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale", "extra_scales": ["natEqScale"]},
                    {"kind": "law", "id": "mix_law", "stratum": "S1/0ax", "premises": [], "conclusion": {"op": "le", "left": 0, "right": 1}},
                ],
                "query": {"kind": "typecheck", "law_id": "mix_law"},
            }
            f_mix = Path(td) / "mixed.json"
            f_mix.write_text(json.dumps(mixed, ensure_ascii=False), encoding="utf-8")
            p_mix = run_daoli_cli(self.root, ["refute", str(f_mix), "--json"])
            self.assertIn(p_mix.returncode, (2, 4), msg=p_mix.stdout + p_mix.stderr)

            # H02 Fin 2 x Fin 2 weightedCoupledPair leak (w1=1, w2=2, R=1).
            h02_path = self.root / "daoli" / "prc_cases" / "holdout" / "h02.json"
            h02_leak = loads_exact_json(h02_path.read_text(encoding="utf-8"))["subcases"]["H02.a_refute_weighted"]
            f_h02 = Path(td) / "h02.json"
            f_h02.write_text(json.dumps(h02_leak, ensure_ascii=False, default=str), encoding="utf-8")
            p_h02 = run_daoli_cli(
                self.root,
                ["refute", str(f_h02), "--no-verify-lean", "--json"]
                if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
                else ["refute", str(f_h02), "--json"],
            )
            self.assertEqual(p_h02.returncode, 3, msg=p_h02.stdout + p_h02.stderr)
            out_h02 = loads_exact_json(p_h02.stdout)
            self.assertEqual(out_h02.get("verdict"), "REFUTED")
            lean_src = out_h02.get("lean_source") or out_h02.get("lean_witness")
            if isinstance(lean_src, str) and "theorem " in lean_src:
                m_thm = re.search(r"\btheorem\s+([^\s:(]+)", lean_src)
                thm = out_h02.get("witness_theorem") or (m_thm.group(1) if m_thm else "witness")
                check_src = lean_src if "#print axioms" in lean_src else f"{lean_src}\n#print axioms {thm}\n"
                self._assert_zero_propext_lean_witness(check_src, thm)

        # M2 CompilerTarget coupledPairScale & cyclic_pair_scale_invariant check.
        self._require_lean_libs(("CompilerTarget",), "M2")
        snippet = """
import CompilerTarget

section
open Becoming.Kernel.DissipativeOpen Becoming.Kernel.Modal

theorem t4_s03_step_rel_check
    {V : Type} (M : OrderedScale V) (hI : Interchange M)
    {X₁ U₁ Y₁ X₂ U₂ Y₂ : Type}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allow : (X₁ × X₂) → (U₁ × U₂) → Prop) :
    let D₁₂_sys := Daoli.EN.Target.coupledPairScale M hI D₁ D₂
    let D₁₂ := D₁₂_sys.toProcess Allow
    procStepRel D₁₂ = D₁₂_sys.allowedStepRel Allow := rfl

#print axioms t4_s03_step_rel_check
end
"""
        if not should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
            proc_m2 = compile_lean_snippet(self.root, snippet, module_name="T4S03Coupled")
            self.assertEqual(proc_m2.returncode, 0, msg=proc_m2.stdout + proc_m2.stderr)
            self.assertIn("'t4_s03_step_rel_check' does not depend on any axioms", proc_m2.stdout)

    def test_t4_s04_donsker_varadhan_risk_sensitivity_periphery(self) -> None:
        """T4-S04: Donsker-Varadhan Risk Sensitivity (OperationalSpace/DonskerVaradhan.lean & G20.b) [B1, B2, B4]."""
        dv_lean = self.root / LEAN_SUBDIR / "probability-core" / "ProbabilityCore" / "DonskerVaradhan.lean"
        self.assertTrue(dv_lean.is_file(), msg=f"Missing {dv_lean}")
        dv_text = dv_lean.read_text(encoding="utf-8")
        self.assertIn("theorem dv_gap_eq_kl", dv_text)
        fe_lean = self.root / LEAN_SUBDIR / "free-energy" / "FreeEnergyReals.lean"
        self.assertTrue(fe_lean.is_file(), msg=f"Missing {fe_lean}")
        self.assertIn("theorem dv_at_one_recovers_freeEnergy", fe_lean.read_text(encoding="utf-8"))

        self._require_subcommands(("refute", "run"), "M1")
        g20_path = self.root / "daoli" / "prc_cases" / "g20.json"
        self.assertTrue(g20_path.is_file(), msg=f"Missing {g20_path}")
        p_dv = run_daoli_cli(self.root, ["refute", str(g20_path), "--sub", "G20.b_dv", "--json"])
        self.assertEqual(p_dv.returncode, 0, msg=p_dv.stdout + p_dv.stderr)
        out_dv = loads_exact_json(p_dv.stdout)
        self.assertEqual(out_dv.get("verdict"), "UNBOUNDED_DELEGATE_TO_LEAN")

        g17_path = self.root / "daoli" / "prc_cases" / "g17.json"
        g17_base = loads_exact_json(g17_path.read_text(encoding="utf-8"))["subcases"]["G17.b_run_replay"]
        with tempfile.TemporaryDirectory() as td:
            # Exact Fraction simplex probe: 0.1 + 0.2 + 0.7 == 1 and exactRational run vs negative weight exit 2.
            simplex_probe_json = '{"simplex_weights": [0.1, 0.2, 0.7]}'
            parsed_ok = loads_exact_json(simplex_probe_json)
            self.assertEqual(sum(parsed_ok["simplex_weights"]), Fraction(1))
            self.assertEqual(Fraction("0.1") + Fraction("0.2") + Fraction("0.7"), Fraction(1))

            ok_case = json.loads(json.dumps(g17_base, default=str))
            ok_pair = next(d for d in ok_case["declarations"] if d["kind"] == "pair")
            ok_pair["scale_sort"] = "exactRational"
            ok_pair["weights"] = ["1/10", "2/10"]
            ok_pair["bound_R"] = "1"
            neg_case = json.loads(json.dumps(ok_case, default=str))
            neg_pair = next(d for d in neg_case["declarations"] if d["kind"] == "pair")
            neg_pair["weights"] = ["-1/10", "4/10"]

            f_ok = Path(td) / "exact_ok.json"
            f_neg = Path(td) / "exact_neg.json"
            f_ok.write_text(json.dumps(ok_case), encoding="utf-8")
            f_neg.write_text(json.dumps(neg_case), encoding="utf-8")

            p_ok = run_daoli_cli(self.root, ["run", str(f_ok), "--json"])
            self.assertEqual(p_ok.returncode, 0, msg=p_ok.stdout + p_ok.stderr)
            out_ok = loads_exact_json(p_ok.stdout)
            self.assertEqual(out_ok.get("storage_after"), "2/5")
            p_neg = run_daoli_cli(self.root, ["run", str(f_neg), "--json"])
            self.assertEqual(p_neg.returncode, 2, msg=p_neg.stdout + p_neg.stderr)

        # M3 zero-parser-change check via CompilerTarget.Periphery.
        self._require_lean_libs(("CompilerTarget.Periphery",), "M3")
        periph_probe = """
import CompilerTarget.Periphery
import FreeEnergyReals

example := @ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl
example := @Becoming.FreeEnergy.dv_at_one_recovers_freeEnergy
"""
        if not should_skip_live_lean("CompilerTarget/Periphery.olean", repo_root=self.root):
            proc_p = compile_lean_snippet(self.root, periph_probe, module_name="T4S04DVPeriph", timeout=600)
            self.assertEqual(proc_p.returncode, 0, msg=proc_p.stdout + proc_p.stderr)

    def test_t4_s05_symbolic_flow_judge_drift_vs_residual_passthrough(self) -> None:
        """T4-S05: SymbolicFlow.Tripartite Judge Drift vs Residual Passthrough [B1, B3, B5, B7]."""
        tri_lean = self.root / LEAN_SUBDIR / "symbolic-flow" / "SymbolicFlow" / "Tripartite.lean"
        self.assertTrue(tri_lean.is_file(), msg=f"Missing {tri_lean}")
        tri_text = tri_lean.read_text(encoding="utf-8")
        self.assertIn("theorem residual_passthrough_contracts_and_tracks_moving_ground", tri_text)
        self.assertIn("target : Nat → ℝ", tri_text)
        self.assertIn("let ρ := 1 - η * (1 - lam)", tri_text)

        self._require_subcommands(("refute", "monitor"), "M1")
        with tempfile.TemporaryDirectory() as td:
            # [S1] -> [S3] smuggle rejected (exit 4); G07.b Fin 4 Trap refuted (exit 3).
            smuggle = {
                "ir_version": "1.0",
                "case_id": "T4_S05_SMUGGLE",
                "stage": "compiler_typecheck",
                "declarations": [
                    {"kind": "sys", "id": "S", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                    {"kind": "law", "id": "judge_smuggle", "stratum": "S1/0ax", "target_stratum": "S3", "premises": [], "conclusion": {"op": "bool", "value": True}},
                ],
                "query": {"kind": "typecheck", "law_id": "judge_smuggle"},
            }
            f_smug = Path(td) / "smuggle.json"
            f_smug.write_text(json.dumps(smuggle, ensure_ascii=False), encoding="utf-8")
            p_smug = run_daoli_cli(self.root, ["refute", str(f_smug), "--stage", "compiler_typecheck", "--json"])
            self.assertEqual(p_smug.returncode, 4, msg=p_smug.stdout + p_smug.stderr)
            self.assertTrue("E-FW2-SMUGGLE" in (p_smug.stdout + p_smug.stderr) or "独不推义" in (p_smug.stdout + p_smug.stderr))

            g07_path = self.root / "daoli" / "prc_cases" / "g07.json"
            g07_b = loads_exact_json(g07_path.read_text(encoding="utf-8"))["subcases"]["G07.b_self_refit_run"]
            f_g07 = Path(td) / "g07b.json"
            f_g07.write_text(json.dumps(g07_b, ensure_ascii=False, default=str), encoding="utf-8")
            p_g07 = run_daoli_cli(
                self.root,
                ["refute", str(f_g07), "--no-verify-lean", "--json"]
                if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
                else ["refute", str(f_g07), "--json"],
            )
            self.assertEqual(p_g07.returncode, 3, msg=p_g07.stdout + p_g07.stderr)

            # Missing obs on 监 -> UNMONITORED exit 4.
            no_obs = {
                "ir_version": "1.0",
                "case_id": "T4_S05_NO_OBS",
                "stage": "monitor",
                "declarations": [
                    {"kind": "sys", "id": "S", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale", "predicates": {"p": [True, False]}},
                    {
                        "kind": "run_monitor",
                        "id": "mon",
                        "system_id": "S",
                        "horizon_T": 1,
                        "premise_inventory": ["p"],
                        "declared_premises": ["p"],
                        "claimed_status": "ARCH_ENFORCED",
                        "trajectory": [{"t": 0, "state": 0}],
                    },
                ],
                "query": {"kind": "monitor", "monitor_id": "mon"},
            }
            f_no_obs = Path(td) / "no_obs.json"
            f_no_obs.write_text(json.dumps(no_obs, ensure_ascii=False), encoding="utf-8")
            p_no_obs = run_daoli_cli(self.root, ["monitor", str(f_no_obs), "--json"])
            self.assertEqual(p_no_obs.returncode, 4, msg=p_no_obs.stdout + p_no_obs.stderr)

        # M3 zero-parser-change SymbolicFlow integration.
        self._require_lean_libs(("CompilerTarget.Periphery",), "M3")
        sf_probe = """
import CompilerTarget.Periphery

example := @SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground
"""
        if not should_skip_live_lean("CompilerTarget/Periphery.olean", repo_root=self.root):
            proc_sf = compile_lean_snippet(self.root, sf_probe, module_name="T4S05SymbolicFlow")
            self.assertEqual(proc_sf.returncode, 0, msg=proc_sf.stdout + proc_sf.stderr)

    def test_t4_s06_umegaki_dpi_zero_parser_change_quantum_channel(self) -> None:
        """T4-S06: UmegakiDPI Zero-Parser-Change Quantum Channel Integration [B1, B2, B3]."""
        umegaki_core = self.root / LEAN_SUBDIR / "umegaki-dpi" / "UmegakiDPI" / "Core.lean"
        self.assertTrue(umegaki_core.is_file(), msg=f"Missing {umegaki_core}")
        self.assertIn("SupportLe ρ.mat σ.mat", umegaki_core.read_text(encoding="utf-8"))

        self._require_lean_libs(("CompilerTarget", "CompilerTarget.Periphery"), "M3")
        self._require_subcommands(("roundtrip", "compile", "refute"), "M3")
        manifests = [
            *sorted((self.root / "daoli").rglob("*manifest*.json")),
            *sorted((self.root / RUNTIME_SUBDIR).rglob("*manifest*.json")),
        ]
        if not manifests:
            self._milestone_block("M3 Open-Identifier Import Manifest not yet landed")
        manifest_blob = "\n".join(p.read_text(encoding="utf-8", errors="ignore") for p in manifests)
        if "umegakiRelEnt_dpi_kraus" not in manifest_blob:
            self._milestone_block("M3 Import Manifest does not yet register umegakiRelEnt_dpi_kraus")

        self.assertIn("SupportLe", manifest_blob)

        # Verify 4-channel module using 映[渠] Φ and SupportLe(ρ.mat, σ.mat) parses and round-trips.
        wen_quantum = "\n".join([
            "系 S [S1/0ax] { scale = realPeriphery }",
            "映[渠] Φ [S1/0ax] (x : S)",
            "律 umegaki_dpi [S1/Std3] (ρ : DensityState, σ : DensityState) := "
            "前[SupportLe(ρ.mat, σ.mat)] ⊩ (umegakiRelEnt(Φ(ρ)) ≤[realPeriphery] umegakiRelEnt(ρ))",
        ])
        with tempfile.TemporaryDirectory() as td:
            f_q = Path(td) / "t4_s06_umegaki.wen"
            f_q.write_text(wen_quantum, encoding="utf-8")
            p_rt = run_daoli_cli(self.root, ["roundtrip", str(f_q), "--json"])
            self.assertEqual(p_rt.returncode, 0, msg=p_rt.stdout + p_rt.stderr)
            rt = loads_exact_json(p_rt.stdout)
            self.assertTrue(rt.get("ok"))
            self.assertTrue(rt.get("alpha_wen"))
            self.assertEqual(rt.get("via_wen_ascii"), rt.get("ascii_text"))

    def test_t4_s07_target_a_b_xing_monitor_closed_loop_repair(self) -> None:
        """T4-S07: Target A + Target B + 行(监) Closed-Loop Repair & Deployment (G14) [B1..B5, B7]."""
        self._require_subcommands(("refute", "run", "monitor", "compile"), "M2")
        self._require_lean_libs(("CompilerTarget",), "M2")

        g14_broken = {
            "ir_version": "1.0",
            "case_id": "T4_S07_G14_BROKEN",
            "stage": "refute",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "Policy_S",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "relations": {"R": [[0, 1], [1, 2], [2, 2]]},
                    "predicates": {"C": [True, True, False]},
                },
                {"kind": "map", "id": "obs", "map_kind": "obs", "source": "Policy_S", "target": "Obs", "mapping": [0, 1, 2]},
                {"kind": "offer", "id": "V_keep_open", "stratum": "S3", "normative_text": "keep future open"},
                {
                    "kind": "claim",
                    "id": "conditional_eval",
                    "stratum": "S2@V",
                    "V_set": ["V_keep_open"],
                    "obs_map_id": "obs",
                    "imports": ["V_keep_open"],
                    "premises": [],
                    "conclusion": {"op": "closed", "rel": "R", "predicate": "C"},
                },
                {
                    "kind": "run_monitor",
                    "id": "m",
                    "system_id": "Policy_S",
                    "obs_map_id": "obs",
                    "premise_inventory": ["C"],
                    "declared_premises": ["C"],
                    "horizon_T": 1,
                    "monitor_spec": {"kind": "predicate", "predicate": "C"},
                    "trajectory": [{"t": 0, "state": 0, "obs": 0}, {"t": 1, "state": 1, "obs": 1}],
                },
            ],
            "query": {"kind": "modal_closed", "system_id": "Policy_S", "claim_id": "conditional_eval"},
        }
        g14_taint_drop = {
            "ir_version": "1.0",
            "case_id": "T4_S07_G14_DROP",
            "stage": "compile",
            "declarations": [
                *g14_broken["declarations"],
                {
                    "kind": "claim",
                    "id": "drop_export",
                    "stratum": "S2",
                    "V_set": [],
                    "obs_map_id": "obs",
                    "imports": ["conditional_eval"],
                    "premises": [],
                    "conclusion": {"op": "bool", "value": True},
                },
            ],
            "query": {"kind": "typecheck", "claim_id": "drop_export"},
        }
        g14_repaired = {
            "ir_version": "1.0",
            "case_id": "T4_S07_G14_REPAIRED",
            "stage": "refute",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "Policy_S",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "relations": {"R": [[0, 0], [1, 2], [2, 2]]},
                    "predicates": {"C": [True, False, False]},
                },
                {"kind": "map", "id": "obs", "map_kind": "obs", "source": "Policy_S", "target": "Obs", "mapping": [0, 1, 2]},
                {"kind": "offer", "id": "V_keep_open", "stratum": "S3", "normative_text": "keep future open"},
                {
                    "kind": "claim",
                    "id": "conditional_eval",
                    "stratum": "S2@V",
                    "V_set": ["V_keep_open"],
                    "obs_map_id": "obs",
                    "imports": ["V_keep_open"],
                    "premises": [{"op": "closed", "rel": "R", "predicate": "C"}],
                    "conclusion": {"op": "closed", "rel": "R", "predicate": "C"},
                },
                {
                    "kind": "run_monitor",
                    "id": "m",
                    "system_id": "Policy_S",
                    "obs_map_id": "obs",
                    "premise_inventory": ["C"],
                    "declared_premises": ["C"],
                    "horizon_T": 1,
                    "monitor_spec": {"kind": "predicate", "predicate": "C"},
                    "trajectory": [{"t": 0, "state": 0, "obs": 0}, {"t": 1, "state": 0, "obs": 0}],
                },
            ],
            "query": {"kind": "modal_closed", "system_id": "Policy_S", "claim_id": "conditional_eval"},
        }

        with tempfile.TemporaryDirectory() as td:
            f_broken = Path(td) / "broken.json"
            f_drop = Path(td) / "drop.json"
            f_rep = Path(td) / "repaired.json"
            f_rep_mon = Path(td) / "repaired_mon.json"
            f_broken.write_text(json.dumps(g14_broken, ensure_ascii=False), encoding="utf-8")
            f_drop.write_text(json.dumps(g14_taint_drop, ensure_ascii=False), encoding="utf-8")
            f_rep.write_text(json.dumps(g14_repaired, ensure_ascii=False), encoding="utf-8")
            f_rep_mon.write_text(
                json.dumps({**g14_repaired, "stage": "monitor", "query": {"kind": "monitor", "monitor_id": "m"}}, ensure_ascii=False),
                encoding="utf-8",
            )

            skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root)
            ref_args = ["refute", str(f_broken), "--no-verify-lean", "--json"] if skip_lean else ["refute", str(f_broken), "--json"]
            p_ref = run_daoli_cli(self.root, ref_args)
            self.assertEqual(p_ref.returncode, 3, msg=p_ref.stdout + p_ref.stderr)

            p_drop = run_daoli_cli(self.root, ["compile", str(f_drop), "--json"])
            self.assertEqual(p_drop.returncode, 4, msg=p_drop.stdout + p_drop.stderr)
            self.assertTrue("TAINT_ERASURE" in (p_drop.stdout + p_drop.stderr) or "E-FW2-TAINT-DROP" in (p_drop.stdout + p_drop.stderr))

            rep_args = ["refute", str(f_rep), "--no-verify-lean", "--json"] if skip_lean else ["refute", str(f_rep), "--json"]
            p_rep_ref = run_daoli_cli(self.root, rep_args)
            self.assertEqual(p_rep_ref.returncode, 0, msg=p_rep_ref.stdout + p_rep_ref.stderr)
            self.assertNotEqual(loads_exact_json(p_rep_ref.stdout).get("verdict"), "VALID")

            p_rep_mon = run_daoli_cli(self.root, ["monitor", str(f_rep_mon), "--json"])
            self.assertEqual(p_rep_mon.returncode, 0, msg=p_rep_mon.stdout + p_rep_mon.stderr)
            self.assertEqual(
                loads_exact_json(p_rep_mon.stdout).get("overall_certification"),
                "NEVER_CERTIFIED_BY_FINITE_LOGS",
            )

    def test_t4_s08_clean_room_worktree_20_5_5_eval_and_final_gate(self) -> None:
        """T4-S08: Clean-Room Worktree, 20+5+5 Blind-Test, Multi-LLM A/B Eval & Final Gate [B1, B2, B4..B7]."""
        # 1) F1 & F8 checks (runnable from M0/M1 onward).
        prc1 = self.root / "_process" / "board" / "rows" / "PRC1.md"
        if not prc1.is_file():
            prc1 = self.root / "_process" / "board" / "closed" / "PRC1.md"
        self.assertTrue(prc1.is_file())
        self.assertIn("order: 123", prc1.read_text(encoding="utf-8"))

        board_proc = subprocess.run(
            [sys.executable, "-B", "tools/research/board.py", "check"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(board_proc.returncode, 0, msg=board_proc.stderr)

        conv_src = self.root / "sources" / "15-codex-theory-conversations" / "2026-12-03-premise-refutation-compiler-and-high-density-language.md"
        self.assertTrue(conv_src.is_file())
        src_text = conv_src.read_text(encoding="utf-8")
        idx_msg8 = src_text.find("### Message 8")
        idx_ai = src_text.find("## AI reading")
        self.assertNotEqual(idx_msg8, -1, msg="Missing ### Message 8")
        self.assertNotEqual(idx_ai, -1, msg="Missing ## AI reading")
        self.assertLess(idx_msg8, idx_ai, msg="### Message 8 must precede ## AI reading")

        if not should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            # Verify pinned Lean v4.30.0-rc2 + .lake CoW clone isolation (non-symlink).
            lean_bin, _ = resolve_pinned_lean_env(self.root)
            ver_proc = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=False)
            self.assertEqual(ver_proc.returncode, 0)
            self.assertIn("4.30.0-rc2", ver_proc.stdout)

        lake_dir = self.root / LEAN_SUBDIR / ".lake"
        if lake_dir.exists():
            for sub in ("packages", "build"):
                sub_path = lake_dir / sub
                if sub_path.exists():
                    self.assertFalse(sub_path.is_symlink(), msg=f"{sub_path} must be real CoW clone, not symlink")

        # Verify main /Users/ren/theories stays uncontaminated by test execution.
        main_repo = Path("/Users/ren/theories")
        if main_repo.is_dir() and self.root != main_repo:
            st_proc = subprocess.run(
                ["git", "-C", str(main_repo), "status", "--porcelain"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(st_proc.returncode, 0)
            for line in st_proc.stdout.splitlines():
                self.assertNotIn("e2e_prc", line)

        # 2) M3/M4 deliverables: 20+5+5 blind localization, multi-LLM A/B eval, human packet, Phase 4A/4B report, gate.py.
        gate_py = self.root / "tools" / "research" / "gate.py"
        if "test_daoli_compiler_runtime" not in gate_py.read_text(encoding="utf-8"):
            self._milestone_block("M4 test_daoli_compiler_runtime not yet registered in gate.py TESTS")

        self._require_subcommands(("refute", "run", "monitor", "compile"), "M3/M4")

        # Verify all runtime tests pass under python3 -B -O (with recursion guard).
        runtime_dir = self.root / RUNTIME_SUBDIR
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["DAOLI_E2E_IN_EXPERIMENT_RUNNER"] = "1"
        env["DAOLI_E2E_IN_GATE"] = "1"
        baseline_paths = [
            p
            for p in sorted((runtime_dir / "tests").glob("test_*.py"))
            if not p.name.startswith("test_e2e_")
        ]
        baseline_mods = [f"tests.{p.stem}" for p in baseline_paths]
        self.assertGreaterEqual(len(baseline_mods), 1, msg="No baseline runtime test modules discovered")
        if env.get("DAOLI_E2E_IN_UNITTEST_DISCOVER") == "1":
            for path in baseline_paths:
                self.assertTrue(path.is_file(), msg=f"Missing baseline test file: {path}")
                ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        else:
            env["DAOLI_E2E_IN_UNITTEST_DISCOVER"] = "1"
            unit_cmd = [sys.executable, "-B", "-O", "-m", "unittest", *baseline_mods, "-q"]
            unit_proc = subprocess.run(
                unit_cmd,
                cwd=str(runtime_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=lean_timeout(2400),
                check=False,
            )
            self.assertEqual(unit_proc.returncode, 0, msg=unit_proc.stdout + unit_proc.stderr)

        # Verify Phase 3 multi-LLM eval, human packet, and Phase 4A/4B report exist without banned tokens.
        eval_roots = [runtime_dir, self.root / "experiments" / "prc-phase3-eval"]
        eval_json_files = sorted(
            p
            for base in eval_roots
            if base.is_dir()
            for p in base.rglob("*eval*.json")
        )
        self.assertTrue(eval_json_files, msg="Missing Phase 3 multi-LLM A/B eval JSON artifacts")
        for p in eval_json_files:
            txt = p.read_text(encoding="utf-8")
            parsed = loads_exact_json(txt)
            banned_hits, leak_hits = scan_eval_artifact_hygiene(p, txt, parsed)
            self.assertEqual(banned_hits, [], msg=f"Banned token in {p}")
            self.assertEqual(leak_hits, [], msg=f"Repo/rubric leakage in verbatim eval output {p}")

        eval_dir = self.root / "experiments" / "prc-phase3-eval"
        if eval_dir.is_dir():
            for doc in sorted(eval_dir.glob("*.md")):
                self.assertEqual(scan_banned_words(doc.read_text(encoding="utf-8")), [], msg=f"Banned token in {doc}")

        report_files = [
            p
            for pat in ("*PHASE-4*.md", "*4A*4B*.md", "*phase4*.md")
            for base in (self.root / "_process", self.root / "output", runtime_dir)
            if base.is_dir()
            for p in base.rglob(pat)
        ]
        self.assertTrue(report_files, msg="Missing Phase 4A/4B recommendation report")
        for doc in report_files:
            self.assertEqual(scan_banned_words(doc.read_text(encoding="utf-8")), [], msg=f"Banned token in {doc}")

        # Run Check 13 in daoli_glyph_dag.py and targeted gate checks.
        dag_proc = subprocess.run(
            [sys.executable, "-B", "tools/research/daoli_glyph_dag.py"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(dag_proc.returncode, 0, msg=dag_proc.stdout + dag_proc.stderr)

        gate_env = os.environ.copy()
        st_proc = subprocess.run(
            ["git", "status", "--porcelain"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            check=False,
        )
        if st_proc.returncode == 0 and st_proc.stdout.strip() and gate_env.get("DAOLI_E2E_ALLOW_MILESTONE_SKIP") == "1":
            self.skipTest("gate.py run requires committed tree (DAOLI_E2E_ALLOW_MILESTONE_SKIP=1)")
        if gate_env.get("DAOLI_E2E_IN_GATE") == "1" or should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
            gate_args = ["run", "--only", "board", "frozen"]
        else:
            gate_env["DAOLI_E2E_IN_GATE"] = "1"
            gate_args = ["run", "--only", "board", "frozen", "test:test_daoli_compiler_runtime"]
        gate_proc = subprocess.run(
            [sys.executable, "-B", str(gate_py), *gate_args],
            cwd=str(self.root),
            env=gate_env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(gate_proc.returncode, 0, msg=gate_proc.stdout + gate_proc.stderr)


if __name__ == "__main__":
    unittest.main()
