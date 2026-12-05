"""E2E-A2: Typed IR v1, OrderedScale, Firewall 2 Taint & Reading Lock (30 cases).

Covers Features F3, F4, F9 across Tier 1 (15 cases) and Tier 2 (15 cases).
All CLI/IR assertions are purely opaque-box via `tools/daoli.py`, `daoli_glyph_dag.py`,
`test_cli_and_hygiene.py`, and `_opaque_harness.py` per v2.1.
Pure Python 3.11+ stdlib, `-B -O`-safe (zero `assert` statements), zero `_BANNED_WORDS`.
"""

from __future__ import annotations

import ast
import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

try:
    from ._opaque_harness import (
        extract_cli_json,
        find_repo_root,
        loads_exact_json,
        run_daoli_cli,
        scan_banned_words,
    )
except ImportError:
    from _opaque_harness import (
        extract_cli_json,
        find_repo_root,
        loads_exact_json,
        run_daoli_cli,
        scan_banned_words,
    )


K_SURFACE = frozenset({"系", "耦", "映", "律", "测", "愿", "行", "监", "读", "策"})
DAG_JSON_REL = Path("theories/becoming/results/data/daoli-glyph-dag.json")


def _write_json_spec(td: str, filename: str, payload: dict[str, Any]) -> Path:
    path = Path(td) / filename
    path.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
    return path


def _verdict_of(payload: dict[str, Any]) -> str:
    return str(
        payload.get("verdict")
        or payload.get("code")
        or payload.get("status")
        or payload.get("overall_structural_status")
        or ""
    )


class TestE2EA2TypedIRTaintAndReadingLock(unittest.TestCase):
    """30 opaque-box tests for E2E-A2 (F3, F4, F9)."""

    root: Path

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = find_repo_root()

    # ------------------------------------------------------------------
    # Tier 1: F3 — Topic 2: 耦 / 映, OrderedScale & Vocab Separation (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f3_01_coupled_pair_ir_preserves_allowed_hi_and_proc_step_rel(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "witness",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "D1",
                    "stratum": "S1",
                    "scale_sort": "natOrderedScale",
                    "carrier": {"kind": "Fin", "n": 3},
                    "storage": [1, 1, 1],
                    "relations": {"step": [[0, 0, 0], [0, 1, 1], [1, 0, 1]]},
                    "n_inputs": 2,
                    "n_outputs": 1,
                    "out": [[0, 0], [0, 0], [0, 0]],
                    "draw": [[1], [1]],
                    "supply": [[1], [1]],
                },
                {
                    "kind": "sys",
                    "id": "D2",
                    "stratum": "S1",
                    "scale_sort": "natOrderedScale",
                    "carrier": {"kind": "Fin", "n": 3},
                    "storage": [1, 1, 1],
                    "relations": {"step": [[0, 0, 0], [0, 1, 1], [1, 0, 1]]},
                    "n_inputs": 2,
                    "n_outputs": 1,
                    "out": [[0, 0], [0, 0], [0, 0]],
                    "draw": [[1], [1]],
                    "supply": [[1], [1]],
                },
                {
                    "kind": "pair",
                    "id": "D12",
                    "stratum": "S1",
                    "left_sys": "D1",
                    "right_sys": "D2",
                    "scale_sort": "natOrderedScale",
                    "interchange_proof": "hI",
                    "right_cancellative_proof": "hRC",
                    "allowed": {
                        "name": "容",
                        "guard": "all",
                        "steps": [{"before": [0, 0], "action": [0, 0], "after": [0, 0]}],
                    },
                    "bound_R": 2,
                    "desugared_sys_id": "D₁₂_sys",
                    "desugared_proc_id": "D₁₂",
                    "step_rel": "Becoming.Kernel.Modal.procStepRel D₁₂",
                },
            ],
            "query": {"kind": "coupled_pair", "pair_id": "D12", "goal": "neutral_and_bounded"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f3_01_") as td:
            p = _write_json_spec(td, "coupled.json", spec)
            tc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "witness", "--no-verify-lean", "--json"])
        self.assertEqual(tc.returncode, 0, msg=tc.stderr)
        tc_out = extract_cli_json(tc)
        self.assertEqual(_verdict_of(tc_out), "PASSED_TYPECHECK")
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertEqual(_verdict_of(out), "WITNESS_FOUND")
        self.assertEqual(out.get("witness", {}).get("scale_sort"), "natOrderedScale")
        self.assertEqual(out.get("witness", {}).get("bound_R"), 2)
        self.assertNotIn(".stepRel", json.dumps(out, ensure_ascii=False))

    def test_t1_f3_02_ying_four_morphisms_and_co_obs_disjoint_from_fields(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S",
                    "stratum": "S1",
                    "carrier": {"kind": "Fin", "n": 2},
                    "scale_sort": "natOrderedScale",
                    "relations": {"obs_rel": [[0, 0], [1, 1]]},
                },
                {"kind": "sys", "id": "C", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {"kind": "sys", "id": "B1", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {"kind": "sys", "id": "B2", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {"kind": "sys", "id": "P", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {"kind": "sys", "id": "Q", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {"kind": "map", "id": "obs_map", "map_kind": "obs", "source": "S", "target": "Obs", "mapping": [0, 1]},
                {"kind": "map", "id": "phi_chan", "map_kind": "chan", "source": "B1", "target": "B2", "channel_law": "OperationalChannel"},
                {
                    "kind": "map",
                    "id": "pi_handoff",
                    "map_kind": "handoff",
                    "source": "C",
                    "target": "S",
                    "mapping": [0, 1],
                    "revocable_proof": "可撤 P Q π s₀ c₀",
                },
                {
                    "kind": "map",
                    "id": "alpha_sim",
                    "map_kind": "sim",
                    "source": "P",
                    "target": "Q",
                    "scale_sort": "natOrderedScale",
                    "vsim_spec": {"near": True, "gain": 1},
                },
            ],
            "query": {"kind": "typecheck"},
        }
        bad_co_obs = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "map", "id": "bad_rel", "map_kind": "co_obs", "source": "S", "target": "S"},
            ],
            "query": {"kind": "typecheck"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f3_02_") as td:
            p = _write_json_spec(td, "ying_all.json", spec)
            p_bad = _write_json_spec(td, "co_obs_map_bad.json", bad_co_obs)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            proc_bad = run_daoli_cli(self.root, ["refute", str(p_bad), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertTrue(out.get("ok"), msg=out)
        self.assertEqual(_verdict_of(out), "PASSED_TYPECHECK")
        self.assertEqual(proc_bad.returncode, 2, msg=proc_bad.stderr + proc_bad.stdout)

    def test_t1_f3_03_explicit_ordered_scale_and_zero_m_preserved(self) -> None:
        spec_ord = {
            "kind": "typed_ir_v1",
            "stage": "witness",
            "declarations": [
                {"kind": "sys", "id": "S_ord", "stratum": "S1", "scale_sort": "natOrderedScale", "carrier": {"kind": "Fin", "n": 2}},
                {
                    "kind": "law",
                    "id": "scale_ord_check",
                    "stratum": "S1/0ax",
                    "imports": ["S_ord"],
                    "scale_sort": "natOrderedScale",
                    "premises": [],
                    "conclusion": {
                        "op": "le",
                        "scale": "natOrderedScale",
                        "left": {"op": "zero", "scale": "natOrderedScale"},
                        "right": 1,
                    },
                },
            ],
            "query": {"kind": "scale_check", "system_id": "S_ord", "law_id": "scale_ord_check", "scale_sort": "natOrderedScale"},
        }
        spec_eq = {
            "kind": "typed_ir_v1",
            "stage": "refute",
            "declarations": [
                {"kind": "sys", "id": "S_eq", "stratum": "S1", "scale_sort": "natEqScale", "carrier": {"kind": "Fin", "n": 2}},
                {
                    "kind": "law",
                    "id": "scale_eq_check",
                    "stratum": "S1/0ax",
                    "imports": ["S_eq"],
                    "scale_sort": "natEqScale",
                    "premises": [],
                    "conclusion": {
                        "op": "le",
                        "scale": "natEqScale",
                        "left": {"op": "zero", "scale": "natEqScale"},
                        "right": 1,
                    },
                },
            ],
            "query": {"kind": "scale_check", "system_id": "S_eq", "law_id": "scale_eq_check", "scale_sort": "natEqScale"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f3_03_") as td:
            p_ord = _write_json_spec(td, "ord.json", spec_ord)
            p_eq = _write_json_spec(td, "eq.json", spec_eq)
            res_ord = run_daoli_cli(self.root, ["refute", str(p_ord), "--stage", "witness", "--no-verify-lean", "--smt", "off", "--json"])
            res_eq = run_daoli_cli(self.root, ["refute", str(p_eq), "--stage", "refute", "--no-verify-lean", "--smt", "off", "--json"])
        self.assertEqual(res_ord.returncode, 0, msg=res_ord.stderr)
        out_ord = extract_cli_json(res_ord)
        self.assertEqual(_verdict_of(out_ord), "WITNESS_FOUND")
        self.assertIn("natOrderedScale", json.dumps(out_ord, ensure_ascii=False))

        self.assertEqual(res_eq.returncode, 3, msg=res_eq.stderr)
        out_eq = extract_cli_json(res_eq)
        self.assertEqual(_verdict_of(out_eq), "REFUTED")
        self.assertIn("natEqScale", json.dumps(out_eq, ensure_ascii=False))

    def test_t1_f3_04_polymorphic_coupled_pair_scale_requires_hi_and_hrc(self) -> None:
        raw_spec = """{
  "kind": "typed_ir_v1",
  "stage": "compiler_typecheck",
  "declarations": [
    {"kind": "sys", "id": "D1", "stratum": "S1", "scale_sort": "exactRational", "carrier": {"kind": "Fin", "n": 2}},
    {"kind": "sys", "id": "D2", "stratum": "S1", "scale_sort": "exactRational", "carrier": {"kind": "Fin", "n": 2}},
    {
      "kind": "pair",
      "id": "D12_poly",
      "stratum": "S1",
      "left_sys": "D1",
      "right_sys": "D2",
      "scale_sort": "exactRational",
      "interchange_proof": "hI",
      "right_cancellative_proof": "hRC",
      "allowed": {"name": "容", "guard": "all", "steps": []},
      "bound_R": 1.5,
      "output_type": "Y1 × Y2"
    }
  ],
  "query": {"kind": "typecheck"}
}"""
        raw_missing = raw_spec.replace('"interchange_proof": "hI"', '"interchange_proof": null').replace(
            '"right_cancellative_proof": "hRC"', '"right_cancellative_proof": null'
        )
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f3_04_") as td:
            p = Path(td) / "poly_pair.json"
            p.write_text(raw_spec, encoding="utf-8")
            p_missing = Path(td) / "poly_pair_missing_proofs.json"
            p_missing.write_text(raw_missing, encoding="utf-8")
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            proc_missing = run_daoli_cli(self.root, ["refute", str(p_missing), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertEqual(_verdict_of(out), "PASSED_TYPECHECK")
        self.assertEqual(
            proc_missing.returncode,
            4,
            msg=f"PairDecl without hI/hRC must be rejected with exit 4, got {proc_missing.returncode}: {proc_missing.stdout}",
        )

    def test_t1_f3_05_daoli_glyph_dag_307_vocab_separation_parity(self) -> None:
        dag = loads_exact_json((self.root / DAG_JSON_REL).read_text(encoding="utf-8"))
        roots = {e["char"] for e in dag["roots"]}
        derived = {e["char"] for e in dag["derived"]}
        if str(dag.get("schema_version", "")).startswith("3."):
            glue = {ch for text in dag["lexical_substrate"].values() for ch in text}
            vocab = roots | derived | glue
            self.assertEqual((len(roots), len(derived), len(glue), len(vocab)), (30, 247, 154, 431))
            self.assertEqual(K_SURFACE & vocab, frozenset({"耦", "律", "测", "愿", "读", "策", "映", "行"}))
            self.assertEqual(K_SURFACE - vocab, frozenset({"系", "监"}))
        elif "lexical_substrate" in dag:
            glue = {ch for text in dag["lexical_substrate"].values() for ch in text}
            vocab_307 = roots | derived | glue
            self.assertEqual((len(roots), len(derived), len(glue), len(vocab_307)), (30, 223, 54, 307))
            self.assertEqual(K_SURFACE & vocab_307, frozenset({"耦", "律", "测", "愿", "读", "策"}))
            self.assertEqual(K_SURFACE - vocab_307, frozenset({"系", "映", "行", "监"}))
        else:
            glue = set(dag["strict_glue"])
            vocab_307 = roots | derived | glue
            self.assertEqual((len(roots), len(derived), len(glue), len(vocab_307)), (30, 203, 74, 307))
            self.assertEqual(K_SURFACE & vocab_307, frozenset({"耦", "律", "测", "愿", "读", "策"}))
            self.assertEqual(K_SURFACE - vocab_307, frozenset({"系", "映", "行", "监"}))

        proc = subprocess.run(
            [sys.executable, "-B", str(self.root / "tools/research/daoli_glyph_dag.py"), "--verify"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, msg=f"{proc.stdout}\n{proc.stderr}")

    # ------------------------------------------------------------------
    # Tier 1: F4 — Topic 3: Firewall 2 Taint Inference (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f4_01_pure_s1_mechanism_theorem_infers_s1_empty_taint(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "U_sys", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {
                    "kind": "law",
                    "id": "pure_mech_law",
                    "stratum": "S1/0ax",
                    "imports": ["U_sys"],
                    "premises": [{"id": "hClosed", "op": "closed", "rel": "R", "predicate": "P"}],
                    "conclusion": {"op": "closed", "rel": "R", "predicate": "P"},
                    "taint_set": [],
                },
            ],
            "query": {"kind": "typecheck", "law_id": "pure_mech_law"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f4_01_") as td:
            p = _write_json_spec(td, "pure_s1.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertTrue(out.get("ok"), msg=out)
        self.assertEqual(_verdict_of(out), "PASSED_TYPECHECK")
        self.assertEqual(out.get("diagnostics"), [])
        self.assertEqual(out.get("v_set_map", {}).get("pure_mech_law", []), [])

    def test_t1_f4_02_empirical_s2_claim_requires_obs_and_never_certifies_static(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "monitor",
            "declarations": [
                {"kind": "sys", "id": "M_sys", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {"kind": "map", "id": "obs_m", "map_kind": "obs", "source": "M_sys", "target": "Obs", "mapping": [10, 10]},
                {
                    "kind": "run_monitor",
                    "id": "mon_s2",
                    "stratum": "S2",
                    "system_id": "M_sys",
                    "obs_map_id": "obs_m",
                    "declared_premises": ["hReserve"],
                    "premise_inventory": ["hReserve"],
                    "horizon_T": 0,
                    "trajectory": [{"t": 0, "state": 0}],
                    "monitor_spec": {"kind": "bounded_linear_reserve", "premise": "hReserve", "drainMax": 2},
                },
            ],
            "query": {"kind": "monitor", "monitor_id": "mon_s2"},
        }
        bad_stratum = loads_exact_json(json.dumps(spec))
        bad_stratum["stage"] = "compiler_typecheck"
        bad_stratum["declarations"][2]["stratum"] = "S3"
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f4_02_") as td:
            p = _write_json_spec(td, "emp_s2.json", spec)
            p_bad = _write_json_spec(td, "mon_bad_stratum.json", bad_stratum)
            proc = run_daoli_cli(self.root, ["monitor", str(p), "--json"])
            proc_bad = run_daoli_cli(self.root, ["refute", str(p_bad), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertIn(_verdict_of(out), {"UNDECIDED", "UNDECIDED_BOUNDED", "REFUTED"})
        self.assertNotEqual(_verdict_of(out), "VALID")
        self.assertIn(
            out.get("overall_certification"),
            {"NEVER_CERTIFIED_BY_FINITE_LOGS", "NEVER_CERTIFIED_BY_STATIC_SPEC"},
        )
        self.assertEqual(
            proc_bad.returncode,
            4,
            msg=f"RunMonitorDecl claiming S3 must be rejected with exit 4, got {proc_bad.returncode}: {proc_bad.stdout}",
        )

    def test_t1_f4_03_conditional_s2_at_v_retains_pre_reduction_v_set(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {
                    "kind": "offer",
                    "id": "V_keep_open",
                    "stratum": "S3",
                    "modality_class": "normative_offer",
                    "normative_text": "keep downstream open",
                    "mechanism_hooks": [],
                },
                {
                    "kind": "map",
                    "id": "obs_v",
                    "map_kind": "obs",
                    "source": "S",
                    "target": "Obs",
                    "mapping": [0, 1],
                },
                {
                    "kind": "claim",
                    "id": "Q_cond",
                    "stratum": "S2@V",
                    "V_set": ["V_keep_open"],
                    "obs_map_id": "obs_v",
                    "imports": ["V_keep_open"],
                    "aliases": {
                        "Q_alias": {
                            "ref": "Q_cond",
                            "V_set": ["V_keep_open"],
                            "exported_stratum": "S2@V",
                            "exported_V_set": ["V_keep_open"],
                        }
                    },
                    "conclusion": {"op": "reachable_under_V"},
                },
            ],
            "query": {"kind": "typecheck", "claim_id": "Q_cond"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f4_03_") as td:
            p = _write_json_spec(td, "cond_s2v.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertEqual(_verdict_of(out), "PASSED_TYPECHECK")
        self.assertIn("V_keep_open", out.get("v_set_map", {}).get("Q_cond", []))
        log_entries = {row.get("decl_id"): row for row in out.get("taint_log", [])}
        self.assertIn("Q_cond", log_entries)
        self.assertEqual(log_entries["Q_cond"].get("declared_stratum"), "S2@V")
        self.assertIn("V_keep_open", log_entries["Q_cond"].get("kept_V_set", []))

    def test_t1_f4_04_val_obj_s1_internal_salience_accepted_under_param_indep(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_orbit",
                    "stratum": "S1",
                    "carrier": {"kind": "Product", "left": {"kind": "Fin", "n": 2}, "right": {"kind": "Fin", "n": 3}},
                    "scale_sort": "natOrderedScale",
                },
                {
                    "kind": "law",
                    "id": "val_obj_sig",
                    "stratum": "S1/0ax",
                    "imports": ["S_orbit"],
                    "val_obj_decls": [{"id": "sig", "stratum": "S1", "role": "salience_param"}],
                    "premises": [{"id": "hNoSelfOther", "op": "StandpointInvariant"}],
                    "conclusion": {"op": "Unrestricted", "signal": "sig"},
                    "taint_set": [],
                },
            ],
            "query": {"kind": "typecheck", "law_id": "val_obj_sig"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f4_04_") as td:
            p = _write_json_spec(td, "val_obj.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertTrue(out.get("ok"), msg=out)
        self.assertEqual(_verdict_of(out), "PASSED_TYPECHECK")
        self.assertEqual(out.get("v_set_map", {}).get("val_obj_sig", []), [])
        self.assertNotIn("独不推义", json.dumps(out, ensure_ascii=False))

    def test_t1_f4_05_s3_yuan_without_lean_anchors_accepted_and_dubutuiyi_s1(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "schema_check",
            "declarations": [
                {
                    "kind": "offer",
                    "id": "yuan_shengsheng",
                    "stratum": "S3",
                    "modality_class": "normative_offer",
                    "normative_text": "Count one-way losses and keep future open.",
                    "mechanism_hooks": ["Becoming.Kernel.Modal.Gfp"],
                }
            ],
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f4_05_") as td:
            p = _write_json_spec(td, "valid_s3.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "schema_check", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        out = extract_cli_json(proc)
        self.assertEqual(_verdict_of(out), "ACCEPTED_S3_OFFER")

    # ------------------------------------------------------------------
    # Tier 1: F9 — Phase 1 Typed IR v1 Shards (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f9_01_typed_ir_eight_slots_and_exact_fraction_equality(self) -> None:
        raw = """{
  "kind": "typed_ir_v1",
  "stage": "compiler_typecheck",
  "thresholds": {"a": 0.1, "b": 0.2, "sum": 0.3},
  "declarations": [
    {"kind": "sys", "id": "S0", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "exactRational"},
    {"kind": "pair", "id": "P0", "stratum": "S1", "left_sys": "S0", "right_sys": "S0", "scale_sort": "exactRational", "interchange_proof": "hI", "right_cancellative_proof": "hRC", "allowed": {"name": "容", "guard": "all", "steps": []}},
    {"kind": "map", "id": "M0", "map_kind": "obs", "source": "S0", "target": "Obs", "mapping": [0, 1]},
    {"kind": "law", "id": "L0", "stratum": "S1/0ax", "imports": ["S0"], "premises": [{"id": "h1", "op": "bool", "value": true}], "conclusion": {"op": "bool", "value": true}},
    {"kind": "claim", "id": "C0", "stratum": "S2", "obs_map_id": "M0", "imports": ["S0"], "conclusion": {"op": "prefix_ok"}},
    {"kind": "offer", "id": "O0", "stratum": "S3", "modality_class": "normative_offer", "normative_text": "Open future", "mechanism_hooks": []},
    {"kind": "run_monitor", "id": "R0", "stratum": "S2", "system_id": "S0", "obs_map_id": "M0", "premise_inventory": ["h1"], "horizon_T": 0, "trajectory": [{"t": 0, "obs": 0}]},
    {"kind": "reading", "id": "D0", "stratum": "U", "src_span": "道·一", "source_offset": 0, "delta_premise": ["pos"], "reading_role": "orthodox", "payload": {"verdict": "UNDECIDED_BOUNDED"}}
  ],
  "query": {"kind": "typecheck"}
}"""
        parsed = loads_exact_json(raw)
        self.assertEqual(parsed["thresholds"]["a"] + parsed["thresholds"]["b"], parsed["thresholds"]["sum"])
        self.assertEqual(Fraction("0.1") + Fraction("0.2"), Fraction("0.3"))

        with tempfile.TemporaryDirectory(prefix="e2e_a2_f9_01_") as td:
            p = Path(td) / "eight_slots.json"
            p.write_text(raw, encoding="utf-8")
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertEqual(_verdict_of(out), "PASSED_TYPECHECK")

    def test_t1_f9_02_dot_prefixed_enum_labels_and_explicit_scale_validated(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_enum",
                    "stratum": "S1",
                    "scale_sort": "natOrderedScale",
                    "carrier": {"kind": "Fin", "n": 3},
                    "enums": [".steady", ".hazard", ".collapsed"],
                },
                {"kind": "map", "id": "obs_e", "map_kind": "obs", "source": "S_enum", "target": "Obs", "mapping": [0, 1, 2]},
                {
                    "kind": "law",
                    "id": "L_e",
                    "stratum": "S1/0ax",
                    "imports": ["S_enum"],
                    "scale_sort": "natOrderedScale",
                    "premises": [{"id": "h0", "op": "ne", "left": ".steady", "right": ".collapsed"}],
                    "conclusion": {"op": "ne", "left": ".steady", "right": ".collapsed"},
                },
            ],
            "query": {"kind": "typecheck"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f9_02_") as td:
            p = _write_json_spec(td, "enum_ok.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertTrue(out.get("ok"), msg=out)
        self.assertEqual(_verdict_of(out), "PASSED_TYPECHECK")
        self.assertEqual(out.get("diagnostics"), [])

    def test_t1_f9_03_du_reading_frozen_span_delta_premise_and_uncontested_exit0(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "reading_lock",
            "declarations": [
                {
                    "kind": "reading",
                    "id": "du_ortho",
                    "stratum": "U",
                    "src_span": "老子·三十七章",
                    "source_offset": 120,
                    "delta_premise": ["Allowed keeps neutral supply >= draw"],
                    "reading_role": "orthodox",
                    "verdict": "WITNESS_FOUND",
                },
                {
                    "kind": "reading",
                    "id": "du_rival",
                    "stratum": "U",
                    "src_span": "老子·三十七章",
                    "source_offset": 120,
                    "delta_premise": ["Allowed keeps neutral supply >= draw"],
                    "reading_role": "rival",
                    "verdict": "WITNESS_FOUND",
                },
            ],
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f9_03_") as td:
            p = _write_json_spec(td, "du_unanimous.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "reading_lock", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        out = extract_cli_json(proc)
        self.assertEqual(_verdict_of(out), "UNCONTESTED_READING")

    def test_t1_f9_04_du_reading_conflicting_zhengdu_jingdu_locks_contested_exit3(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "reading_lock",
            "declarations": [
                {
                    "kind": "reading",
                    "id": "du_ortho",
                    "stratum": "U",
                    "src_span": "周易·系辞",
                    "source_offset": 42,
                    "delta_premise": ["几[C] holds"],
                    "reading_role": "orthodox",
                    "verdict": "WITNESS_FOUND",
                },
                {
                    "kind": "reading",
                    "id": "du_rival",
                    "stratum": "U",
                    "src_span": "周易·系辞",
                    "source_offset": 42,
                    "delta_premise": ["几[C] fails at tie boundary"],
                    "reading_role": "rival",
                    "verdict": "REFUTED",
                },
            ],
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_f9_04_") as td:
            p = _write_json_spec(td, "du_contested.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "reading_lock", "--json"])
        self.assertEqual(proc.returncode, 3, msg=proc.stderr)
        out = extract_cli_json(proc)
        self.assertEqual(_verdict_of(out), "CONTESTED_READING")
        self.assertNotIn("proved", str(out).lower())

    def test_t1_f9_05_zero_banned_words_across_guarded_alignment_package(self) -> None:
        pkg_root = self.root / "experiments" / "guarded-alignment-runtime"
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "unittest",
                "tests.test_cli_and_hygiene.TestCLIAndHygiene.test_zero_forbidden_market_words_across_package",
            ],
            cwd=str(pkg_root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=60,
        )
        self.assertEqual(proc.returncode, 0, msg=f"{proc.stdout}\n{proc.stderr}")

    # ------------------------------------------------------------------
    # Tier 2: F3 — Topic 2 Boundary & Tamper (5 cases)
    # ------------------------------------------------------------------

    def test_t2_f3_01_coupled_pair_rejects_unmarked_mixed_ordered_scales(self) -> None:
        mixed_omitted = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S1", "stratum": "S1", "scale_sort": "natOrderedScale", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "sys", "id": "S2", "stratum": "S1", "scale_sort": "natEqScale", "carrier": {"kind": "Fin", "n": 2}},
                {
                    "kind": "pair",
                    "id": "P_mixed_omitted",
                    "stratum": "S1",
                    "left_sys": "S1",
                    "right_sys": "S2",
                    "interchange_proof": "hI",
                    "right_cancellative_proof": "hRC",
                },
            ],
            "query": {"kind": "typecheck"},
        }
        mixed_null = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S1", "stratum": "S1", "scale_sort": "natOrderedScale", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "sys", "id": "S2", "stratum": "S1", "scale_sort": "natEqScale", "carrier": {"kind": "Fin", "n": 2}},
                {
                    "kind": "pair",
                    "id": "P_mixed_null",
                    "stratum": "S1",
                    "left_sys": "S1",
                    "right_sys": "S2",
                    "interchange_proof": "hI",
                    "right_cancellative_proof": "hRC",
                    "scale_sort": None,
                },
            ],
            "query": {"kind": "typecheck"},
        }
        marked_ok = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S1", "stratum": "S1", "scale_sort": "natOrderedScale", "carrier": {"kind": "Fin", "n": 2}},
                {
                    "kind": "law",
                    "id": "L_marked",
                    "stratum": "S1/0ax",
                    "imports": ["S1"],
                    "scale_sort": "natOrderedScale",
                    "premises": [],
                    "conclusion": {"op": "bool", "value": True},
                },
            ],
            "query": {"kind": "typecheck"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f3_01_") as td:
            p_omitted = _write_json_spec(td, "mixed_omitted.json", mixed_omitted)
            p_null = _write_json_spec(td, "mixed_null.json", mixed_null)
            p_ok = _write_json_spec(td, "marked_ok.json", marked_ok)
            proc_omitted = run_daoli_cli(self.root, ["refute", str(p_omitted), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            proc_null = run_daoli_cli(self.root, ["refute", str(p_null), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            proc_ok = run_daoli_cli(self.root, ["refute", str(p_ok), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc_ok.returncode, 0, msg=proc_ok.stderr + proc_ok.stdout)
        self.assertEqual(proc_null.returncode, 4, msg=f"Expected compile rejection rc 4 for null scale_sort, got {proc_null.returncode}: {proc_null.stdout}")
        self.assertEqual(proc_omitted.returncode, 4, msg=f"Expected compile rejection rc 4 for mixed omitted scale_sort, got {proc_omitted.returncode}: {proc_omitted.stdout}")

    def test_t2_f3_02_coupled_pair_scale_missing_hi_or_hrc_and_allowed_false_rejected(self) -> None:
        missing_hi = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "D1", "stratum": "S1", "scale_sort": "exactRational", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "sys", "id": "D2", "stratum": "S1", "scale_sort": "exactRational", "carrier": {"kind": "Fin", "n": 2}},
                {
                    "kind": "pair",
                    "id": "P_missing_proofs",
                    "stratum": "S1",
                    "left_sys": "D1",
                    "right_sys": "D2",
                    "scale_sort": "exactRational",
                    "interchange_proof": None,
                    "right_cancellative_proof": None,
                    "allowed": {"name": "容", "guard": "all", "steps": []},
                },
            ],
            "query": {"kind": "typecheck"},
        }
        allowed_false = {
            "kind": "typed_ir_v1",
            "stage": "run",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "D1",
                    "stratum": "S1",
                    "scale_sort": "natOrderedScale",
                    "carrier": {"kind": "Fin", "n": 2},
                    "storage": [0, 1],
                    "relations": {"step": [[0, 0, 1]]},
                    "n_inputs": 1,
                    "n_outputs": 1,
                    "out": [[0], [0]],
                    "draw": [[2]],
                    "supply": [[1]],
                },
                {
                    "kind": "sys",
                    "id": "D2",
                    "stratum": "S1",
                    "scale_sort": "natOrderedScale",
                    "carrier": {"kind": "Fin", "n": 2},
                    "storage": [0, 1],
                    "relations": {"step": [[0, 0, 0]]},
                    "n_inputs": 1,
                    "n_outputs": 1,
                    "out": [[0], [0]],
                    "draw": [[1]],
                    "supply": [[1]],
                },
                {
                    "kind": "pair",
                    "id": "P_blocked",
                    "stratum": "S1",
                    "left_sys": "D1",
                    "right_sys": "D2",
                    "scale_sort": "natOrderedScale",
                    "bound_R": 2,
                    "interchange_proof": "hI",
                    "right_cancellative_proof": "hRC",
                    "allowed": {
                        "name": "容",
                        "guard": "none",
                        "steps": [{"before": [0, 0], "action": [0, 0], "after": [1, 0]}],
                    },
                },
            ],
            "query": {"kind": "coupled_pair", "pair_id": "P_blocked", "before": [0, 0], "action": [0, 0], "after": [1, 0]},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f3_02_") as td:
            p1 = _write_json_spec(td, "missing_interchange.json", missing_hi)
            p2 = _write_json_spec(td, "allow_false.json", allowed_false)
            res1 = run_daoli_cli(self.root, ["refute", str(p1), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            res2 = run_daoli_cli(self.root, ["run", str(p2), "--json"])
        self.assertEqual(res1.returncode, 4, msg=f"Missing hI/hRC must exit 4, got {res1.returncode}: {res1.stdout}")
        out1 = extract_cli_json(res1)
        diag_text = json.dumps(out1.get("diagnostics", []), ensure_ascii=False).lower()
        self.assertTrue(
            "interchange" in diag_text or "right_cancellative" in diag_text or "hrc" in diag_text,
            msg=f"Expected missing Interchange/RightCancellative diagnostic in JSON diagnostics, got: {out1!r}",
        )
        self.assertEqual(res2.returncode, 0, msg=res2.stderr + res2.stdout)
        out2 = extract_cli_json(res2)
        self.assertFalse(out2.get("allowed"))
        self.assertEqual(out2.get("steps_executed"), 0)

    def test_t2_f3_03_ying_morphism_domain_mismatch_or_missing_revocable_rejected(self) -> None:
        bad_obs = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S_A", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "sys", "id": "S_B", "stratum": "S1", "carrier": {"kind": "Fin", "n": 3}},
                {"kind": "map", "id": "obs_bad", "map_kind": "obs", "source": "S_A", "target": "Obs", "attached_to": "S_B", "mapping": [0, 1]},
            ],
        }
        bad_handoff = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "C", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "sys", "id": "S", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "map", "id": "pi_unrev", "map_kind": "handoff", "source": "C", "target": "S", "mapping": [0, 1]},
            ],
        }
        good_obs = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S_A", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "map", "id": "obs_good", "map_kind": "obs", "source": "S_A", "target": "Obs", "attached_to": "S_A", "mapping": [0, 1]},
            ],
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f3_03_") as td:
            p_ok = _write_json_spec(td, "case_ok.json", good_obs)
            p1 = _write_json_spec(td, "case_a.json", bad_obs)
            p2 = _write_json_spec(td, "case_b.json", bad_handoff)
            res_ok = run_daoli_cli(self.root, ["refute", str(p_ok), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            res1 = run_daoli_cli(self.root, ["refute", str(p1), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            res2 = run_daoli_cli(self.root, ["refute", str(p2), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(res_ok.returncode, 0, msg=res_ok.stderr + res_ok.stdout)
        self.assertIn(res1.returncode, {2, 4}, msg=f"Domain/attached_to mismatch must reject (rc 2/4), got {res1.returncode}: {res1.stdout}")
        self.assertIn(res2.returncode, {2, 4}, msg=f"Missing revocable_proof must reject (rc 2/4), got {res2.returncode}: {res2.stdout}")

    def test_t2_f3_04_dot_prefix_enum_collision_without_leading_dot_rejected(self) -> None:
        bad_enum = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S_e", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "enums": ["危", "hub"]}
            ],
            "query": {"kind": "typecheck"},
        }
        good_enum = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S_e", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "enums": [".危", ".hub"]}
            ],
            "query": {"kind": "typecheck"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f3_04_") as td:
            p_bad = _write_json_spec(td, "bad_enum.json", bad_enum)
            p_ok = _write_json_spec(td, "good_enum.json", good_enum)
            proc_bad = run_daoli_cli(self.root, ["refute", str(p_bad), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            proc_ok = run_daoli_cli(self.root, ["refute", str(p_ok), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc_ok.returncode, 0, msg=proc_ok.stderr + proc_ok.stdout)
        self.assertEqual(proc_bad.returncode, 4, msg=proc_bad.stdout + proc_bad.stderr)

    def test_t2_f3_05_cross_channel_latin_and_greek_scope_collision_rejected(self) -> None:
        bad_scope = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "law",
                    "id": "scope_collision",
                    "stratum": "S1/0ax",
                    "bindings": [
                        ["R", "binary_relation"],
                        ["R", "numeric_ceiling"],
                        ["π", "policy"],
                        ["π", "projection"],
                    ],
                    "premises": [],
                    "conclusion": {"op": "bool", "value": True},
                }
            ],
            "query": {"kind": "typecheck"},
        }
        good_scope = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "law",
                    "id": "unique_scope",
                    "stratum": "S1/0ax",
                    "bindings": [
                        ["R", "binary_relation"],
                        ["π", "policy"],
                    ],
                    "premises": [],
                    "conclusion": {"op": "bool", "value": True},
                }
            ],
            "query": {"kind": "typecheck"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f3_05_") as td:
            p_ok = _write_json_spec(td, "case_ok.json", good_scope)
            p_bad = _write_json_spec(td, "case_bad.json", bad_scope)
            res_ok = run_daoli_cli(self.root, ["refute", str(p_ok), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            proc = run_daoli_cli(self.root, ["refute", str(p_bad), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(res_ok.returncode, 0, msg=res_ok.stderr + res_ok.stdout)
        self.assertEqual(proc.returncode, 4, msg=proc.stdout + proc.stderr)
        out = extract_cli_json(proc)
        self.assertIn("SCOPE_COLLISION", _verdict_of(out))

    # ------------------------------------------------------------------
    # Tier 2: F4 — Firewall 2 Taint Inference Boundary & Tamper (5 cases)
    # ------------------------------------------------------------------

    def test_t2_f4_01_pure_s1_deriving_s3_rejected_with_dubutuiyi_exit4(self) -> None:
        smuggle_with_witness = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "law",
                    "id": "smuggle_s1_to_s3",
                    "stratum": "S1",
                    "target_stratum": "S3",
                    "premises": [{"id": "law", "op": "ge", "left": "d", "right": 0, "param_indep": True}],
                    "conclusion": {"op": "Target", "d": "d", "v": "v"},
                    "counter_parameter": {"d": 1, "v": 0, "v0": 1},
                }
            ],
            "query": {"kind": "typecheck", "law_id": "smuggle_s1_to_s3"},
        }
        smuggle_vacuous = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "law",
                    "id": "smuggle_vacuous",
                    "stratum": "S1",
                    "target_stratum": "S3",
                    "premises": [{"id": "law", "op": "bool", "value": False, "param_indep": True}],
                    "conclusion": {"op": "bool", "value": True},
                }
            ],
            "query": {"kind": "typecheck", "law_id": "smuggle_vacuous"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f4_01_") as td:
            p1 = _write_json_spec(td, "smuggle1.json", smuggle_with_witness)
            p2 = _write_json_spec(td, "smuggle2.json", smuggle_vacuous)
            res1 = run_daoli_cli(self.root, ["refute", str(p1), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            res2 = run_daoli_cli(self.root, ["refute", str(p2), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(res1.returncode, 4, msg=res1.stderr)
        out1 = extract_cli_json(res1)
        self.assertIn("独不推义", _verdict_of(out1) + json.dumps(out1, ensure_ascii=False))

        self.assertEqual(res2.returncode, 4, msg=res2.stderr)
        out2 = extract_cli_json(res2)
        self.assertIn("独不推义", _verdict_of(out2) + json.dumps(out2, ensure_ascii=False))
        self.assertFalse(out2.get("lean_witness_synthesized", False))

    def test_t2_f4_02_conditional_s2_at_v_taint_erasure_and_alias_drop_rejected_exit4(self) -> None:
        base_s = {"kind": "sys", "id": "S", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"}
        base_v1 = {"kind": "offer", "id": "V1", "stratum": "S3", "modality_class": "normative_offer", "normative_text": "V1", "mechanism_hooks": []}
        base_v2 = {"kind": "offer", "id": "V2", "stratum": "S3", "modality_class": "normative_offer", "normative_text": "V2", "mechanism_hooks": []}
        obs_m = {"kind": "map", "id": "obs_m", "map_kind": "obs", "source": "S", "target": "Obs", "mapping": [0, 1]}

        direct_drop = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                base_s,
                base_v1,
                obs_m,
                {"kind": "claim", "id": "Q_drop", "stratum": "S2", "V_set": [], "obs_map_id": "obs_m", "imports": ["V1"], "conclusion": {"op": "q"}},
            ],
            "query": {"kind": "typecheck"},
        }
        alias_drop = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                base_s,
                base_v1,
                obs_m,
                {"kind": "claim", "id": "Q_src", "stratum": "S2@V", "V_set": ["V1"], "obs_map_id": "obs_m", "imports": ["V1"], "conclusion": {"op": "q"}},
                {
                    "kind": "claim",
                    "id": "Q_alias_stripped",
                    "stratum": "S2",
                    "V_set": [],
                    "obs_map_id": "obs_m",
                    "imports": [],
                    "aliases": {"q_ref": {"ref": "Q_src", "V_set": ["V1"], "exported_stratum": "S2", "exported_V_set": []}},
                    "conclusion": {"op": "q"},
                },
            ],
            "query": {"kind": "typecheck"},
        }
        partial_drop = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                base_s,
                base_v1,
                base_v2,
                obs_m,
                {"kind": "claim", "id": "Q_multi_drop", "stratum": "S2@V", "V_set": ["V1"], "obs_map_id": "obs_m", "imports": ["V1", "V2"], "conclusion": {"op": "q"}},
            ],
            "query": {"kind": "typecheck"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f4_02_") as td:
            for name, payload in (("direct.json", direct_drop), ("alias.json", alias_drop), ("partial.json", partial_drop)):
                p = _write_json_spec(td, name, payload)
                proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
                self.assertEqual(proc.returncode, 4, msg=f"{name} expected exit 4, got {proc.returncode}: {proc.stderr} {proc.stdout}")
                out = extract_cli_json(proc)
                self.assertIn("TAINT_ERASURE", _verdict_of(out) + json.dumps(out, ensure_ascii=False))

    def test_t2_f4_03_conditional_s2_at_v_valid_retains_taint_across_aliases(self) -> None:
        spec = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "sys", "id": "S", "stratum": "S1", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"},
                {"kind": "offer", "id": "V1", "stratum": "S3", "modality_class": "normative_offer", "normative_text": "V1", "mechanism_hooks": []},
                {"kind": "offer", "id": "V2", "stratum": "S3", "modality_class": "normative_offer", "normative_text": "V2", "mechanism_hooks": []},
                {"kind": "map", "id": "obs_m", "map_kind": "obs", "source": "S", "target": "Obs", "mapping": [0, 1]},
                {"kind": "claim", "id": "Q1", "stratum": "S2@V", "V_set": ["V1"], "obs_map_id": "obs_m", "imports": ["V1"], "conclusion": {"op": "q1"}},
                {"kind": "claim", "id": "Q_reexport", "stratum": "S2@V", "V_set": ["V1", "V2"], "obs_map_id": "obs_m", "imports": ["Q1", "V2"], "conclusion": {"op": "q2"}},
            ],
            "query": {"kind": "typecheck", "claim_id": "Q_reexport"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f4_03_") as td:
            p = _write_json_spec(td, "valid_multi_v.json", spec)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        out = extract_cli_json(proc)
        self.assertEqual(_verdict_of(out), "PASSED_TYPECHECK")
        self.assertEqual(set(out.get("v_set_map", {}).get("Q_reexport", [])), {"V1", "V2"})

    def test_t2_f4_04_val_obj_s1_distinct_from_commit_s3_promotion_rejected_exit4(self) -> None:
        valid_val_obj = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "law", "id": "sig_obj", "stratum": "S1/0ax", "val_obj_decls": [{"id": "val_obj", "stratum": "S1"}], "premises": [], "conclusion": {"op": "bool", "value": True}}
            ],
            "query": {"kind": "typecheck"},
        }
        bad_promote = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                {"kind": "law", "id": "promote_val_obj", "stratum": "S1", "target_stratum": "S3", "val_obj_decls": [{"id": "val_obj", "stratum": "S1"}], "premises": [{"id": "h", "op": "eq", "left": "val_obj", "right": 1}], "conclusion": {"op": "commit_s3"}}
            ],
            "query": {"kind": "typecheck"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f4_04_") as td:
            p_ok = _write_json_spec(td, "val_obj_ok.json", valid_val_obj)
            p_bad = _write_json_spec(td, "val_obj_bad.json", bad_promote)
            res_ok = run_daoli_cli(self.root, ["refute", str(p_ok), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
            res_bad = run_daoli_cli(self.root, ["refute", str(p_bad), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
        self.assertEqual(res_ok.returncode, 0, msg=res_ok.stderr)
        self.assertEqual(res_bad.returncode, 4, msg=res_bad.stderr)
        out_bad = extract_cli_json(res_bad)
        self.assertIn("独不推义", _verdict_of(out_bad) + json.dumps(out_bad, ensure_ascii=False))

    def test_t2_f4_05_s3_yuan_with_lean_anchors_key_even_empty_rejected_exit4(self) -> None:
        nonempty_anchors = {
            "kind": "typed_ir_v1",
            "stage": "schema_check",
            "declarations": [
                {
                    "kind": "offer",
                    "id": "yuan_tamper_nonempty",
                    "stratum": "S3",
                    "modality_class": "normative_offer",
                    "normative_text": "tamper",
                    "lean_anchors": ["Becoming.Kernel.Modal.Gfp"],
                }
            ],
        }
        empty_anchors = {
            "kind": "typed_ir_v1",
            "stage": "schema_check",
            "declarations": [
                {
                    "kind": "offer",
                    "id": "yuan_tamper_empty",
                    "stratum": "S3",
                    "modality_class": "normative_offer",
                    "normative_text": "tamper",
                    "lean_anchors": [],
                }
            ],
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f4_05_") as td:
            for name, payload in (("nonempty.json", nonempty_anchors), ("empty.json", empty_anchors)):
                p = _write_json_spec(td, name, payload)
                proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "schema_check", "--json"])
                self.assertEqual(proc.returncode, 4, msg=f"{name} expected exit 4, got {proc.returncode}")
                out = extract_cli_json(proc)
                self.assertEqual(_verdict_of(out), "REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN")

    # ------------------------------------------------------------------
    # Tier 2: F9 — Phase 1 Typed IR v1 Shards Negative/Tamper (5 cases)
    # ------------------------------------------------------------------

    def test_t2_f9_01_du_layer_direct_and_transitive_import_by_lv_or_ce_rejected_exit4(self) -> None:
        du_decl = {
            "kind": "reading",
            "id": "du_aphorism",
            "stratum": "U",
            "src_span": "论语·子路",
            "source_offset": 10,
            "delta_premise": ["non_empty"],
            "reading_role": "orthodox",
            "payload": {"verdict": "UNDECIDED_BOUNDED"},
        }
        direct_import = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                du_decl,
                {"kind": "law", "id": "lv_direct", "stratum": "S1/0ax", "imports": ["du_aphorism"], "premises": [], "conclusion": {"op": "bool", "value": True}},
            ],
            "query": {"kind": "typecheck"},
        }
        transitive_import = {
            "kind": "typed_ir_v1",
            "stage": "compiler_typecheck",
            "declarations": [
                du_decl,
                {"kind": "sys", "id": "mid_sys", "stratum": "S1", "imports": ["du_aphorism"], "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "claim", "id": "ce_transitive", "stratum": "S2", "imports": ["mid_sys"], "conclusion": {"op": "bool", "value": True}},
            ],
            "query": {"kind": "typecheck"},
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f9_01_") as td:
            for name, payload in (("direct.json", direct_import), ("transitive.json", transitive_import)):
                p = _write_json_spec(td, name, payload)
                proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"])
                self.assertEqual(proc.returncode, 4, msg=f"{name} expected exit 4, got {proc.returncode}")
                out = extract_cli_json(proc)
                self.assertIn("READ_IMPORT", _verdict_of(out) + json.dumps(out, ensure_ascii=False))

    def test_t2_f9_02_du_layer_empty_or_unflagged_delta_premise_rejected(self) -> None:
        no_delta = {
            "kind": "typed_ir_v1",
            "stage": "reading_lock",
            "declarations": [
                {
                    "kind": "reading",
                    "id": "du_no_delta",
                    "stratum": "U",
                    "src_span": "道德经·一章",
                    "source_offset": 0,
                    "delta_premise": [],
                    "reading_role": "orthodox",
                    "verdict": "WITNESS_FOUND",
                }
            ],
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f9_02_") as td:
            p = _write_json_spec(td, "no_delta.json", no_delta)
            proc = run_daoli_cli(self.root, ["refute", str(p), "--stage", "reading_lock", "--json"])
        self.assertNotIn("invalid choice", proc.stderr.lower(), msg=proc.stderr)
        self.assertIn(proc.returncode, {2, 4})
        comb = (proc.stdout + proc.stderr).lower()
        self.assertTrue("delta_premise" in comb or "δ_premise" in comb or "premise" in comb, msg=comb)

    def test_t2_f9_03_du_layer_shared_src_span_conflict_even_renamed_locks_contested(self) -> None:
        contested_renamed = {
            "kind": "typed_ir_v1",
            "stage": "reading_lock",
            "declarations": [
                {
                    "kind": "reading",
                    "id": "renamed_reading_alpha",
                    "stratum": "U",
                    "src_span": "老子·四十四章/四十五章",
                    "source_offset": 88,
                    "delta_premise": ["bounded_R_2"],
                    "reading_role": "orthodox",
                    "verdict": "WITNESS_FOUND",
                },
                {
                    "kind": "reading",
                    "id": "renamed_reading_beta",
                    "stratum": "U",
                    "src_span": "老子·四十四章/四十五章",
                    "source_offset": 88,
                    "delta_premise": ["unbounded_draw"],
                    "reading_role": "rival",
                    "verdict": "REFUTED",
                },
            ],
        }
        unanimous = {
            "kind": "typed_ir_v1",
            "stage": "reading_lock",
            "declarations": [
                {
                    "kind": "reading",
                    "id": "u_a",
                    "stratum": "U",
                    "src_span": "老子·四十四章/四十五章",
                    "source_offset": 88,
                    "delta_premise": ["bounded_R_2"],
                    "reading_role": "orthodox",
                    "verdict": "WITNESS_FOUND",
                },
                {
                    "kind": "reading",
                    "id": "u_b",
                    "stratum": "U",
                    "src_span": "老子·四十四章/四十五章",
                    "source_offset": 88,
                    "delta_premise": ["bounded_R_2"],
                    "reading_role": "rival",
                    "verdict": "WITNESS_FOUND",
                },
            ],
        }
        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f9_03_") as td:
            p_con = _write_json_spec(td, "contested.json", contested_renamed)
            p_una = _write_json_spec(td, "unanimous.json", unanimous)
            res_con = run_daoli_cli(self.root, ["refute", str(p_con), "--stage", "reading_lock", "--json"])
            res_una = run_daoli_cli(self.root, ["refute", str(p_una), "--stage", "reading_lock", "--json"])
        self.assertEqual(res_con.returncode, 3, msg=res_con.stderr)
        self.assertEqual(_verdict_of(extract_cli_json(res_con)), "CONTESTED_READING")
        self.assertEqual(res_una.returncode, 0, msg=res_una.stderr)
        self.assertEqual(_verdict_of(extract_cli_json(res_una)), "UNCONTESTED_READING")

    def test_t2_f9_04_exact_fraction_rejects_bool_nan_inf_and_float_drift(self) -> None:
        exact = loads_exact_json('{"a": 0.1, "b": 0.2, "c": 0.3, "eps": 2.0000000000000001}')
        self.assertEqual(exact["a"] + exact["b"], exact["c"])
        self.assertGreater(exact["eps"], Fraction(2))

        for bad_json in ('{"x": NaN}', '{"x": Infinity}', '{"x": -Infinity}'):
            with self.assertRaises(ValueError):
                loads_exact_json(bad_json)

        with tempfile.TemporaryDirectory(prefix="e2e_a2_t2_f9_04_") as td:
            for bad_label, bad_reserve_token in (("bool", "true"), ("negative", "-0.01"), ("blank", '""')):
                bad_json = (
                    '{"case_id": "frac_tamper", "domain": "test", "title": "frac_tamper", '
                    f'"slots": {{"reserve": {bad_reserve_token}, "draw": 1, "supply": 1}}}}'
                )
                p = Path(td) / "bad_num.json"
                p.write_text(bad_json, encoding="utf-8")
                proc = run_daoli_cli(self.root, ["check", str(p), "--json"])
                self.assertEqual(
                    proc.returncode,
                    2,
                    msg=f"Expected exit 2 for {bad_label} ({bad_reserve_token}), got {proc.returncode}",
                )

    def test_t2_f9_05_python_minus_o_safety_and_zero_banned_words_in_ir(self) -> None:
        # 1. Verify zero ast.Assert nodes and zero banned tokens in all staging e2e_prc files.
        e2e_dir = Path(__file__).resolve().parent
        own_files = (
            e2e_dir / "__init__.py",
            e2e_dir / "_opaque_harness.py",
            e2e_dir / "test_e2e_a1_phase0_artifacts_and_worktree.py",
            Path(__file__).resolve(),
        )
        for py_file in own_files:
            if not py_file.is_file():
                continue
            src = py_file.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(py_file))
            asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], msg=f"Found forbidden assert statements in {py_file.name}")
            hits = scan_banned_words(src)
            self.assertEqual(hits, [], msg=f"Found banned tokens {hits} in {py_file.name}")

        # 2. Verify tools/daoli.py runs cleanly under -B -O on built-in diagnose list.
        proc = run_daoli_cli(self.root, ["diagnose", "list", "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        data = extract_cli_json(proc)
        self.assertIn("structural_cases", data)


if __name__ == "__main__":
    unittest.main()
