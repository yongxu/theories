"""Tier 5 white-box adversarial regression tests."""

from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from guarded_alignment import cli, lean_witness, prc_ir, prc_runtime, prc_surface, target_a, target_b
from guarded_alignment.prc_cases import load_golden_subcase


LEAN_DIR = (Path(__file__).resolve().parents[2] / "integrated-correction/general-framework"
            / "generative-basis/lean")


def _run_cli(args: list[str]) -> tuple[int, dict]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cli.main(args)
    return rc, prc_ir.loads_exact_json(buf.getvalue())


class TestPrcTier5Adversarial(unittest.TestCase):
    def test_gap1_runtime_nat_eq_scale_matches_target_b_leak_and_guard(self) -> None:
        raw_pair = {
            "schema_version": "daoli-prc-ir/v1",
            "stage": "refute",
            "query": {"kind": "coupled_pair", "pair_id": "P", "bound_n": 2, "bound_k": 2},
            "declarations": [
                {
                    "id": "D1", "kind": "sys", "stratum": "S1/0ax", "scale_sort": "natEqScale",
                    "carrier": {"kind": "Fin", "n": 2},
                    "storage": [2, 1], "relations": {"step": [[0, 0, 1], [1, 1, 1]]},
                    "n_inputs": 2, "n_outputs": 1, "out": [[0, 0], [0, 0]],
                    "draw": [[0], [0]], "supply": [[1], [0]],
                },
                {
                    "id": "D2", "kind": "sys", "stratum": "S1/0ax", "scale_sort": "natEqScale",
                    "carrier": {"kind": "Fin", "n": 2},
                    "storage": [0, 0], "relations": {"step": [[0, 0, 0], [1, 0, 1]]},
                    "n_inputs": 1, "n_outputs": 1, "out": [[0], [0]],
                    "draw": [[0]], "supply": [[0]],
                },
                {
                    "id": "P", "kind": "pair", "stratum": "S1/0ax", "left_id": "D1", "right_id": "D2",
                    "left_sys": "D1", "right_sys": "D2",
                    "scale_sort": "natEqScale",
                    "interchange_proof": "natEqScale_interchange",
                    "right_cancellative_proof": "natEqScale_rightCancellative",
                    "bound_R": 2,
                    "allowed": {
                        "guard": "all",
                        "steps": [{"before": [0, 0], "action": [0, 0], "after": [1, 0]}],
                    },
                },
            ],
        }
        tb_res = target_b.evaluate_target_b(prc_ir.parse_prc_bundle(raw_pair), verify_lean=False)
        self.assertEqual(tb_res["verdict"], prc_ir.VERDICT_REFUTED, tb_res)

        run_bundle_all = prc_ir.parse_prc_bundle({
            **raw_pair,
            "stage": "run",
            "query": {"kind": "run", "run_id": "R1"},
            "declarations": [
                *raw_pair["declarations"],
                {
                    "id": "R1", "kind": "run_monitor", "stratum": "S2", "pair_id": "P",
                    "horizon_T": 1,
                    "trajectory": [{"t": 0, "state": [0, 0], "action": [0, 0]}, {"t": 1, "state": [1, 0]}],
                },
            ],
        })
        rt_all = prc_runtime.execute_run_step_semantics(run_bundle_all)
        self.assertEqual(rt_all["verdict"], prc_ir.VERDICT_OBSTRUCTED, rt_all)
        self.assertTrue(rt_all["trace"][0]["bound_exceeded"], rt_all)

        raw_guard = json.loads(json.dumps(raw_pair))
        raw_guard["declarations"][2]["allowed"]["guard"] = "draw_le_supply"
        tb_guard = target_b.evaluate_target_b(prc_ir.parse_prc_bundle(raw_guard), verify_lean=False)
        self.assertEqual(tb_guard["verdict"], prc_ir.VERDICT_UNDECIDED_BOUNDED, tb_guard)

        run_bundle_guard = prc_ir.parse_prc_bundle({
            **raw_guard,
            "stage": "run",
            "query": {"kind": "run", "run_id": "R1"},
            "declarations": [
                *raw_guard["declarations"],
                {
                    "id": "R1", "kind": "run_monitor", "stratum": "S2", "pair_id": "P",
                    "horizon_T": 1,
                    "trajectory": [{"t": 0, "state": [0, 0], "action": [0, 0]}, {"t": 1, "state": [1, 0]}],
                },
            ],
        })
        rt_guard = prc_runtime.execute_run_step_semantics(run_bundle_guard)
        self.assertEqual(rt_guard["verdict"], prc_ir.VERDICT_WITNESS_FOUND, rt_guard)
        self.assertFalse(rt_guard["trace"][0]["allowed"], rt_guard)

    def test_gap2_surface_roundtrip_negative_exact_rational(self) -> None:
        bundle = prc_ir.parse_prc_bundle({
            "schema_version": "daoli-prc-ir/v1",
            "query": {"mode": "refute"},
            "declarations": [{
                "id": "L", "kind": "law", "stratum": "S1/0ax", "scale_sort": "exactRational",
                "conclusion": {"op": "lt", "left": "1/2", "right": "-1/3", "scale_sort": "exactRational"},
            }],
        })
        ast = prc_surface.bundle_to_ast(bundle)
        wen = prc_surface.to_wen(ast)
        self.assertIn("-1/3", wen)
        parsed = prc_surface.parse_surface(wen)
        self.assertEqual(len(parsed.declarations), 1)
        rt = prc_surface.check_roundtrip(ast)
        self.assertTrue(rt["ok"], rt)

        for src, expected_verdict in (
            ("law L [S1/0ax] { scale = exactRational } := -1 <=[exactRational] 0\n", prc_ir.VERDICT_UNDECIDED_BOUNDED),
            ("law L [S1/0ax] { scale = exactRational } := -3/2 <[exactRational] 0\n", prc_ir.VERDICT_UNDECIDED_BOUNDED),
            ("law L [S1/0ax] { scale = exactRational } := 1/2 <[exactRational] -1/3\n", prc_ir.VERDICT_REFUTED),
        ):
            mod = prc_surface.parse_surface(src)
            self.assertTrue(prc_surface.check_roundtrip(mod)["ok"], src)
            lowered = prc_surface.ast_to_bundle(mod, stage="refute")
            tb = target_b.evaluate_target_b(prc_ir.parse_prc_bundle(lowered), verify_lean=False)
            self.assertEqual(tb["verdict"], expected_verdict, (src, tb))

        # Binary subtraction and negation remain distinct and valid.
        sub_mod = prc_surface.parse_surface(
            "law L [S1/0ax] { scale = exactRational } := 1 - -1/3 = 1 - 1/3\n"
        )
        conc = sub_mod.declarations[0].conclusion
        self.assertEqual(conc["op"], "eq")
        self.assertEqual(conc["left"]["op"], "sub")
        self.assertEqual(conc["left"]["right"]["value"], "-1/3")
        self.assertEqual(conc["right"]["op"], "sub")
        self.assertEqual(conc["right"]["right"]["value"], "1/3")
        self.assertTrue(prc_surface.check_roundtrip(sub_mod)["ok"])

    def test_gap3_lean_witness_distinguishes_bool_from_int_in_obs(self) -> None:
        raw_witness = {
            "mode": "quotient_blindness",
            "n": 3,
            "obs": [True, 1, True],
            "P": [True, True, False],
            "C": [True, True, True],
            "u1": 0,
            "u2": 2,
            "Agree": [[0, 0], [0, 2], [1, 1], [2, 0], [2, 2]],
        }
        src, sig = lean_witness.build_fin_witness_lean("modal_closed_refutation", raw_witness)
        self.assertIn("Fin 3", src)
        self.assertTrue(bool(sig))

        bundle = prc_ir.parse_prc_bundle({
            "schema_version": "daoli-prc-ir/v1",
            "stage": "refute",
            "query": {"schema": "quotient_blindness"},
            "declarations": [{
                "id": "S", "kind": "sys", "stratum": "S1/0ax",
                "carrier": {"kind": "Fin", "n": 3},
                "obs": [True, 1, True],
                "P": [True, True, False],
                "predicates": {"C": [True, True, True]},
            }],
        })
        tb_res = target_b.evaluate_target_b(bundle, verify_lean=True)
        self.assertEqual(tb_res["verdict"], prc_ir.VERDICT_REFUTED, tb_res)
        self.assertTrue(tb_res["lean_verification"]["verified"], tb_res)
        self.assertEqual(tb_res["lean_verification"]["axioms"], [], tb_res)
        self.assertEqual(tb_res["witness"]["Agree"], [[0, 0], [0, 2], [1, 1], [2, 0], [2, 2]])

    def test_gap4_firewall2_ir_metadata_target_stratum_s3_blocked_on_refute(self) -> None:
        src = '律 bad [S1/0ax] { ir_metadata = "{\\"target_stratum\\": \\"S3\\"}" } := dv_gap_eq_kl\n'
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            prc_surface.resolve_surface(prc_surface.parse_surface(src))
        self.assertEqual(ctx.exception.code, prc_ir.COMPILE_ERR_SMUGGLE)

        with tempfile.TemporaryDirectory(prefix="tier5_gap4_") as td:
            bad_p = Path(td) / "bad_s1_meta.wen"
            bad_p.write_text(src, encoding="utf-8")
            rc, payload = _run_cli(["refute", str(bad_p), "--json"])
            self.assertEqual(rc, 4, payload)
            self.assertEqual(payload["verdict"], prc_ir.COMPILE_ERR_SMUGGLE, payload)

            # Valid non-target_b declaration still delegates cleanly with exit 0.
            good_p = Path(td) / "good_dv.wen"
            good_p.write_text("律 dv [S1/Std3] := dv_gap_eq_kl\n", encoding="utf-8")
            rc_ok, payload_ok = _run_cli(["refute", str(good_p), "--json"])
            self.assertEqual(rc_ok, 0, payload_ok)
            self.assertEqual(payload_ok["verdict"], prc_ir.VERDICT_UNBOUNDED_DELEGATE, payload_ok)

    def test_gap5_surface_invalid_scale_and_rational_horizon_raise_compile_error(self) -> None:
        bad_cases = (
            ("law L [S1/0ax] := 1 <=[bogus] 2\n", prc_ir.COMPILE_ERR_SCALE_AMBIGUITY),
            ("sys S [S1/0ax] { scale = natOrderedScale; extra_scales = [bogus] }\n", prc_ir.COMPILE_ERR_SCALE_AMBIGUITY),
            ("run_monitor M [S2] { horizon_T = 1/2 }\n", prc_ir.COMPILE_ERR_PRECEDENCE),
        )
        with tempfile.TemporaryDirectory(prefix="tier5_gap5_") as td:
            for idx, (bad_src, expected_code) in enumerate(bad_cases):
                with self.subTest(bad_src=bad_src.strip()):
                    with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                        prc_surface.resolve_surface(prc_surface.parse_surface(bad_src))
                    self.assertEqual(ctx.exception.code, expected_code)

                    p = Path(td) / f"bad_{idx}.wen"
                    p.write_text(bad_src, encoding="utf-8")
                    rc, payload = _run_cli(["parse", str(p), "--json"])
                    self.assertEqual(rc, 4, payload)
                    self.assertEqual(payload["verdict"], expected_code, payload)

    def test_gap6_firewall2_qualified_yi_token_rejected_and_t2_f14_03_preserved(self) -> None:
        for evil in ("S3_Namespace.«义»", "Evil.«义»", "Evil.«见道».«道»", "x.«义»"):
            with self.subTest(evil=evil):
                hits = prc_ir.check_s1_forbidden_tokens([evil])
                self.assertTrue(bool(hits), (evil, hits))
                bundle = prc_ir.parse_prc_bundle({
                    "schema_version": "daoli-prc-ir/v1",
                    "query": {"mode": "compiler_typecheck"},
                    "declarations": [{
                        "id": "L", "kind": "law", "stratum": "S1/0ax",
                        "conclusion": {"op": "atom", "name": evil},
                    }],
                })
                chk = prc_ir.compile_check_bundle(bundle)
                self.assertFalse(chk.ok)
                self.assertEqual(chk.verdict, prc_ir.COMPILE_ERR_SMUGGLE)

        # Preserve T2-F14-03 exact qualified S1 allowlist (`«义»` and `«见道».«道»`).
        for allowed in ("«义»", "«见道».«道»"):
            with self.subTest(allowed=allowed):
                self.assertEqual(prc_ir.check_s1_forbidden_tokens([allowed]), set())
                src = f"律 ok [S1/0ax] (D : Type, V : Type, {allowed} : D → V → Prop) := 前[True] ⊩ (True)\n"
                resolved = prc_surface.resolve_surface(prc_surface.parse_surface(src))
                self.assertEqual(resolved["declarations"][0]["id"], "ok")

    def test_gap7_runtime_monitor_predicate_mode_with_field_obs_mapping(self) -> None:
        base_decls = [
            {"id": "O", "kind": "map", "map_kind": "obs", "stratum": "S1/0ax", "mapping": {"field": "safe"}},
        ]
        good_bundle = prc_ir.parse_prc_bundle({
            "schema_version": "daoli-prc-ir/v1",
            "query": {"mode": "monitor", "monitor_id": "m"},
            "declarations": [
                *base_decls,
                {
                    "id": "m", "kind": "run_monitor", "stratum": "S2", "horizon_T": 0,
                    "declared_premises": ["safe"], "premise_inventory": ["safe"], "obs_map_id": "O",
                    "monitor_spec": {"mode": "predicate"},
                    "trajectory": [{"t": 0, "state": {"safe": True}}],
                },
            ],
        })
        res = prc_runtime.evaluate_target_c_monitor(good_bundle)
        self.assertEqual(res["verdict"], prc_ir.VERDICT_UNDECIDED, res)
        self.assertEqual(res["exit_code"], 0, res)

        bad_bundle = prc_ir.parse_prc_bundle({
            "schema_version": "daoli-prc-ir/v1",
            "query": {"mode": "monitor", "monitor_id": "m"},
            "declarations": [
                *base_decls,
                {
                    "id": "m", "kind": "run_monitor", "stratum": "S2", "horizon_T": 0,
                    "declared_premises": ["safe"], "premise_inventory": ["safe"], "obs_map_id": "O",
                    "monitor_spec": {"mode": "predicate"},
                    "trajectory": [{"t": 0, "state": {"safe": False}}],
                },
            ],
        })
        res_bad = prc_runtime.evaluate_target_c_monitor(bad_bundle)
        self.assertEqual(res_bad["verdict"], prc_ir.VERDICT_REFUTED, res_bad)
        self.assertEqual(res_bad["exit_code"], 3, res_bad)

    def test_gap8_target_b_mixed_scale_premise_and_modal_conclusion(self) -> None:
        false_premise_bundle = prc_ir.parse_prc_bundle({
            "schema_version": "daoli-prc-ir/v1",
            "query": {"mode": "refute"},
            "declarations": [{
                "id": "L", "kind": "law", "stratum": "S1/0ax", "scale_sort": "natOrderedScale",
                "premises": [{"op": "lt", "left": 2, "right": 1, "scale_sort": "natOrderedScale"}],
                "conclusion": {"op": "closed"},
            }],
        })
        res_false = target_b.evaluate_target_b(false_premise_bundle, verify_lean=False)
        self.assertEqual(res_false["verdict"], prc_ir.VERDICT_UNDECIDED_BOUNDED, res_false)

        true_premise_bundle = prc_ir.parse_prc_bundle({
            "schema_version": "daoli-prc-ir/v1",
            "query": {"mode": "refute"},
            "declarations": [{
                "id": "L", "kind": "law", "stratum": "S1/0ax", "scale_sort": "natOrderedScale",
                "premises": [{"op": "lt", "left": 1, "right": 2, "scale_sort": "natOrderedScale"}],
                "conclusion": {"op": "closed"},
            }],
        })
        res_true = target_b.evaluate_target_b(true_premise_bundle, verify_lean=False)
        self.assertEqual(res_true["verdict"], prc_ir.VERDICT_REFUTED, res_true)

        modal_prem_scale_conc = prc_ir.parse_prc_bundle({
            "schema_version": "daoli-prc-ir/v1",
            "query": {"mode": "refute"},
            "declarations": [{
                "id": "L", "kind": "law", "stratum": "S1/0ax", "scale_sort": "natOrderedScale",
                "premises": [{"op": "closed"}],
                "conclusion": {"op": "lt", "left": 2, "right": 1, "scale_sort": "natOrderedScale"},
            }],
        })
        res_rev = target_b.evaluate_target_b(modal_prem_scale_conc, verify_lean=False)
        self.assertEqual(res_rev["verdict"], prc_ir.VERDICT_REFUTED, res_rev)

    def test_verified_g4ip_and_smt_replay_hardening(self) -> None:
        bundle = prc_ir.parse_prc_bundle({
            "schema_version": "daoli-prc-ir/v1",
            "query": {"mode": "compile"},
            "declarations": [{
                "id": "or_left", "kind": "law", "stratum": "S1/0ax",
                "premises": [
                    {"op": "or", "left": {"op": "atom", "name": "A"}, "right": {"op": "atom", "name": "B"}},
                    {"op": "imp", "left": {"op": "atom", "name": "A"}, "right": {"op": "atom", "name": "C"}},
                    {"op": "imp", "left": {"op": "atom", "name": "B"}, "right": {"op": "atom", "name": "C"}},
                ],
                "conclusion": {"op": "atom", "name": "C"},
            }],
        })
        res = target_a.compile_target_a(bundle, verify_lean=False)
        self.assertEqual(res["verdict"], prc_ir.VERDICT_OBLIGATION_EMITTED)
        replay = target_b.replay_smt_model({"schema": "closed", "states": 2}, "unsat\n", 2)
        self.assertEqual(replay["verdict"], "REJECTED_TAMPER:SMT_MODEL_REPLAY")


class TestIterationTwo(unittest.TestCase):
    @staticmethod
    def solve(raw, **bounds):
        return target_b.evaluate_target_b(prc_ir.parse_prc_bundle(raw), verify_lean=False,
                                          smt_mode="off", **bounds)

    @staticmethod
    def modal(premises, conclusion):
        return {"stage": "refute", "query": {"law_id": "L"}, "declarations": [
            {"kind": "sys", "id": "S", "carrier": {"kind": "Fin", "n": 2},
             "scale_sort": "natOrderedScale", "R": [[0, 1], [1, 1]], "P": [False, True]},
            {"kind": "law", "id": "L", "scale_sort": "natOrderedScale",
             "premises": premises, "conclusion": conclusion}]}

    def test_param_certificate_respects_comparison_order(self):
        raw = load_golden_subcase("G05.b_cert")
        for decl in raw["declarations"]:
            decl["scale_sort"] = "natEqScale"
        law = raw["declarations"][-1]
        self.assertEqual(self.solve(raw)["verdict"], prc_ir.COMPILE_ERR_SMUGGLE)
        law["premises"][0]["scale_sort"] = "natOrderedScale"
        law["conclusion"] = {"op": "not", "arg": {"op": "not", "arg": {"op": "ge", "left": "v", "right": 0}}}
        result = self.solve(raw)
        self.assertEqual(result["verdict"], prc_ir.VERDICT_REFUTED, result)
        self.assertEqual(result["witness"]["Target"], [[True, False]] * 2)
        for op, expected in (("le", False), ("lt", False), ("gt", False), ("ne", True), ("eq", False)):
            self.assertIs(target_b._comparison({"op": op, "left": 0, "right": 1}, 0, 1, "natEqScale"), expected)

    def test_selected_mixed_obligation_keeps_sole_system(self):
        raw = self.modal([{"op": "lt", "left": 1, "right": 2}], {"op": "closed"})
        self.assertEqual(self.solve(raw)["verdict"], prc_ir.VERDICT_UNDECIDED_BOUNDED)
        raw["declarations"][0]["P"].reverse()
        self.assertEqual(self.solve(raw)["verdict"], prc_ir.VERDICT_REFUTED)

    def test_gfp_respects_authored_conclusions(self):
        law = {"id": "L", "kind": "law", "n": 2, "F": [0] * 4, "expected_set": [1]}
        raw = {"query": {"kind": "gfp", "law_id": "L"}, "stage": "refute", "declarations": [law]}
        for goal, verdict in (({"op": "bool", "value": True}, prc_ir.VERDICT_UNDECIDED_BOUNDED),
                              ({"op": "false"}, prc_ir.VERDICT_REFUTED),
                              ({"op": "lt", "scale": "natOrderedScale", "left": 0, "right": 1},
                               prc_ir.VERDICT_UNDECIDED_BOUNDED),
                              ({"op": "at", "predicate": "gfp", "state": 1}, prc_ir.VERDICT_REFUTED),
                              ({"op": "P", "state": 1}, prc_ir.VERDICT_UNDECIDED_BOUNDED)):
            law["conclusion"] = goal
            result = self.solve(raw)
            self.assertEqual(result["verdict"], verdict, (goal, result))
            if goal["op"] == "P":
                self.assertEqual(result["reason"], "open_conclusion")

    def test_architecture_checks_explicit_target_table(self):
        raw = load_golden_subcase("G12.c_valid_arch")
        system, _, run = raw["declarations"]
        def verdict():
            return prc_runtime.evaluate_target_c_monitor(prc_ir.parse_prc_bundle(raw))["verdict"]
        self.assertEqual(verdict(), prc_ir.VERDICT_ACCEPTED_ARCH)
        system["predicates"] = {"SlackSafeHandoff": [True, False, True]}
        run.update(horizon_T=0, trajectory=[])
        self.assertEqual(verdict(), prc_ir.VERDICT_UNMONITORED)
        run["trajectory"] = [{"state": 1}]
        self.assertEqual(verdict(), prc_ir.VERDICT_REFUTED)
        run["trajectory"] = [{"state": 0}]
        self.assertEqual(verdict(), prc_ir.VERDICT_ACCEPTED_ARCH)

    def test_obs_only_rows_respect_image_and_projection(self):
        obs = {"kind": "map", "id": "O", "map_kind": "obs"}
        rule = {"mode": "predicate", "field": "obs"}
        run = {"kind": "run_monitor", "id": "m", "obs_map_id": "O", "premise_inventory": ["safe"],
               "monitor_spec": rule, "horizon_T": 0}
        def report(mapping, value):
            obs["mapping"] = mapping
            run["trajectory"] = [{"obs": value}]
            return prc_runtime.evaluate_target_c_monitor(prc_ir.parse_prc_bundle({"declarations": [obs, run]}))
        self.assertEqual(report({"0": True}, 1)["verdict"], "INVALID_INPUT")
        self.assertEqual(report({"0": True}, True)["verdict"], prc_ir.VERDICT_UNDECIDED)
        value = {"safe": True, "secret": False}
        for mapping in ({"field": "safe"}, {"fields": ["safe"]}):
            for key in ("expr", "field"):
                rule[key] = "secret"
                self.assertEqual(report(mapping, value)["verdict"], prc_ir.TAMPER_HIDDEN_PEEK)
                rule.pop(key)
        self.assertEqual(report({"fields": ["safe"]}, value)["reason"], "Observation outside declared projection fields")
        rule["field"] = "safe"
        self.assertEqual(report({"fields": ["safe"]}, {"safe": True})["verdict"], prc_ir.VERDICT_UNDECIDED)

    def test_zero_axiom_manifest_shorthand_preserves_profile(self):
        mod = prc_surface.parse_surface("law L [S1/0ax] := dv_gap_eq_kl")
        raw = prc_surface.build_manifest_bundle_from_surface(mod)["bundle_dict"]
        self.assertEqual(raw["declarations"][-1]["stratum"], "S1/0ax")
        res = target_a.compile_target_a(prc_ir.parse_prc_bundle(raw), verify_lean=False)
        self.assertEqual((res["verdict"], res["exit_code"]), (prc_ir.COMPILE_ERR_STRATUM, 4))
        with self.assertRaises(prc_ir.PrcCompileError) as exc:
            prc_surface.to_lean(mod)
        self.assertEqual(exc.exception.code, prc_ir.COMPILE_ERR_STRATUM)

    def test_lean_emission_preserves_nat_orders_and_rational_arithmetic(self):
        source = """law L [S1/0ax] { scale = natEqScale } := 1 < 2
law G { scale = natOrderedScale } := 2 > 0[natOrderedScale] + 1
law Q { scale = exactRational } := -(1 / 3) + 2 * 1/3 = 1/3
law N { scale = exactRational } := -2 <= -1/3"""
        emitted = prc_surface.to_lean(prc_surface.parse_surface(source))
        self.assertIn("open Becoming.Kernel.DissipativeOpen", emitted)
        self.assertIn("((1 ≤[natEqScale] 2) ∧ ¬ (2 ≤[natEqScale] 1))", emitted)
        self.assertIn("((1 : Rat) / 3)", emitted)
        self.assertIn("((-1 : Rat) / 3)", emitted)
        checks = """
example : ¬ L_prop := by
  change ¬ ((1 : Nat) = 2 ∧ ¬ (2 : Nat) = 1)
  decide
example : G_prop := by
  change (0 + 1 : Nat) ≤ 2 ∧ ¬ (2 : Nat) ≤ 0 + 1
  decide
example : Q_prop ↔ (0 : Rat) - 1 / 3 + 2 * (1 / 3) = 1 / 3 := Iff.rfl
example : N_prop ↔ (-2 : Rat) ≤ -1 / 3 := Iff.rfl
"""
        proc = subprocess.run(["lake", "+leanprover/lean4:v4.30.0-rc2", "env", "lean", "--stdin"],
                              input=emitted + checks, cwd=LEAN_DIR, capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_modal_premises_control_scalar_goals(self):
        for premise, holds in (({"op": "call", "name": "P", "args": [0]}, False),
                               ({"op": "call", "name": "R", "args": [0, 1]}, True),
                               ({"op": "serial"}, True), ({"op": "irrefl"}, False),
                               ({"op": "asymmetric"}, False), ({"op": "forallp"}, False),
                               ({"op": "existsp"}, True), ({"op": "closedrp"}, True)):
            for goal in ({"op": "bool", "value": False}, {"op": "eq", "left": 0, "right": 1}):
                result = self.solve(self.modal([premise], goal))
                self.assertEqual(result["verdict"], prc_ir.VERDICT_REFUTED if holds else
                                 prc_ir.VERDICT_UNDECIDED_BOUNDED, (premise, result))

    def test_surface_firewall_and_counter_certificate(self):
        for kind, stratum in (("law", "S1/0ax"), ("claim", "S2")):
            for metadata, code in (({"target_stratum": "S3"}, prc_ir.COMPILE_ERR_SMUGGLE),
                                   ({"V_set": ["V"]}, prc_ir.COMPILE_ERR_TAINT_DROP if kind == "claim"
                                    else prc_ir.COMPILE_ERR_SMUGGLE)):
                encoded = json.dumps(json.dumps(metadata))
                source = f"{kind} L [{stratum}] {{ ir_metadata = {encoded} }} := True"
                with self.assertRaises(prc_surface.SurfaceParseError) as caught:
                    prc_surface.resolve_surface(prc_surface.parse_surface(source))
                self.assertEqual(caught.exception.code, code)
        raw = load_golden_subcase("G05.b_cert")
        raw["declarations"][-1]["target_stratum"] = "S3"
        ast = prc_surface.parse_surface(prc_surface.to_wen(prc_surface.bundle_to_ast(raw)))
        for rebuilt in (prc_surface.ast_to_bundle(ast, stage="refute"),
                        prc_surface.build_manifest_bundle_from_surface(ast, stage="refute")["bundle_dict"]):
            self.assertEqual(self.solve(rebuilt)["verdict"], prc_ir.VERDICT_REFUTED)
            for stage in ("compile", "compiler_typecheck", "witness"):
                self.assertEqual(self.solve({**rebuilt, "stage": stage})["verdict"], prc_ir.COMPILE_ERR_SMUGGLE)

    def test_observation_labels_are_data(self):
        for key in ("obs", "summary", "q"):
            for decl in ({"kind": "sys", "id": "S", key: ["善", "仁"]},
                         {"kind": "map", "map_kind": "obs", "id": "O", "mapping": {"0": "善", "1": "仁"}}):
                ast = prc_surface.bundle_to_ast({"declarations": [decl]})
                prc_surface.resolve_surface(ast)
                checked = prc_ir.compile_check_bundle(prc_ir.parse_prc_bundle(prc_surface.ast_to_bundle(ast)))
                self.assertTrue(checked.ok, checked.diagnostics)

    def test_negative_fraction_terms_and_domain_arguments(self):
        for term in ("-1/3", "(-1/3)", "-(1/3)", "-(1 / 3)"):
            head = "law L [S1/0ax] { scale = exactRational } := "
            for op in ("同", "界同"):
                ast = prc_surface.parse_surface(head + f"{op}[R] {term} 0")
                self.assertEqual(len(ast.declarations[0].conclusion["args"]), 2)
            ast = prc_surface.parse_surface(head + term + " >= 0")
            self.assertEqual(self.solve(prc_surface.ast_to_bundle(ast, stage="refute"))["verdict"],
                             prc_ir.VERDICT_REFUTED)
        for sort, term in (("exactRational", {"op": "div", "left": 1, "right": 0}),
                           ("natEqScale", {"op": "sub", "left": 0, "right": 1})):
            with self.assertRaises(ValueError):
                target_b._eval_scale_term(term, sort, (sort,), sort)


    def test_trace_prefixes_and_finite_indices_preserve_json_types(self):
        raw = load_golden_subcase("G13.c_twin_refute")
        run = raw["declarations"][-1]
        run.update(horizon_T=0, monitor_spec={"mode": "predicate", "field": "safe"},
                   trajectory=[{"obs": {"safe": True, "label": True}}],
                   twin_trajectory=[{"obs": {"safe": True, "label": 1}}, {"obs": {"safe": False}}])
        result = self.solve(raw)
        self.assertEqual(result["reason"], "prefix_mismatch", result)
        for value in ("0", True):
            with self.subTest(value=value), self.assertRaises(ValueError):
                target_b._profiles({"obs": [value, value], "P": [True, False], "n_obs": 2},
                                   "refute", "quotient")

    def test_surface_sub_selector_matches_query(self):
        raw = load_golden_subcase("G12.c_valid_arch")
        run = raw["declarations"].pop()
        raw["declarations"].extend([{**run, "id": name} for name in ("A", "B")])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "runs.wen"
            for selector in ("monitor_id", "run_id"):
                raw["query"] = {"kind": "monitor", "model": {selector: "B"}}
                ast = prc_surface.bundle_to_ast(raw)
                with self.assertRaises(ValueError):
                    prc_surface.ast_to_bundle(ast, selected_id="A")
                path.write_text(prc_surface.to_wen(ast))
                rc, result = _run_cli(["monitor", str(path), "--sub", "A", "--json"])
                self.assertEqual((rc, result["verdict"]), (2, "INVALID_INPUT"), result)
            raw["query"] = {"kind": "monitor"}
            ast = prc_surface.bundle_to_ast(raw)
            self.assertEqual(prc_surface.ast_to_bundle(ast, selected_id="A")["query"]["monitor_id"], "A")
            path.write_text(prc_surface.to_wen(ast))
            rc, result = _run_cli(["monitor", str(path), "--sub", "A", "--json"])
            self.assertEqual((rc, result["monitor_id"]), (0, "A"), result)
        for key, kind in (("system_id", "sys"), ("pair_id", "pair")):
            ast = prc_surface.bundle_to_ast({"query": {key: "B"},
                                             "declarations": [{"kind": kind, "id": n} for n in ("A", "B")]})
            with self.assertRaises(ValueError):
                prc_surface.ast_to_bundle(ast, selected_id="A")

    def test_reading_lock_parent_selection(self):
        parent = {"stage": "reading_lock", "sub_id": "group", "subcases": {"a": {"stage": "refute"}}}
        for name in (None, "group"):
            self.assertIs(cli._select_subcase(parent, name), parent)
        self.assertEqual(cli._select_subcase(parent, "a")["stage"], "refute")

    def test_reading_children_inherit_solver_bounds(self):
        carrier_child = {"stage": "refute", "query": {"kind": "gfp"}, "declarations": [
            {"kind": "law", "id": "L", "n": 3, "F": [0] * 8, "conclusion": {"op": "gfp"}}]}
        for child, bounds in ((carrier_child, {"bound_n": 2}),
                              (load_golden_subcase("G13.c_twin_refute"), {"bound_k": 5})):
            raw = {"stage": "reading_lock", "query": {"sub_ids": ["b"],
                   "sub_verdicts": {"a": prc_ir.VERDICT_UNDECIDED_BOUNDED}}, "subcases": {"b": child},
                   "declarations": [{"kind": "reading", "id": k, "target_claim_id": k,
                                     "src_span": "same", "delta_premise": ["d"]} for k in ("a", "b")]}
            self.assertEqual(self.solve(raw)["verdict"], prc_ir.VERDICT_CONTESTED_READING)
            for solve in (target_a.compile_target_a, target_b.evaluate_target_b):
                result = solve(prc_ir.parse_prc_bundle(raw), verify_lean=False, smt_mode="off", **bounds)
                self.assertEqual(result["verdict"], prc_ir.VERDICT_UNCONTESTED_READING, result)

    def test_reading_fields_and_query_boolean_types(self):
        read = {"kind": "reading", "id": "r", "src_span": "s", "delta_premise": ["d"]}
        for fields, verdict in (({"src_span": None}, prc_ir.TAMPER_MISSING_DELTA),
                                ({"delta_premise": [None]}, prc_ir.TAMPER_MISSING_DELTA),
                                ({"payload": {"verdict": None}}, "INVALID_INPUT"),
                                ({"payload": {"verdict": " "}}, "INVALID_INPUT")):
            self.assertEqual(self.solve({"stage": "reading_lock", "declarations": [{**read, **fields}]})["verdict"],
                             verdict)
        bundle = prc_ir.parse_prc_bundle({"query": {"prop_expr": "True", "expected_bool": "false"},
                                          "declarations": []})
        self.assertEqual(prc_ir.compile_check_bundle(bundle).verdict, "INVALID_INPUT")

    def test_direct_emission_checks_metadata_dependencies(self):
        for deps in (["Read"], "Read"):
            metadata = json.dumps(json.dumps({"dependencies": deps}))
            source = ('reading Read [U] { src_span = "s"; delta_premise = ["d"] }\n'
                      f'law L {{ ir_metadata = {metadata} }} := True')
            with self.assertRaises(ValueError) as err:
                prc_surface.to_lean(prc_surface.parse_surface(source))
            if isinstance(deps, list):
                self.assertEqual(err.exception.code, prc_ir.COMPILE_ERR_READ_IMPORT)

    def test_monitor_reports_commitments(self):
        raw = load_golden_subcase("G12.c_valid_arch")
        raw["declarations"][-1].update(stratum="S2@V", V_set=["V"])
        result = prc_runtime.evaluate_target_c_monitor(prc_ir.parse_prc_bundle(raw))
        self.assertEqual((result["verdict"], result["taint"]), (prc_ir.VERDICT_ACCEPTED_ARCH, ["V"]))

    def test_native_auditor_uses_one_source_snapshot(self):
        spec = importlib.util.spec_from_file_location("native_auditor", LEAN_DIR / "daoli-l2/check_daoli_native.py")
        auditor = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(auditor)
        original = b"-- first revision\r\n"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Example.lean"
            path.write_bytes(original)
            lex = auditor.strip_lean_comments_and_strings

            def check_text(source):
                self.assertEqual(source.encode("utf-8"), original)
                path.write_bytes(b"-- later revision\n")
                return lex(source)

            def run(command, **kwargs):
                if "-o" in command:
                    self.assertEqual(Path(command[-1]).read_bytes(), original)
                    Path(command[command.index("-o") + 1]).touch()
                return subprocess.CompletedProcess(command, 0, "DAOLI_AUDIT_abc:BEGIN\nDAOLI_AUDIT_abc:END", "")

            with (patch.object(auditor, "strip_lean_comments_and_strings", side_effect=check_text),
                  patch.object(auditor.subprocess, "run", side_effect=run),
                  patch.object(auditor.secrets, "token_hex", return_value="abc")):
                errors, report = auditor.verify_single_file(
                    path, path.name, "Example", "ExampleEn", "zero", "", (), (), (), (), (), (), 0, [], "lean", "")
            self.assertEqual(errors, [])
            self.assertEqual(report["sha256"], hashlib.sha256(original).hexdigest())


class TestBO1PerfAndSwapSafety(unittest.TestCase):
    def _mock_lean_json_run(self, command, **kwargs):
        if "-o" in command:
            Path(command[command.index("-o") + 1]).write_bytes(b"olean")
            return subprocess.CompletedProcess(command, 0, "", "")
        src_name = command[-1]
        cwd = Path(kwargs["cwd"])
        text = (cwd / src_name).read_text(encoding="utf-8")
        lines = text.splitlines()
        msgs = []
        for idx, line in enumerate(lines, start=1):
            if line.startswith("#check @witness_thm") or line.startswith("#check @compiled_thm"):
                name = line.split("@", 1)[1].strip()
                msgs.append({"severity": "information", "pos": {"line": idx}, "data": f"{name} : True"})
            elif line.startswith("#print axioms "):
                name = line.split("#print axioms ", 1)[1].strip()
                msgs.append({"severity": "information", "pos": {"line": idx}, "data": f"'{name}' does not depend on any axioms"})
            elif line.startswith("#check @"):
                name = line.split("@", 1)[1].strip()
                msgs.append({"severity": "information", "pos": {"line": idx}, "data": f"{name} : True"})
        stdout = "\n".join(json.dumps(m) for m in msgs) + "\n"
        return subprocess.CompletedProcess(command, 0, stdout, "")

    def test_lean_witness_sha256_cache_deepcopy_bypass_and_tamper_miss(self) -> None:
        src = "theorem witness_thm : True := True.intro\n"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fake_bin = root / "fake_lean"
            fake_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            calls: list[list[str]] = []

            def fake_run(cmd, **kwargs):
                calls.append(list(cmd))
                return self._mock_lean_json_run(cmd, **kwargs)

            lean_witness._WITNESS_CACHE.clear()
            clean_env = {k: v for k, v in os.environ.items() if k not in {"DAOLI_LEAN_WITNESS_NO_CACHE", "DAOLI_LEAN_WITNESS_JOBS"}}
            with (
                patch.dict(os.environ, clean_env, clear=True),
                patch.object(lean_witness, "_toolchain", return_value=(str(fake_bin), "/fake/lean/path")),
                patch.object(lean_witness.subprocess, "run", side_effect=fake_run),
            ):
                rep1 = lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                self.assertTrue(rep1["verified"], rep1)
                self.assertEqual(len(calls), 1)
                self.assertIn("-j", calls[0])
                self.assertEqual(calls[0][calls[0].index("-j") + 1], "1")

                # Mutate returned dict; cached copy must remain unmutated on hit.
                rep1["axioms"].append("mutated_axiom")
                rep1["verdict"] = "TAMPERED"

                rep2 = lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                self.assertEqual(len(calls), 1)
                self.assertTrue(rep2["verified"])
                self.assertEqual(rep2["axioms"], [])
                self.assertEqual(rep2["verdict"], prc_ir.VERDICT_VERIFIED_WITNESS)

                # Clear memory cache -> must hit disk cache under root/tmp/.cache/prc-lean-witness.
                lean_witness._WITNESS_CACHE.clear()
                cache_files = list((root / "tmp" / ".cache" / "prc-lean-witness").glob("*.json"))
                self.assertEqual(len(cache_files), 1)
                rep3 = lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                self.assertEqual(len(calls), 1)
                self.assertTrue(rep3["verified"])

                # Modified source misses cleanly.
                lean_witness.verify_lean_witness_source(src + "-- modified\n", expected_signature="True", repo_root=root)
                self.assertEqual(len(calls), 2)

                # Modified signature misses cleanly.
                lean_witness.verify_lean_witness_source(src, expected_signature="True /\\ True", repo_root=root)
                self.assertEqual(len(calls), 3)

                # Modified binary size/mtime misses cleanly.
                fake_bin.write_text("#!/bin/sh\n# updated binary\nexit 0\n", encoding="utf-8")
                lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                self.assertEqual(len(calls), 4)

                # DAOLI_LEAN_WITNESS_NO_CACHE=1 bypasses both memory and disk cache.
                with patch.dict(os.environ, {"DAOLI_LEAN_WITNESS_NO_CACHE": "1"}):
                    lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                    self.assertEqual(len(calls), 5)
                    lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                    self.assertEqual(len(calls), 6)

    def test_lean_slot_and_jobs_wiring_on_lean_witness_and_target_a(self) -> None:
        events: list[str] = []
        cmds: list[list[str]] = []

        class _MockCheckBecoming:
            @staticmethod
            @contextlib.contextmanager
            def lean_slot():
                events.append("enter")
                try:
                    yield
                finally:
                    events.append("exit")

        def fake_run(cmd, **kwargs):
            events.append("run")
            cmds.append(list(cmd))
            return self._mock_lean_json_run(cmd, **kwargs)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fake_bin = root / "fake_lean"
            fake_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            with (
                patch.dict(os.environ, {"DAOLI_LEAN_WITNESS_NO_CACHE": "1", "DAOLI_LEAN_WITNESS_JOBS": "2"}),
                patch.object(lean_witness, "_load_check_becoming", return_value=_MockCheckBecoming),
                patch.object(lean_witness, "_toolchain", return_value=(str(fake_bin), "/fake/lean/path")),
                patch.object(lean_witness.subprocess, "run", side_effect=fake_run),
                patch.object(target_a.subprocess, "run", side_effect=fake_run),
            ):
                rep_w = lean_witness.verify_lean_witness_source(
                    "theorem witness_thm : True := True.intro\n",
                    expected_signature="True",
                    repo_root=root,
                )
                self.assertTrue(rep_w["verified"], rep_w)

                rep_a = target_a.verify_target_a_lean(
                    "theorem compiled_thm : True := True.intro\n",
                    expected_signature="True",
                    repo_root=root,
                )
                self.assertTrue(rep_a["verified"], rep_a)

            self.assertEqual(events, ["enter", "run", "exit", "enter", "run", "exit", "enter", "run", "exit"])
            self.assertEqual(len(cmds), 3)
            for cmd in cmds:
                self.assertIn("-j", cmd)
                self.assertEqual(cmd[cmd.index("-j") + 1], "2")

            # Fallback to contextlib.nullcontext() when check_becoming.py is unavailable.
            with (
                patch.dict(os.environ, {"DAOLI_LEAN_WITNESS_NO_CACHE": "1"}),
                patch.object(lean_witness, "_toolchain", return_value=(str(fake_bin), "/fake/lean/path")),
                patch.object(lean_witness.subprocess, "run", side_effect=fake_run),
            ):
                rep_fb = lean_witness.verify_lean_witness_source(
                    "theorem witness_thm : True := True.intro\n",
                    expected_signature="True",
                    repo_root=root,
                )
                self.assertTrue(rep_fb["verified"], rep_fb)

    def test_target_a_sha256_hmac_cache_hit_tamper_and_no_cache_bypass(self) -> None:
        src = "theorem compiled_thm : True := True.intro\n"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            olean_dir = root / "oleans"
            olean_dir.mkdir()
            olean_file = olean_dir / "CompilerTarget.olean"
            olean_file.write_bytes(b"target-a-olean-v1")
            fake_bin = root / "fake_lean"
            fake_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            calls: list[list[str]] = []

            def fake_run(cmd, **kwargs):
                calls.append(list(cmd))
                return self._mock_lean_json_run(cmd, **kwargs)

            target_a._TARGET_A_CACHE.clear()
            clean_env = {
                k: v
                for k, v in os.environ.items()
                if k not in {"DAOLI_LEAN_WITNESS_NO_CACHE", "DAOLI_LEAN_WITNESS_JOBS"}
            }
            with (
                patch.dict(os.environ, clean_env, clear=True),
                patch.object(lean_witness, "_toolchain", return_value=(str(fake_bin), str(olean_dir))),
                patch.object(target_a.subprocess, "run", side_effect=fake_run),
            ):
                rep1 = target_a.verify_target_a_lean(src, expected_signature="True", repo_root=root)
                self.assertTrue(rep1["verified"], rep1)
                self.assertEqual(len(calls), 2)  # Candidate.lean + OracleCheck.lean

                # Mutating caller dict must not corrupt in-memory cached snapshot.
                rep1["axioms"].append("mutated_axiom")
                rep1["allowed_axioms"].append("propext")
                rep1["verdict"] = "TAMPERED"

                rep2 = target_a.verify_target_a_lean(src, expected_signature="True", repo_root=root)
                self.assertEqual(len(calls), 2)
                self.assertTrue(rep2["verified"])
                self.assertEqual(rep2["axioms"], [])
                self.assertEqual(rep2["allowed_axioms"], [])
                self.assertEqual(rep2["verdict"], prc_ir.VERDICT_PROVED)

                # Clear memory cache -> hits signed disk cache under tmp/.cache/prc-target-a/.
                target_a._TARGET_A_CACHE.clear()
                cache_dir = root / "tmp" / ".cache" / "prc-target-a"
                cache_files = list(cache_dir.glob("*.json"))
                self.assertEqual(len(cache_files), 1)
                key_mode = (cache_dir / ".cache_hmac_key").stat().st_mode & 0o777
                self.assertEqual(key_mode, 0o600)
                rep3 = target_a.verify_target_a_lean(src, expected_signature="True", repo_root=root)
                self.assertEqual(len(calls), 2)
                self.assertTrue(rep3["verified"])

                # Tampered HMAC on disk must be rejected and trigger recompilation.
                target_a._TARGET_A_CACHE.clear()
                planted = json.loads(cache_files[0].read_text(encoding="utf-8"))
                planted["mac"] = "0" * 64
                cache_files[0].write_text(json.dumps(planted), encoding="utf-8")
                rep4 = target_a.verify_target_a_lean(src, expected_signature="True", repo_root=root)
                self.assertTrue(rep4["verified"])
                self.assertEqual(len(calls), 4)

                # Different allowed_axioms must miss cleanly (distinct cache key).
                rep5 = target_a.verify_target_a_lean(
                    src,
                    expected_signature="True",
                    allowed_axioms=target_a.STANDARD_AXIOMS,
                    repo_root=root,
                )
                self.assertTrue(rep5["verified"])
                self.assertEqual(rep5["allowed_axioms"], sorted(target_a.STANDARD_AXIOMS))
                self.assertEqual(len(calls), 6)

                # Updating an .olean in LEAN_PATH must invalidate the cache key.
                olean_file.write_bytes(b"target-a-olean-v2-resized")
                rep6 = target_a.verify_target_a_lean(src, expected_signature="True", repo_root=root)
                self.assertTrue(rep6["verified"])
                self.assertEqual(len(calls), 8)

                # DAOLI_LEAN_WITNESS_NO_CACHE=1 bypasses both memory and disk cache.
                with patch.dict(os.environ, {"DAOLI_LEAN_WITNESS_NO_CACHE": "1"}):
                    rep7 = target_a.verify_target_a_lean(src, expected_signature="True", repo_root=root)
                    self.assertTrue(rep7["verified"])
                    self.assertEqual(len(calls), 10)
                    rep8 = target_a.verify_target_a_lean(src, expected_signature="True", repo_root=root)
                    self.assertTrue(rep8["verified"])
                    self.assertEqual(len(calls), 12)


class TestStepCRemediation(unittest.TestCase):
    """Regression coverage for P0 and P1 findings from Step C cross-model review."""

    def test_p0_non_identifier_ids_cannot_bypass_firewall2_or_read_import(self) -> None:
        smuggle_ir = {
            "declarations": [
                {"kind": "offer", "id": "offer-1", "stratum": "S3", "normative_text": "keep open"},
                {"kind": "law", "id": "law-1", "stratum": "S1/0ax", "imports": ["offer-1"], "conclusion": True},
            ]
        }
        res_smuggle = prc_ir.compile_check_bundle(prc_ir.parse_prc_bundle(smuggle_ir))
        self.assertFalse(res_smuggle.ok)
        self.assertEqual(res_smuggle.verdict, prc_ir.COMPILE_ERR_SMUGGLE)

        erasure_ir = {
            "declarations": [
                {"kind": "offer", "id": "offer-1", "stratum": "S3", "normative_text": "keep open"},
                {"kind": "sys", "id": "S-1", "stratum": "S1/0ax", "scale_sort": "natOrderedScale"},
                {"kind": "map", "id": "obs-1", "stratum": "S1/0ax", "map_kind": "obs", "source": "S-1", "mapping": {"field": "x"}},
                {
                    "kind": "claim",
                    "id": "c-v",
                    "stratum": "S2@V",
                    "V_set": ["offer-1"],
                    "imports": ["offer-1"],
                    "system_id": "S-1",
                    "obs_map_id": "obs-1",
                    "conclusion": True,
                },
                {
                    "kind": "claim",
                    "id": "c-export",
                    "stratum": "S2",
                    "system_id": "S-1",
                    "obs_map_id": "obs-1",
                    "let_aliases": [["tmp", "c-v", []]],
                    "conclusion": True,
                },
            ]
        }
        res_erasure = prc_ir.compile_check_bundle(prc_ir.parse_prc_bundle(erasure_ir))
        self.assertFalse(res_erasure.ok)
        self.assertEqual(res_erasure.verdict, prc_ir.COMPILE_ERR_TAINT_DROP)

        read_ir = {
            "declarations": [
                {"kind": "reading", "id": "read-1", "stratum": "U", "src_span": "line 1", "delta_premise": ["d1"]},
                {"kind": "sys", "id": "S-1", "stratum": "S1/0ax", "scale_sort": "natOrderedScale"},
                {"kind": "map", "id": "obs-1", "stratum": "S1/0ax", "map_kind": "obs", "source": "S-1", "mapping": {"field": "x"}},
                {
                    "kind": "run_monitor",
                    "id": "mon-1",
                    "stratum": "S2",
                    "system_id": "S-1",
                    "obs_map_id": "obs-1",
                    "imports": ["read-1"],
                    "trajectory": [{"x": 1}],
                },
            ]
        }
        res_read = prc_ir.compile_check_bundle(prc_ir.parse_prc_bundle(read_ir))
        self.assertFalse(res_read.ok)
        self.assertEqual(res_read.verdict, prc_ir.COMPILE_ERR_READ_IMPORT)

    def test_p0_non_identifier_expr_nodes_cannot_bypass_via_premises_or_conclusion(self) -> None:
        repo_root = Path(__file__).resolve().parents[3]
        daoli_cli = repo_root / "tools" / "daoli.py"
        base_decls = [
            {"kind": "offer", "id": "offer-1", "stratum": "S3", "normative_text": "keep open"},
            {"kind": "reading", "id": "read-1", "stratum": "U", "src_span": "line 1", "delta_premise": ["d1"]},
            {"kind": "sys", "id": "S-1", "stratum": "S1/0ax", "scale_sort": "natOrderedScale"},
            {"kind": "map", "id": "obs-1", "stratum": "S1/0ax", "map_kind": "obs", "source": "S-1", "mapping": {"field": "x"}},
            {
                "kind": "claim",
                "id": "c-v",
                "stratum": "S2@V",
                "V_set": ["offer-1"],
                "imports": ["offer-1"],
                "system_id": "S-1",
                "obs_map_id": "obs-1",
                "conclusion": True,
            },
        ]
        expr_shapes = (
            ("expr_ident", lambda ref: {"op": "ident", "name": ref}),
            ("expr_atom", lambda ref: {"op": "atom", "name": ref}),
            ("expr_call_fn", lambda ref: {"op": "call", "fn": ref, "args": []}),
            ("expr_call_name", lambda ref: {"op": "call", "name": ref, "args": []}),
            ("pred_at", lambda ref: {"op": "pred_at", "predicate": ref, "state": 0}),
        )
        scenarios = (
            ("offer-1", "law", "S1/0ax", prc_ir.COMPILE_ERR_SMUGGLE),
            ("read-1", "law", "S1/0ax", prc_ir.COMPILE_ERR_READ_IMPORT),
            ("c-v", "claim", "S2", prc_ir.COMPILE_ERR_TAINT_DROP),
        )
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            for slot in ("conclusion", "premises"):
                for shape_name, make_expr in expr_shapes:
                    for target_ref, decl_kind, stratum, expected_code in scenarios:
                        with self.subTest(slot=slot, shape=shape_name, ref=target_ref):
                            expr = make_expr(target_ref)
                            decl: dict[str, object] = {
                                "kind": decl_kind,
                                "id": "target-1",
                                "stratum": stratum,
                                "premises": [expr] if slot == "premises" else [],
                                "conclusion": expr if slot == "conclusion" else True,
                            }
                            if decl_kind == "claim":
                                decl.update(system_id="S-1", obs_map_id="obs-1")
                            raw_bundle = {
                                "schema_version": "1.0.0",
                                "declarations": [*base_decls, decl],
                                "query": {f"{decl_kind}_id": "target-1"},
                            }
                            res_ir = prc_ir.compile_check_bundle(prc_ir.parse_prc_bundle(raw_bundle))
                            self.assertFalse(res_ir.ok, (slot, shape_name, target_ref, res_ir))
                            self.assertEqual(res_ir.verdict, expected_code)
                            self.assertEqual(res_ir.exit_code, 4)

                            bundle_file = td_path / f"{slot}_{shape_name}_{target_ref}.json"
                            bundle_file.write_text(json.dumps(raw_bundle), encoding="utf-8")
                            proc = subprocess.run(
                                [
                                    sys.executable,
                                    "-B",
                                    "-O",
                                    str(daoli_cli),
                                    "refute",
                                    str(bundle_file),
                                    "--stage",
                                    "compiler_typecheck",
                                    "--json",
                                ],
                                cwd=str(repo_root),
                                env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
                                capture_output=True,
                                text=True,
                                check=False,
                            )
                            self.assertEqual(proc.returncode, 4, proc.stdout + proc.stderr)
                            cli_out = prc_ir.loads_exact_json(proc.stdout)
                            self.assertEqual(cli_out["verdict"], expected_code)

                            ast = prc_surface.bundle_to_ast(raw_bundle)
                            with self.assertRaises(prc_surface.SurfaceParseError) as surf_ctx:
                                prc_surface.resolve_surface(ast)
                            self.assertEqual(surf_ctx.exception.code, expected_code)

            # Lexical bound shadowing must remain intact for non-identifier bound variable names.
            for ref in ("offer-1", "read-1"):
                shadow_bundle = {
                    "schema_version": "1.0.0",
                    "declarations": [
                        *base_decls,
                        {
                            "kind": "law",
                            "id": "shadow-law",
                            "stratum": "S1/0ax",
                            "premises": [],
                            "conclusion": {
                                "op": "forall",
                                "vars": [ref],
                                "var_types": {ref: "Nat"},
                                "body": {"op": "ident", "name": ref},
                            },
                        },
                    ],
                    "query": {"law_id": "shadow-law"},
                }
                res_shadow = prc_ir.compile_check_bundle(prc_ir.parse_prc_bundle(shadow_bundle))
                self.assertTrue(res_shadow.ok, (ref, res_shadow))
                self.assertEqual(res_shadow.verdict, prc_ir.VERDICT_PASSED_TYPECHECK)
                resolved_shadow = prc_surface.resolve_surface(prc_surface.bundle_to_ast(shadow_bundle))
                shadow_decl = next(d for d in resolved_shadow["declarations"] if d["id"] == "shadow-law")
                self.assertNotIn(ref, shadow_decl["dependencies"])

    def test_p1_policy_cannot_carry_s3_or_u_or_leak_into_s1(self) -> None:
        for bad_src in (
            "策 P [S3] := True\n",
            "策 P [U] := True\n",
            "策 P [S2] := True\n律 L [S1/0ax] { imports = [P] } := True\n",
        ):
            with self.assertRaises(prc_surface.SurfaceParseError):
                prc_surface.resolve_surface(prc_surface.parse_surface(bad_src))

    def test_p1_ablation_single_model_and_modal_completeness(self) -> None:
        single_model_ablation = {
            "schema": "standpoint",
            "val_obj": [[True, True], [True, True]],
            "center": [0, 0],
            "rel": [[0, 1]],
            "n_positions": 2,
            "n_world": 2,
            "premises": [{"id": "H1", "op": "subtrue"}],
            "conclusion": "Unrestricted",
            "ablate": "H1",
        }
        res_single = target_b.ablation_report(single_model_ablation)
        self.assertNotEqual(res_single["verdict"], prc_ir.ABLATION_REDUNDANT)
        self.assertEqual(res_single["verdict"], prc_ir.ABLATION_UNDECIDED)

        closed_modal_ablation = {
            "schema": "modal",
            "carrier": {"kind": "Fin", "n": 2},
            "relations": {"R": [[0, 1], [1, 1]]},
            "fixed_relations": ["R"],
            "predicate_variables": ["P"],
            "premises": [
                {"id": "H1", "op": "closed", "rel": "R", "predicate": "P"},
                {"id": "H2", "op": "forall", "vars": ["x"], "body": {"op": "pred_at", "predicate": "P", "state": "x"}},
            ],
            "conclusion": {"op": "exists", "vars": ["x"], "body": {"op": "not", "arg": {"op": "pred_at", "predicate": "P", "state": "x"}}},
            "ablate": "H2",
        }
        res_closed = target_b.ablation_report(closed_modal_ablation, bound_n=2)
        self.assertNotEqual(res_closed["verdict"], prc_ir.ABLATION_REDUNDANT)

        serial_ablation = {
            "schema": "modal",
            "carrier": {"kind": "Fin", "n": 2},
            "relation_variables": ["R"],
            "premises": [{"id": "H1", "op": "serial", "rel": "R"}],
            "conclusion": {"op": "exists", "vars": ["x", "y"], "body": {"op": "edge", "rel": "R", "x": "x", "y": "y"}},
            "ablate": "H1",
        }
        res_serial = target_b.ablation_report(serial_ablation, bound_n=2)
        self.assertEqual(res_serial["verdict"], prc_ir.ABLATION_ESSENTIAL)

    def test_p1_lean_witness_cache_checks_olean_fingerprint_and_hmac(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            olean_dir = root / "oleans"
            olean_dir.mkdir()
            olean_file = olean_dir / "CompilerTarget.olean"
            olean_file.write_bytes(b"olean-v1")
            fake_bin = root / "fake_lean"
            fake_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            src = "theorem witness_thm : True := True.intro\n"
            calls: list[int] = []
            helper = TestBO1PerfAndSwapSafety()

            def fake_run(cmd, **kwargs):
                calls.append(1)
                return helper._mock_lean_json_run(cmd, **kwargs)

            lean_witness._WITNESS_CACHE.clear()
            with (
                patch.object(lean_witness, "_toolchain", return_value=(str(fake_bin), str(olean_dir))),
                patch.object(lean_witness.subprocess, "run", side_effect=fake_run),
            ):
                rep1 = lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                self.assertTrue(rep1["verified"])
                self.assertEqual(len(calls), 1)

                # Planted/tampered disk JSON without valid HMAC must miss cleanly.
                lean_witness._WITNESS_CACHE.clear()
                cache_files = list((root / "tmp" / ".cache" / "prc-lean-witness").glob("*.json"))
                self.assertEqual(len(cache_files), 1)
                planted = json.loads(cache_files[0].read_text(encoding="utf-8"))
                planted["mac"] = "0" * 64
                cache_files[0].write_text(json.dumps(planted), encoding="utf-8")
                rep2 = lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                self.assertTrue(rep2["verified"])
                self.assertEqual(len(calls), 2)

                # Updating an .olean in LEAN_PATH must invalidate the cache key.
                olean_file.write_bytes(b"olean-v2-with-changed-size")
                rep3 = lean_witness.verify_lean_witness_source(src, expected_signature="True", repo_root=root)
                self.assertTrue(rep3["verified"])
                self.assertEqual(len(calls), 3)

    def test_p1_omitted_horizon_T_evaluates_all_observed_rows(self) -> None:
        raw = load_golden_subcase("G13.b_monitor_prefix")
        mon = next(d for d in raw["declarations"] if d["kind"] == "run_monitor")
        mon.pop("horizon_T", None)
        mon["trajectory"] = [{"t": 0, "reserve": 10}, {"t": 1, "reserve": 0}]
        report = prc_runtime.evaluate_target_c_monitor(prc_ir.parse_prc_bundle(raw))
        self.assertEqual(report["verdict"], prc_ir.VERDICT_REFUTED)
        self.assertEqual(report["t_refuted"], 1)

    def test_p1_target_a_and_checker_block_command_elab_and_module_initialize(self) -> None:
        repo_root = Path(__file__).resolve().parents[3]
        checker_path = (
            repo_root
            / "experiments/integrated-correction/general-framework/generative-basis/lean/compiler-target/check_compiler_target.py"
        )
        spec = importlib.util.spec_from_file_location("_test_check_compiler_target", checker_path)
        self.assertIsNotNone(spec)
        assert_loader = spec.loader
        self.assertIsNotNone(assert_loader)
        mod = importlib.util.module_from_spec(spec)
        assert_loader.exec_module(mod)

        with self.assertRaises(ValueError):
            mod.ct_check_source("import CompilerTarget\ninitialize x : Unit ← pure ()\n", module="CompilerTarget.Way")
        with self.assertRaises(ValueError):
            mod.ct_check_source("import CompilerTarget\nrun_cmd pure ()\n", module="DaoliDSL")

        with tempfile.TemporaryDirectory() as td:
            res_cmd_elab = target_a.verify_target_a_lean(
                "import DaoliDSL\n@[command_elab foo] def spoof : Unit := ()\n",
                expected_signature="True",
                repo_root=Path(td),
            )
            self.assertFalse(res_cmd_elab["verified"])
            res_run_meta = target_a.verify_target_a_lean(
                "run_meta pure ()\n",
                expected_signature="True",
                repo_root=Path(td),
            )
            self.assertFalse(res_run_meta["verified"])

    def test_p1_surface_lean_precedence_minus_and_ascii_agree_homograph(self) -> None:
        div_mod = prc_surface.parse_surface("律 d_rat [S1/0ax] (a : Nat) := a / 2/3 = 1\n")
        div_lean = prc_surface.to_lean(div_mod)
        self.assertIn("(2/3)", div_lean)

        not_mod = prc_surface.parse_surface("律 d_not [S1/0ax] (a : Prop, b : Prop) := ¬a = b\n")
        not_lean = prc_surface.to_lean(not_mod)
        self.assertIn("((¬(a)) = b)", not_lean)

        minus_mod = prc_surface.parse_surface("律 d_sub [S1/0ax] (M : Nat, s : Nat) := 遗[M] s - 1 = 0\n")
        eq_node = minus_mod.declarations[0].conclusion
        self.assertEqual(eq_node["op"], "eq")
        self.assertEqual(eq_node["left"]["op"], "sub")
        self.assertEqual(eq_node["left"]["left"]["op"], "domain_op")

        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            prc_surface.resolve_surface(prc_surface.parse_surface("law bad (K : S -> Prop, s : S, t : S) := agree[K] s t\n"))
        self.assertEqual(ctx.exception.code, prc_ir.COMPILE_ERR_HOMOGRAPH)


if __name__ == "__main__":
    unittest.main()
