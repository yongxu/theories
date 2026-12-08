"""Exact inputs, surface operators, strata, and reading identity."""

import unittest
from fractions import Fraction

from guarded_alignment import prc_ir as ir
from guarded_alignment.lean_witness import verify_lean_witness_source
from guarded_alignment.prc_cases import load_golden_bundle

try:
    from . import should_skip_live_lean
except ImportError:
    from tests import should_skip_live_lean


def check(*decls):
    return ir.compile_check_bundle(ir.parse_prc_bundle({"declarations": decls}))


class TestPrcIR(unittest.TestCase):
    def test_exact_numbers(self):
        a, b = ir.loads_exact_json("[0.1, 0.2]")
        self.assertIsInstance(a, Fraction)
        self.assertIsInstance(b, Fraction)
        self.assertEqual(a + b, Fraction("3/10"))
        for token in ("NaN", "Infinity", "-Infinity"):
            with self.subTest(token=token), self.assertRaises(ValueError):
                ir.loads_exact_json(token)
        for convert in (ir.to_exact_int, ir.to_exact_fraction):
            for value in (True, False, None, 1.0):
                with self.subTest(convert=convert.__name__, value=value), self.assertRaises(ValueError):
                    convert(value, "operand")

    def test_premise_binds_the_whole_biconditional(self):
        yes = {"op": "bool", "value": True}
        no = {"op": "bool", "value": False}
        expected = {"op": "pre_imp", "premises": [no],
                    "conclusion": {"op": "iff", "left": yes, "right": no}}
        for text in ("前[False] ⊩ True ↔ False", "pre[False] |- True <-> False"):
            with self.subTest(text=text):
                node = ir.parse_prop_expr(text)
                self.assertEqual(node, expected)
                self.assertIs(ir.eval_prop_expr(node), True)
                self.assertEqual(ir.format_prop_expr(node), "前[False] ⊩ (True ↔ False)")
                self.assertEqual(ir.format_prop_expr(node, style="ascii"), "pre[False] |- (True <-> False)")

    def test_context_and_relation_operators(self):
        sys = {"kind": "sys", "id": "S", "predicates": {"L": [[True, False]]}}
        legacy = {"op": "同", "rel": "L"}
        with self.assertRaises(ir.PrcCompileError) as raised:
            ir.parse_prc_bundle({"declarations": [{**sys, "ops": [legacy]}]})
        self.assertEqual(raised.exception.code, "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY")
        ops = [{"op": "同", "rel": "R"}, {"op": "界同", "live": "L"},
               {**legacy, "migrated_from_id": "JD1"}, {"op": "ctx_eq", "live": "L"}]
        bundle = ir.parse_prc_bundle({"declarations": [{**sys, "ops": ops}]})
        self.assertTrue(ir.compile_check_bundle(bundle).ok)
        agree, context, migrated, ascii_op = bundle.by_id["S"].ops
        self.assertEqual((agree["op"], agree["rel"]), ("agree", "R"))
        self.assertEqual(context["live"], "L")
        self.assertIn(context["op"], ("界同", "ctx_eq"))
        for node in (migrated, ascii_op):
            self.assertEqual((node["op"], node["live"]), ("ctx_eq", "L"))

    def test_summary_zero_and_fixed_point_forms(self):
        summary = ir.canonicalize_operator({"op": "通", "first": "q", "second": "L"})
        self.assertEqual((summary["op"], summary["live"], summary["summary"]), ("exact_summary", "L", "q"))
        zero = ir.canonicalize_operator({"op": "0[M]", "scale": "natOrderedScale"})
        self.assertEqual((zero["op"], zero["scale_sort"]), ("zero", "natOrderedScale"))
        fn = ir.canonicalize_operator({"op": "gfp", "F": "F"})
        self.assertEqual(fn["op"], "lambda")
        self.assertEqual(fn["body"], {"op": "gfp", "F": "F", "arg": fn["var"]})

    def test_two_scales_on_nat(self):
        ordered, equality = "natOrderedScale", "natEqScale"
        sys = {"kind": "sys", "id": "S", "carrier": {"kind": "Nat"},
               "scale_sort": ordered, "extra_scales": [equality]}
        for op in ("<=", "+", "0"):
            with self.subTest(op=op), self.assertRaises(ir.PrcCompileError) as raised:
                ir.parse_prc_bundle({"declarations": [{**sys, "ops": [{"op": op}]}]})
            self.assertEqual(raised.exception.code, "COMPILE_ERROR:SCALE_AMBIGUITY")

        ops = [{"op": "<=", "left": 0, "right": 1, "scale_sort": s} for s in (ordered, equality)]
        bundle = ir.parse_prc_bundle({"declarations": [{**sys, "ops": ops}]})
        self.assertEqual(list(bundle.by_id["S"].ops), ops)
        terms = [f"{op['scale_sort']}.le {op['left']} {op['right']}" for op in bundle.by_id["S"].ops]
        signature = "natOrderedScale.le 0 1 ∧ ¬ natEqScale.le 0 1"
        source = ("import Becoming.Kernel.DissipativeOpen\nopen Becoming.Kernel.DissipativeOpen\n"
                  f"theorem witness_thm : {terms[0]} ∧ ¬ {terms[1]} := ⟨Nat.zero_le _, Nat.zero_ne_one⟩")
        if should_skip_live_lean("Becoming/Kernel/DissipativeOpen.olean"):
            self.skipTest("EXACT_LEAN=0: DissipativeOpen.olean unavailable for live Lean witness check")
        receipt = verify_lean_witness_source(source, expected_signature=signature)
        self.assertTrue(receipt["verified"], receipt)
        self.assertEqual(receipt["axioms"], [])

    def test_handoff_requires_revocability(self):
        handoff = {"kind": "map", "map_kind": "handoff", "id": "π"}
        self.assertEqual(check(handoff).verdict, "COMPILE_ERROR:MISSING_REVOCABLE_PROOF")
        self.assertTrue(check({**handoff, "revocable_proof": "可撤 P Q π s0 c0"}).ok)

    def test_normative_projection_and_internal_value(self):
        wrapper = {"kind": "claim", "id": "projection",
                   "aliases": {"local": {"ref": "mechanism", "target_stratum": "S3"}}}
        law = {"kind": "law", "id": "mechanism"}
        self.assertEqual(check(law, wrapper).verdict, "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN")
        projection = {"kind": "law", "id": "projection", "aliases": {"local": "mechanism"},
                      "conclusion": {"op": "local"}, "target_stratum": "S3"}
        self.assertEqual(check(law, projection).verdict, "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN")
        self.assertEqual(check({**law, "val_obj_decls": [{"id": "signal", "stratum": "S3"}]}).verdict,
                         "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN")
        self.assertTrue(check({**law, "val_obj_decls": [{"id": "signal", "stratum": "S1"}]}).ok)

    def test_qualified_fields_and_observation_binder(self):
        system = {"kind": "sys", "id": "S"}
        obs = {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S", "mapping": [0, 1]}
        law = {"kind": "law", "id": "fields", "imports": ["obs"],
               "conclusion": {"op": "eq", "left": "obs.«映»", "right": "obs.«行»"}}
        bundle = ir.parse_prc_bundle({"declarations": [system, obs, law]})
        self.assertTrue(ir.compile_check_bundle(bundle).ok)
        binder = bundle.by_id["obs"]
        self.assertEqual((binder.id, binder.map_kind, binder.ast_kind), ("obs", "obs", "cmd:映"))
        goal = bundle.by_id["fields"].conclusion
        self.assertEqual(goal["op"], "eq")
        source = ("structure Fields where\n  «映» : Nat\n  «行» : Nat\n"
                  f"def {binder.id} : Fields := ⟨1, 1⟩\n"
                  f"theorem witness_thm : {goal['left']} = {goal['right']} := rfl")
        if should_skip_live_lean():
            self.skipTest("EXACT_LEAN=0: Lean .olean unavailable for live Lean witness check")
        receipt = verify_lean_witness_source(source, expected_signature="obs.«映» = obs.«行»")
        self.assertTrue(receipt["verified"], receipt)

    def test_duplicate_symbol_in_one_scope(self):
        bindings = [["π", "first"], ["π", "second"]]
        source = {"declarations": [{"kind": "sys", "id": "S", "bindings": bindings}]}
        try:
            verdict = ir.compile_check_bundle(ir.parse_prc_bundle(source)).verdict
        except ir.PrcCompileError as error:
            verdict = error.code
        self.assertEqual(verdict, "COMPILE_ERROR:SCOPE_COLLISION")

    def test_union_before_reduction(self):
        offers = [{"kind": "offer", "id": v} for v in ("Va", "Vb")]
        parts = [{"kind": "claim", "id": q, "stratum": "S2@V", "V_set": [v], "imports": [v]}
                 for q, v in (("left", "Va"), ("right", "Vb"))]
        export = {"kind": "claim", "id": "both", "stratum": "S2@V", "reexports": ["left", "right"],
                  "V_set": ["Va", "Vb"], "conclusion": {"op": "bool", "value": True}}
        self.assertTrue(check(*offers, *parts, export).ok)
        result = check(*offers, *parts, {**export, "V_set": ["Va"]})
        self.assertEqual(result.verdict, "COMPILE_ERROR:TAINT_ERASURE")
        self.assertEqual(result.v_set_map["both"], ("Va", "Vb"))

    def test_erased_commitments(self):
        for name, inherited in (("G14.b_taint_drop", ("V",)), ("G14.c_alias_erasure", ("V",)),
                                ("G14.d_multi_v_drop", ("V1", "V2"))):
            with self.subTest(name=name):
                result = ir.compile_check_bundle(load_golden_bundle(name))
                self.assertEqual(result.verdict, "COMPILE_ERROR:TAINT_ERASURE")
                self.assertEqual(result.v_set_map["export"], inherited)

    def test_offer_requires_absence_of_anchor_key(self):
        offer = {"kind": "offer", "id": "V"}
        self.assertTrue(check(offer).ok)
        for anchors in ([], ["anchor"]):
            with self.subTest(anchors=anchors):
                self.assertEqual(check({**offer, "lean_anchors": anchors}).verdict,
                                 "REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN")

    def test_reading_requires_delta_and_cannot_enter_laws_or_claims(self):
        reading = {"kind": "reading", "id": "r", "src_span": "line 7"}
        self.assertEqual(check(reading).verdict, "REJECTED_TAMPER:MISSING_DELTA_PREMISE")
        for via in ("sys", "map"):
            for target in ("law", "claim"):
                with self.subTest(via=via, target=target):
                    result = check({**reading, "delta_premise": ["p"]},
                                   {"kind": via, "id": "bridge", "imports": ["r"]},
                                   {"kind": target, "id": "end", "imports": ["bridge"]})
                    self.assertEqual(result.verdict, "COMPILE_ERROR:READ_IMPORT")
                    self.assertEqual(result.diagnostics[0]["decl_id"], "end")

    def test_reading_lock_uses_source_span(self):
        base = {"kind": "reading", "src_span": "line 7", "delta_premise": ["p"]}
        a = {**base, "id": "original", "reading_role": "orthodox", "target_claim_id": "a"}
        b = {**base, "id": "renamed", "reading_role": "rival", "target_claim_id": "b"}
        for span, second, expected in (("line 7", "REFUTED", "CONTESTED_READING"),
                                       ("line 7", "WITNESS_FOUND", "UNCONTESTED_READING"),
                                       ("line 8", "REFUTED", "UNCONTESTED_READING")):
            with self.subTest(span=span, second=second):
                bundle = ir.parse_prc_bundle({"declarations": [a, {**b, "src_span": span}]})
                result = ir.evaluate_reading_lock(bundle, sub_verdicts={"a": "WITNESS_FOUND", "b": second})
                self.assertEqual(result["verdict"], expected)
                if result["conflicts"]:
                    conflict, = result["conflicts"]
                    self.assertEqual(conflict["src_span"], "line 7")
                    self.assertCountEqual(conflict["reading_ids"], ["original", "renamed"])

    def test_law_stratum_and_s1_import_discipline(self):
        offer = {"kind": "offer", "id": "V"}
        claim_s2 = {"kind": "claim", "id": "Q_emp", "stratum": "S2"}
        claim_s2v = {"kind": "claim", "id": "Q_v", "stratum": "S2@V", "V_set": ["V"], "imports": ["V"]}
        monitor_s2 = {"kind": "run_monitor", "id": "m", "stratum": "S2"}
        sys_s1 = {"kind": "sys", "id": "S1_sys", "stratum": "S1"}
        map_s1 = {"kind": "map", "id": "obs_s1", "stratum": "S1", "map_kind": "obs", "source": "S1_sys", "mapping": [0, 1]}
        law_s1 = {"kind": "law", "id": "L0", "stratum": "S1/0ax"}

        # Valid [S1] imports pass
        self.assertTrue(check(sys_s1, map_s1, law_s1, {"kind": "law", "id": "L_ok", "stratum": "S1", "imports": ["S1_sys", "obs_s1", "L0"]}).ok)

        # LawDecl cannot carry non-S1 or unknown strata (including S2@V bypass)
        for bad_stratum in ("S2", "S2@V", "S3", "U", "S1_fake", "unknown"):
            with self.subTest(bad_stratum=bad_stratum):
                res = check(offer, {"kind": "law", "id": "L_bad", "stratum": bad_stratum, "imports": ["V"]})
                self.assertFalse(res.ok)
                self.assertEqual(res.exit_code, 4)
                self.assertTrue(res.verdict.startswith("COMPILE_ERROR:"), res)

        # [S1] LawDecl cannot import [S2], [S2@V], [S3], or [U] directly or transitively
        for dep in (claim_s2, claim_s2v, monitor_s2, offer):
            with self.subTest(dep=dep["id"]):
                decls = [dep] if dep is offer else [offer, dep]
                res = check(*decls, {"kind": "law", "id": "L_imp", "stratum": "S1/0ax", "imports": [dep["id"]]})
                self.assertFalse(res.ok)
                self.assertEqual(res.exit_code, 4)
                self.assertTrue(res.verdict.startswith("COMPILE_ERROR:"), res)

        # Transitive [S2] import via [S1] sys is blocked
        bridge = {"kind": "sys", "id": "Bridge", "stratum": "S1", "imports": ["Q_emp"]}
        trans = check(claim_s2, bridge, {"kind": "law", "id": "L_trans", "stratum": "S1/0ax", "imports": ["Bridge"]})
        self.assertFalse(trans.ok)
        self.assertEqual(trans.exit_code, 4)

    def test_bare_yi_rejected_and_qualified_names_kept(self):
        for prim, ok in (("义", False), ("道", False), ("善", False), ("仁", False), ("«义»", True), ("«见道».«道»", True)):
            with self.subTest(prim=prim):
                res = check({"kind": "law", "id": "L", "stratum": "S1/0ax", "unqualified_primitives": [prim]})
                self.assertIs(res.ok, ok, res)
                if not ok:
                    self.assertEqual((res.verdict, res.exit_code), ("COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN", 4))

    def test_compile_check_bundle_enforces_live_predicates_homograph(self):
        sys = {"kind": "sys", "id": "S", "predicates": {"L": [True, False]}}
        bad_law = {"kind": "law", "id": "thm", "stratum": "S1/0ax", "premises": [{"op": "同", "arg": "L"}], "conclusion": {"op": "bool", "value": True}}
        res = check(sys, bad_law)
        self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY", 4))

        nested_claim = {
            "kind": "claim",
            "id": "c",
            "stratum": "S2",
            "conclusion": {"op": "iff", "left": {"op": "同", "arg": "L"}, "right": {"op": "bool", "value": True}},
        }
        res_claim = check(sys, nested_claim)
        self.assertEqual((res_claim.ok, res_claim.verdict, res_claim.exit_code), (False, "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY", 4))

        ok_law = {"kind": "law", "id": "thm", "stratum": "S1/0ax", "premises": [{"op": "同", "arg": "L", "migrated_from_id": "JD1"}], "conclusion": {"op": "bool", "value": True}}
        self.assertTrue(check(sys, ok_law).ok)

    def test_channel_scope_collision_on_law_and_claim(self):
        for kind in ("law", "claim"):
            with self.subTest(kind=kind):
                with self.assertRaises(ir.PrcCompileError) as raised:
                    ir.parse_prc_bundle({"declarations": [{"kind": kind, "id": "X", "bindings": [["π", "policy1"], ["π", "proj2"]]}]})
                self.assertEqual((raised.exception.code, raised.exception.to_dict()["exit_code"]), ("COMPILE_ERROR:SCOPE_COLLISION", 4))

        with self.assertRaises(ir.PrcCompileError) as raised_cross:
            ir.parse_prc_bundle({"declarations": [{"kind": "law", "id": "X", "params": {"π": "policy1"}, "bindings": [["π", "proj2"]]}]})
        self.assertEqual(raised_cross.exception.code, "COMPILE_ERROR:SCOPE_COLLISION")

    def test_to_exact_int_rejects_json_decimal_2_0(self):
        parsed = ir.loads_exact_json('{"n": 2.0, "ok": 2}')
        self.assertEqual(ir.to_exact_int(parsed["ok"], "ok"), 2)
        with self.assertRaises(ValueError):
            ir.to_exact_int(parsed["n"], "n")
        with self.assertRaises(ValueError):
            ir.to_exact_int(Fraction(2, 1), "n")
        with self.assertRaises(ValueError):
            ir.parse_prc_bundle('{"declarations": [{"kind": "run_monitor", "id": "m", "horizon_T": 2.0}]}')

    def test_map_source_target_and_claim_obs_monitor_refs(self):
        reading = {"kind": "reading", "id": "Read_U", "src_span": "line 9", "delta_premise": ["d"]}
        offer = {"kind": "offer", "id": "V_s3", "stratum": "S3"}
        sys_s1 = {"kind": "sys", "id": "S"}

        # Law -> Map(source/target=Read_U) -> Reading(U) => COMPILE_ERROR:READ_IMPORT
        for src, tgt in (("Read_U", "Obs"), ("S", "Read_U")):
            with self.subTest(src=src, tgt=tgt):
                res = check(
                    reading,
                    sys_s1,
                    {"kind": "map", "id": "M_map", "map_kind": "obs", "source": src, "target": tgt},
                    {"kind": "law", "id": "L_top", "stratum": "S1/0ax", "imports": ["M_map"]},
                )
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:READ_IMPORT", 4), res)

        # Law -> Map(source=V_s3) -> Offer(S3) => COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN + TAINT_ERASURE
        res_s3 = check(
            offer,
            {"kind": "map", "id": "M_map", "map_kind": "obs", "source": "V_s3", "target": "Obs"},
            {"kind": "law", "id": "L_top", "stratum": "S1/0ax", "imports": ["M_map"]},
        )
        self.assertEqual((res_s3.ok, res_s3.verdict, res_s3.exit_code), (False, "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN", 4), res_s3)
        self.assertIn("COMPILE_ERROR:TAINT_ERASURE", {d["code"] for d in res_s3.diagnostics})

        # Claim(obs_map_id/monitor_id) -> Reading(U) => COMPILE_ERROR:READ_IMPORT
        res_claim_map_u = check(
            reading,
            {"kind": "map", "id": "M", "map_kind": "obs", "source": "S", "target": "Obs", "imports": ["Read_U"]},
            {"kind": "claim", "id": "C", "stratum": "S2", "obs_map_id": "M"},
        )
        self.assertEqual((res_claim_map_u.ok, res_claim_map_u.verdict, res_claim_map_u.exit_code),
                         (False, "COMPILE_ERROR:READ_IMPORT", 4), res_claim_map_u)

        res_claim_mon_u = check(
            reading,
            {"kind": "run_monitor", "id": "mon", "imports": ["Read_U"]},
            {"kind": "claim", "id": "C", "stratum": "S2", "monitor_id": "mon"},
        )
        self.assertEqual((res_claim_mon_u.ok, res_claim_mon_u.verdict, res_claim_mon_u.exit_code),
                         (False, "COMPILE_ERROR:READ_IMPORT", 4), res_claim_mon_u)

        # Claim(S2, obs_map_id/monitor_id) -> Offer(S3) propagates taint and rejects drop
        res_claim_map_v = check(
            offer,
            {"kind": "map", "id": "M", "map_kind": "obs", "source": "S", "target": "Obs", "imports": ["V_s3"]},
            {"kind": "claim", "id": "C", "stratum": "S2", "obs_map_id": "M"},
        )
        self.assertEqual((res_claim_map_v.ok, res_claim_map_v.verdict, res_claim_map_v.exit_code),
                         (False, "COMPILE_ERROR:TAINT_ERASURE", 4), res_claim_map_v)
        self.assertEqual(res_claim_map_v.v_set_map["C"], ("V_s3",))

        res_claim_mon_v = check(
            offer,
            {"kind": "run_monitor", "id": "mon", "imports": ["V_s3"]},
            {"kind": "claim", "id": "C", "stratum": "S2", "monitor_id": "mon"},
        )
        self.assertEqual((res_claim_mon_v.ok, res_claim_mon_v.verdict, res_claim_mon_v.exit_code),
                         (False, "COMPILE_ERROR:TAINT_ERASURE", 4), res_claim_mon_v)
        self.assertEqual(res_claim_mon_v.v_set_map["C"], ("V_s3",))

        # Valid [S2@V] claim with S1 obs_map_id and S2 monitor_id passes cleanly
        ok_claim = check(
            offer,
            sys_s1,
            {"kind": "map", "id": "M", "map_kind": "obs", "source": "S", "target": "Obs"},
            {"kind": "run_monitor", "id": "mon", "system_id": "S", "obs_map_id": "M"},
            {"kind": "claim", "id": "C", "stratum": "S2@V", "V_set": ["V_s3"], "imports": ["V_s3"], "obs_map_id": "M", "monitor_id": "mon"},
        )
        self.assertTrue(ok_claim.ok, ok_claim)

    def test_offer_reading_and_s1_container_strata_and_imports(self):
        for bad in ("S1", "S1/0ax", "S2", "S2@V", "U"):
            with self.subTest(offer_bad=bad):
                res_offer = ir.compile_check_bundle(
                    ir.parse_prc_bundle({"stage": "schema_check", "declarations": [{"kind": "offer", "id": "V", "stratum": bad}]})
                )
                self.assertEqual((res_offer.ok, res_offer.verdict, res_offer.exit_code),
                                 (False, "COMPILE_ERROR:STRATUM_MISMATCH", 4), res_offer)

        for bad in ("S1", "S1/0ax", "S2", "S2@V", "S3"):
            with self.subTest(reading_bad=bad):
                res_reading = check({"kind": "reading", "id": "R1", "stratum": bad, "src_span": "line 1", "delta_premise": ["d"]})
                self.assertEqual((res_reading.ok, res_reading.verdict, res_reading.exit_code),
                                 (False, "COMPILE_ERROR:STRATUM_MISMATCH", 4), res_reading)

        for kind, extra in (("sys", {}), ("pair", {"left_sys": "S1", "right_sys": "S2"}), ("map", {"map_kind": "obs"})):
            with self.subTest(s1_kind=kind):
                res_stratum = check({"kind": kind, "id": "X", "stratum": "S2", **extra})
                self.assertEqual((res_stratum.ok, res_stratum.verdict, res_stratum.exit_code),
                                 (False, "COMPILE_ERROR:STRATUM_MISMATCH", 4), res_stratum)

        reading = {"kind": "reading", "id": "R1", "src_span": "line 1", "delta_premise": ["d"]}
        offer = {"kind": "offer", "id": "V"}
        claim = {"kind": "claim", "id": "Q", "stratum": "S2"}
        sys_ok = {"kind": "sys", "id": "S_ok"}

        # Direct [S1] container imports without LawDecl
        for decl, expected_verdict in (
            ({"kind": "sys", "id": "S_bad", "imports": ["R1"]}, "COMPILE_ERROR:READ_IMPORT"),
            ({"kind": "sys", "id": "S_bad", "imports": ["V"]}, "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN"),
            ({"kind": "sys", "id": "S_bad", "imports": ["Q"]}, "COMPILE_ERROR:STRATUM_MISMATCH"),
            ({"kind": "pair", "id": "P_bad", "left_sys": "R1", "right_sys": "S_ok"}, "COMPILE_ERROR:READ_IMPORT"),
            ({"kind": "map", "id": "M_bad", "map_kind": "obs", "source": "R1", "target": "Obs"}, "COMPILE_ERROR:READ_IMPORT"),
        ):
            with self.subTest(decl=decl["id"], expected=expected_verdict):
                res = check(reading, offer, claim, sys_ok, decl)
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, expected_verdict, 4), res)

    def test_run_monitor_stratum_and_standalone_taint(self):
        offer = {"kind": "offer", "id": "V_s3", "stratum": "S3"}
        sys_s1 = {"kind": "sys", "id": "S_ok"}
        obs_s1 = {"kind": "map", "id": "M_ok", "map_kind": "obs", "source": "S_ok", "mapping": [0, 1]}
        obs_tainted = {"kind": "map", "id": "M_v", "map_kind": "obs", "source": "S_ok", "mapping": [0, 1], "imports": ["V_s3"]}

        for bad_stratum in ("S1", "S1/0ax", "S3", "U"):
            with self.subTest(bad_stratum=bad_stratum):
                res = check({"kind": "run_monitor", "id": "mon", "stratum": bad_stratum})
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:STRATUM_MISMATCH", 4), res)

        # Standalone [S2] run_monitor importing [S3] directly or via obs_map_id -> COMPILE_ERROR:TAINT_ERASURE
        res_direct = check(offer, {"kind": "run_monitor", "id": "mon", "stratum": "S2", "imports": ["V_s3"]})
        self.assertEqual((res_direct.ok, res_direct.verdict, res_direct.exit_code), (False, "COMPILE_ERROR:TAINT_ERASURE", 4), res_direct)
        self.assertEqual(res_direct.v_set_map["mon"], ("V_s3",))

        res_via_map = check(offer, sys_s1, obs_tainted, {"kind": "run_monitor", "id": "mon", "stratum": "S2", "obs_map_id": "M_v"})
        self.assertEqual((res_via_map.ok, res_via_map.verdict, res_via_map.exit_code), (False, "COMPILE_ERROR:TAINT_ERASURE", 4), res_via_map)
        self.assertEqual(res_via_map.v_set_map["mon"], ("V_s3",))

        # S2@V with empty V_set or S2 with non-empty V_set -> TAINT_ERASURE
        self.assertEqual(check({"kind": "run_monitor", "id": "mon", "stratum": "S2@V", "V_set": []}).verdict, "COMPILE_ERROR:TAINT_ERASURE")
        self.assertEqual(check(offer, {"kind": "run_monitor", "id": "mon", "stratum": "S2", "V_set": ["V_s3"]}).verdict, "COMPILE_ERROR:TAINT_ERASURE")

        # Standalone [S2@V] retaining V_set passes cleanly
        ok_mon = check(offer, sys_s1, obs_s1, {"kind": "run_monitor", "id": "mon", "stratum": "S2@V", "V_set": ["V_s3"], "imports": ["V_s3"], "system_id": "S_ok", "obs_map_id": "M_ok"})
        self.assertTrue(ok_mon.ok, ok_mon)
        self.assertEqual(ok_mon.v_set_map["mon"], ("V_s3",))

    def test_target_a_verdict_exit_codes(self):
        self.assertEqual(ir.verdict_exit_code(ir.VERDICT_PROVED), 0)
        self.assertEqual(ir.verdict_exit_code(ir.VERDICT_OBLIGATION_EMITTED), 0)
        self.assertEqual(ir.verdict_exit_code(ir.COMPILE_ERR_MISSING_PREMISE), 4)
        self.assertEqual(ir.verdict_exit_code(ir.COMPILE_ERR_OBS_DOMAIN_MISMATCH), 4)
        self.assertEqual(ir.verdict_exit_code(ir.TAMPER_FORGED_CERTIFICATION), 4)
        self.assertNotIn("VALID", ir.EXIT_CODES_ZERO)

    def test_b1_pair_proofs_and_scale_ambiguity(self):
        # Explicit scale_sort: null does not raise ValueError (exit 2); compiles to SCALE_AMBIGUITY (exit 4)
        null_bundle = ir.parse_prc_bundle({"declarations": [{"kind": "sys", "id": "S", "scale_sort": None}]})
        self.assertIsNone(null_bundle.by_id["S"].scale_sort)
        self.assertFalse(null_bundle.by_id["S"].scale_sort_explicit)
        null_res = ir.compile_check_bundle(null_bundle)
        self.assertEqual((null_res.ok, null_res.verdict, null_res.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4))

        # Bogus non-empty string scale_sort still raises ValueError (INVALID_INPUT)
        with self.assertRaises(ValueError):
            ir.parse_prc_bundle({"declarations": [{"kind": "sys", "id": "S", "scale_sort": "bogusScale"}]})

        # Minimal mock SysDecl without scale_sort and without scale ops remains valid
        minimal_bundle = ir.parse_prc_bundle({"declarations": [{"kind": "sys", "id": "S"}]})
        self.assertFalse(minimal_bundle.by_id["S"].scale_sort_explicit)
        self.assertTrue(ir.compile_check_bundle(minimal_bundle).ok)

        # SysDecl omitting scale_sort with unmarked scale ops, extra_scales, or >1 explicit bundle scale fails
        for op in ("<=", "≤", "le", "+", "add", "0", "zero"):
            with self.subTest(op=op):
                res = check({"kind": "sys", "id": "S", "ops": [{"op": op, "left": 0, "right": 1}]})
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4))

        res_extra = check({"kind": "sys", "id": "S", "extra_scales": ["natEqScale"]})
        self.assertEqual((res_extra.ok, res_extra.verdict, res_extra.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4))

        res_multi = check(
            {"kind": "sys", "id": "S_omitted"},
            {"kind": "sys", "id": "S1", "scale_sort": "natOrderedScale"},
            {"kind": "sys", "id": "S2", "scale_sort": "natEqScale"},
        )
        self.assertEqual((res_multi.ok, res_multi.verdict, res_multi.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4))

        # PairDecl missing scale_sort, null scale_sort, mismatched components, or missing hI/hRC
        s_ord = {"kind": "sys", "id": "D1", "scale_sort": "natOrderedScale"}
        s_ord2 = {"kind": "sys", "id": "D2", "scale_sort": "natOrderedScale"}
        s_eq = {"kind": "sys", "id": "D_eq", "scale_sort": "natEqScale"}
        valid_proofs = {"interchange_proof": "natOrderedScale_interchange", "right_cancellative_proof": "natOrderedScale_rightCancellative"}

        for bad_pair, expected_verdict in (
            ({"kind": "pair", "id": "P", "left_sys": "D1", "right_sys": "D2", **valid_proofs}, "COMPILE_ERROR:SCALE_AMBIGUITY"),
            ({"kind": "pair", "id": "P", "left_sys": "D1", "right_sys": "D2", "scale_sort": None, **valid_proofs}, "COMPILE_ERROR:SCALE_AMBIGUITY"),
            ({"kind": "pair", "id": "P", "left_sys": "D1", "right_sys": "D_eq", "scale_sort": "natOrderedScale", **valid_proofs}, "COMPILE_ERROR:SCALE_AMBIGUITY"),
            ({"kind": "pair", "id": "P", "left_sys": "D1", "right_sys": "D2", "scale_sort": "natEqScale", **valid_proofs}, "COMPILE_ERROR:SCALE_AMBIGUITY"),
            ({"kind": "pair", "id": "P", "left_sys": "Missing1", "right_sys": "D2", "scale_sort": "natOrderedScale", **valid_proofs}, "COMPILE_ERROR:MISSING_PREMISE"),
            ({"kind": "pair", "id": "P", "left_sys": "D1", "right_sys": "D2", "scale_sort": "natOrderedScale", "right_cancellative_proof": "hRC"}, "COMPILE_ERROR:MISSING_PREMISE"),
            ({"kind": "pair", "id": "P", "left_sys": "D1", "right_sys": "D2", "scale_sort": "natOrderedScale", "interchange_proof": "hI"}, "COMPILE_ERROR:MISSING_PREMISE"),
            ({"kind": "pair", "id": "P", "left_sys": "D1", "right_sys": "D2", "scale_sort": "natOrderedScale", "interchange_proof": " ", "right_cancellative_proof": "hRC"}, "COMPILE_ERROR:MISSING_PREMISE"),
        ):
            with self.subTest(bad_pair=bad_pair, expected_verdict=expected_verdict):
                res = check(s_ord, s_ord2, s_eq, bad_pair)
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, expected_verdict, 4), res)

        # Nested unmarked scale operator inside SysDecl.ops is caught in compile_check_bundle
        nested_sys = check(
            {"kind": "sys", "id": "S", "scale_sort": "natOrderedScale", "extra_scales": ["natEqScale"],
             "ops": [{"op": "not", "arg": {"op": "le", "left": 0, "right": 1}}]}
        )
        self.assertEqual((nested_sys.ok, nested_sys.verdict, nested_sys.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4))

        # PairDecl promoting matching natOrderedScale components to exactRational with hI/hRC passes
        promo = check(s_ord, s_ord2, {"kind": "pair", "id": "P_rat", "left_sys": "D1", "right_sys": "D2", "scale_sort": "exactRational", **valid_proofs})
        self.assertTrue(promo.ok, promo)

    def test_b2_obs_map_domain_and_attached_to(self):
        sys_fin3 = {"kind": "sys", "id": "S3", "carrier": {"kind": "Fin", "n": 3}, "scale_sort": "natOrderedScale"}
        sys_fin3_str = {"kind": "sys", "id": "S3_str", "carrier": {"kind": "Fin", "n": "3"}, "scale_sort": "natOrderedScale"}
        sys_other = {"kind": "sys", "id": "S_other", "carrier": {"kind": "Fin", "n": 3}, "scale_sort": "natOrderedScale"}

        self.assertTrue(check(sys_fin3, {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3", "attached_to": "S3", "mapping": [0, 1, 2]}).ok)
        self.assertTrue(check(sys_fin3, {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3", "mapping": {"0": "a", "1": "b", "2": "c"}}).ok)

        for bad_map in (
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3", "attached_to": "S_other", "mapping": [0, 1, 2]},
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3", "mapping": [0, 1]},
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3", "mapping": [0, 1, 2, 3]},
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3_str", "mapping": [0, 1]},
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3", "mapping": {"0": "a", "1": "b"}},
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3", "mapping": {"0": "a", "1": "b", "9": "c"}},
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S3", "mapping": {"00": "a", "1": "b", "2": "c"}},
        ):
            with self.subTest(bad_map=bad_map):
                res = check(sys_fin3, sys_fin3_str, sys_other, bad_map)
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:OBS_DOMAIN_MISMATCH", 4), res)

    def test_b5_law_v_set_and_expr_evaluation(self):
        offer = {"kind": "offer", "id": "V2", "stratum": "S3"}
        # LawDecl with its own V_set at [S1] triggers TAINT_ERASURE and propagates downstream
        law_tainted = {"kind": "law", "id": "L_bad", "stratum": "S1/0ax", "V_set": ["V2"]}
        res_law = check(offer, law_tainted)
        self.assertEqual((res_law.ok, res_law.verdict, res_law.exit_code), (False, "COMPILE_ERROR:TAINT_ERASURE", 4), res_law)
        self.assertEqual(res_law.v_set_map["L_bad"], ("V2",))

        res_downstream = check(offer, law_tainted, {"kind": "claim", "id": "C", "stratum": "S2", "imports": ["L_bad"]})
        self.assertEqual((res_downstream.ok, res_downstream.verdict, res_downstream.exit_code), (False, "COMPILE_ERROR:TAINT_ERASURE", 4))
        self.assertEqual(res_downstream.v_set_map["C"], ("V2",))

        # LawDecl.raw["expr"] structured and string evaluation
        sys_two = {"kind": "sys", "id": "S", "scale_sort": "natOrderedScale", "extra_scales": ["natEqScale"], "predicates": {"L": [True, False]}}
        self.assertEqual(
            check(sys_two, {"kind": "law", "id": "L_unmarked", "stratum": "S1/0ax", "expr": {"op": "<=", "left": 0, "right": 1}}).verdict,
            "COMPILE_ERROR:SCALE_AMBIGUITY",
        )
        self.assertTrue(
            check(sys_two, {"kind": "law", "id": "L_marked", "stratum": "S1/0ax", "expr": {"op": "<=", "left": 0, "right": 1, "scale_sort": "natOrderedScale"}}).ok
        )
        self.assertTrue(
            check(sys_two, {"kind": "law", "id": "L_zero", "stratum": "S1/0ax", "expr": "零[natOrderedScale] ≤[natOrderedScale] 1"}).ok
        )
        # Standalone annotated scale expression with literal 0 passes without requiring a SysDecl
        self.assertTrue(
            check({"kind": "law", "id": "L_eq", "stratum": "S1/0ax", "expr": "0 ≤[natEqScale] 1"}).ok
        )
        self.assertTrue(
            check({"kind": "law", "id": "L_lt", "stratum": "S1/0ax", "expr": "1 <[natEqScale] 1"}).ok
        )
        # Canonical `界同[L]` passes even when L is a live predicate; `同[L]` is rejected
        self.assertTrue(
            check(sys_two, {"kind": "law", "id": "L_ctx", "stratum": "S1/0ax", "expr": "界同[L] s t"}).ok
        )
        self.assertEqual(
            check(sys_two, {"kind": "law", "id": "L_homo", "stratum": "S1/0ax", "expr": "同[L] s t"}).verdict,
            "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY",
        )
        # Incomplete scale expression is rejected as OPERATOR_PRECEDENCE
        self.assertEqual(
            check(sys_two, {"kind": "law", "id": "L_incomplete", "stratum": "S1/0ax", "expr": "1 ≤"}).verdict,
            "COMPILE_ERROR:OPERATOR_PRECEDENCE",
        )
        self.assertEqual(
            check(sys_two, {"kind": "law", "id": "L_bare", "stratum": "S1/0ax", "expr": "0 ≤ 1"}).verdict,
            "COMPILE_ERROR:SCALE_AMBIGUITY",
        )
        self.assertTrue(
            check({"kind": "law", "id": "L", "stratum": "S1/0ax", "expr": "前[False] ⊩ True ↔ False", "expected_bool": True}).ok
        )
        for bad_expected in (
            {"kind": "law", "id": "L", "stratum": "S1/0ax", "expr": "前[False] ⊩ True ↔ False", "expected_bool": False},
            {"kind": "law", "id": "L", "stratum": "S1/0ax", "expr": False, "expected_bool": True},
            {"kind": "law", "id": "L", "stratum": "S1/0ax", "expr": {"op": "bool", "value": False}, "expected_bool": True},
            {"kind": "law", "id": "L", "stratum": "S1/0ax", "expr": "0 ≤[natEqScale] 1", "expected_bool": True},
            {"kind": "law", "id": "L", "stratum": "S1/0ax", "expr": "前[False] ⊩ ("},
        ):
            with self.subTest(bad_expected=bad_expected):
                res = check(bad_expected)
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:OPERATOR_PRECEDENCE", 4), res)

    def test_unicode_ge_prefix_ops_and_query_scale_ambiguity(self):
        # LawDecl.raw["expr"] supports Unicode `≥` and bracketed prefix scale ops
        for expr, expected_bool in (
            ("1 ≥[natOrderedScale] 0", True),
            ("1 ge[natOrderedScale] 0", True),
            ("0 le[natOrderedScale] 1", True),
            ("0 lt[natOrderedScale] 1", True),
            ("1 gt[natOrderedScale] 0", True),
            ("1 eq[natEqScale] 1", True),
            ("0 add[natOrderedScale] 1 <=[natOrderedScale] 1", True),
        ):
            with self.subTest(expr=expr):
                ok_res = check({"kind": "law", "id": "L_ok", "stratum": "S1/0ax", "expr": expr, "expected_bool": expected_bool})
                self.assertTrue(ok_res.ok, ok_res)
                bad_res = check({"kind": "law", "id": "L_bad", "stratum": "S1/0ax", "expr": expr, "expected_bool": not expected_bool})
                self.assertEqual((bad_res.ok, bad_res.verdict, bad_res.exit_code), (False, "COMPILE_ERROR:OPERATOR_PRECEDENCE", 4), bad_res)

        sys_two = {"kind": "sys", "id": "S", "scale_sort": "natOrderedScale", "extra_scales": ["natEqScale"]}
        for decls in (
            ({"kind": "law", "id": "L_ge_bare", "stratum": "S1/0ax", "expr": "0 ≥ 1"},),
            (sys_two, {"kind": "law", "id": "L_ge_bare", "stratum": "S1/0ax", "expr": "0 ≥ 1"}),
        ):
            with self.subTest(decls=decls):
                res = check(*decls)
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4), res)

        # Unmarked query.expr and query.conclusion must fail compile_check_bundle under empty, mixed, or unannotated-system scales
        sys_ord = {"kind": "sys", "id": "S_ord", "scale_sort": "natOrderedScale"}
        sys_eq = {"kind": "sys", "id": "S_eq", "scale_sort": "natEqScale"}
        sys_unann = {"kind": "sys", "id": "S_unann"}
        ambiguous_queries = (
            ([], {"expr": "0 ≤ 1"}),
            ([], {"expr": "0 ≥ 1"}),
            ([], {"expr": {"op": "<=", "left": 0, "right": 1}}),
            ([], {"conclusion": "0 ≤ 1"}),
            ([], {"conclusion": {"op": "le", "left": 0, "right": 1}}),
            ([sys_ord, sys_eq], {"expr": "0 ≤ 1"}),
            ([sys_ord, sys_eq], {"conclusion": "0 ≥ 1"}),
            ([sys_ord, sys_unann], {"system_id": "S_unann", "expr": "0 ≤ 1"}),
            ([sys_unann], {"system_id": "S_unann", "expr": "0 ≤ 1"}),
        )
        for decls, query in ambiguous_queries:
            with self.subTest(decls=decls, query=query):
                res = ir.compile_check_bundle(ir.parse_prc_bundle({"declarations": decls, "query": query}))
                self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4), res)

        # Annotated query.expr and single-explicit-scale unmarked query.expr pass cleanly
        for decls, query in (
            ([sys_ord, sys_eq], {"expr": "0 ≤[natEqScale] 1"}),
            ([], {"expr": "1 ≥[natOrderedScale] 0"}),
            ([sys_ord], {"system_id": "S_ord", "expr": "0 ≤ 1"}),
            ([sys_ord], {"conclusion": {"op": "<=", "left": 0, "right": 1}}),
        ):
            with self.subTest(valid_decls=decls, valid_query=query):
                res = ir.compile_check_bundle(ir.parse_prc_bundle({"declarations": decls, "query": query}))
                self.assertTrue(res.ok, res)
                self.assertEqual(res.exit_code, 0)

    def test_nested_string_in_dict_scale_ambiguity(self):
        sys_ord = {"kind": "sys", "id": "S_ord", "scale_sort": "natOrderedScale"}
        sys_rat = {"kind": "sys", "id": "S_rat", "scale_sort": "exactRational"}
        sys_eq = {"kind": "sys", "id": "S_eq", "scale_sort": "natEqScale"}
        sys_unann = {"kind": "sys", "id": "S_unann"}

        nested_not = {"op": "not", "arg": "0 ≤ 1"}
        nested_and = {"op": "and", "left": "0 ≤ 1", "right": "1 ≤ 2"}
        nested_args = {"op": "and", "args": ["0 ≤ 1", "1 ≤ 2"]}
        nested_pre = {"op": "pre_imp", "premises": ["0 ≤ 1"], "conclusion": "1 ≤ 2"}
        nested_wrap = {"expr": {"op": "not", "arg": "0 ≤ 1"}}

        for decl_set in ([], [sys_ord, sys_rat], [sys_ord, sys_eq], [sys_unann]):
            for expr_node in (nested_not, nested_and, nested_args, nested_pre, nested_wrap):
                for q_field in ("expr", "conclusion"):
                    with self.subTest(decls=len(decl_set), q_field=q_field, expr=expr_node):
                        res = ir.compile_check_bundle(
                            ir.parse_prc_bundle({"declarations": decl_set, "query": {q_field: expr_node}})
                        )
                        self.assertEqual(
                            (res.ok, res.verdict, res.exit_code),
                            (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4),
                            res,
                        )
                with self.subTest(decls=len(decl_set), law_expr=expr_node):
                    res_law = check(
                        *decl_set,
                        {"kind": "law", "id": "L_nested", "stratum": "S1/0ax", "expr": expr_node},
                    )
                    self.assertEqual(
                        (res_law.ok, res_law.verdict, res_law.exit_code),
                        (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4),
                        res_law,
                    )

        # LawDecl.conclusion and nested arithmetic string term inside comparison dict
        res_conc = check(
            sys_ord,
            sys_rat,
            {"kind": "law", "id": "L_conc", "stratum": "S1/0ax", "conclusion": nested_not},
        )
        self.assertEqual((res_conc.ok, res_conc.verdict, res_conc.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4), res_conc)

        res_term_ambig = check(
            sys_ord,
            sys_eq,
            {"kind": "law", "id": "L_term_bad", "stratum": "S1/0ax", "expr": {"op": "<=", "scale_sort": "natOrderedScale", "left": "0 + 1", "right": "2"}},
        )
        self.assertEqual((res_term_ambig.ok, res_term_ambig.verdict, res_term_ambig.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4), res_term_ambig)

        # Annotated nested string-in-dict expressions and single-explicit-scale bundles pass cleanly
        for decl_set, query in (
            ([sys_ord, sys_rat], {"expr": {"op": "not", "arg": "0 ≤[natEqScale] 1"}}),
            ([sys_ord, sys_rat], {"conclusion": {"op": "and", "left": "0 ≤[natOrderedScale] 1", "right": "1 ≤[exactRational] 2"}}),
            ([sys_ord], {"system_id": "S_ord", "expr": nested_not}),
            ([sys_ord], {"system_id": "S_ord", "conclusion": nested_and}),
        ):
            with self.subTest(valid_query=query):
                res = ir.compile_check_bundle(ir.parse_prc_bundle({"declarations": decl_set, "query": query}))
                self.assertTrue(res.ok, res)
                self.assertEqual(res.exit_code, 0)

        self.assertTrue(
            check(
                sys_ord,
                sys_rat,
                {"kind": "law", "id": "L_ok_not", "stratum": "S1/0ax", "expr": {"op": "not", "arg": "0 ≤[natOrderedScale] 1"}, "expected_bool": False},
            ).ok
        )
        self.assertEqual(
            check(
                sys_ord,
                sys_rat,
                {"kind": "law", "id": "L_bad_bool", "stratum": "S1/0ax", "expr": {"op": "not", "arg": "0 ≤[natOrderedScale] 1"}, "expected_bool": True},
            ).verdict,
            "COMPILE_ERROR:OPERATOR_PRECEDENCE",
        )
        self.assertTrue(
            check(
                sys_ord,
                sys_eq,
                {"kind": "law", "id": "L_term_ok", "stratum": "S1/0ax", "expr": {"op": "<=", "scale_sort": "natOrderedScale", "left": "0 +[natOrderedScale] 1", "right": "2"}},
            ).ok
        )

    def test_unmarked_lt_gt_ge_eq_dict_scale_ambiguity(self):
        sys_ord = {"kind": "sys", "id": "S_ord", "scale_sort": "natOrderedScale"}
        sys_rat = {"kind": "sys", "id": "S_rat", "scale_sort": "exactRational"}
        sys_unann = {"kind": "sys", "id": "S_unann"}

        for op in ("lt", "gt", "ge", "eq"):
            node = {"op": op, "left": 1, "right": 0}
            for decl_set in ([], [sys_ord, sys_rat], [sys_unann], [sys_ord, sys_unann]):
                for q_field in ("expr", "conclusion"):
                    with self.subTest(op=op, decls=len(decl_set), q_field=q_field):
                        res = ir.compile_check_bundle(
                            ir.parse_prc_bundle({"declarations": decl_set, "query": {q_field: node}})
                        )
                        self.assertEqual((res.ok, res.verdict, res.exit_code), (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4), res)

                with self.subTest(op=op, decls=len(decl_set), location="law_expr"):
                    res_law = check(
                        *decl_set,
                        {"kind": "law", "id": "L_unmarked_dict", "stratum": "S1/0ax", "expr": node},
                    )
                    self.assertEqual(
                        (res_law.ok, res_law.verdict, res_law.exit_code),
                        (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4),
                        res_law,
                    )

            with self.subTest(op=op, location="sys_ops_multi"):
                with self.assertRaises(ir.PrcCompileError) as raised_sys:
                    ir.parse_prc_bundle(
                        {"declarations": [{**sys_ord, "extra_scales": ["exactRational"], "ops": [node]}]}
                    )
                self.assertEqual(raised_sys.exception.code, "COMPILE_ERROR:SCALE_AMBIGUITY")

            with self.subTest(op=op, location="query_op_check_multi"):
                res_op_check = ir.compile_check_bundle(
                    ir.parse_prc_bundle({"declarations": [sys_ord, sys_rat], "query": {"op_check": node}})
                )
                self.assertEqual(
                    (res_op_check.ok, res_op_check.verdict, res_op_check.exit_code),
                    (False, "COMPILE_ERROR:SCALE_AMBIGUITY", 4),
                    res_op_check,
                )

            # Annotated or single-explicit-scale bundles pass cleanly
            ok_annotated = ir.compile_check_bundle(
                ir.parse_prc_bundle(
                    {
                        "declarations": [sys_ord, sys_rat],
                        "query": {"expr": {**node, "scale_sort": "natOrderedScale"}},
                    }
                )
            )
            self.assertTrue(ok_annotated.ok, ok_annotated)
            ok_single = ir.compile_check_bundle(
                ir.parse_prc_bundle({"declarations": [sys_ord], "query": {"expr": node}})
            )
            self.assertTrue(ok_single.ok, ok_single)

        # Preserve ParamIndep (`d`/`v` variables) and qualified-field `eq` without scale_sort
        param_indep_ok = ir.compile_check_bundle(
            ir.parse_prc_bundle(
                {
                    "stage": "refute",
                    "declarations": [
                        {"kind": "sys", "id": "D", "carrier": {"kind": "Fin", "n": 2}},
                        {"kind": "sys", "id": "V", "carrier": {"kind": "Fin", "n": 2}},
                        {
                            "kind": "law",
                            "id": "entailment",
                            "stratum": "S1/0ax",
                            "premises": [{"op": "ge", "left": "d", "right": 0}],
                            "conclusion": {"op": "eq", "left": "v", "right": 0},
                            "params": {"d": "D", "v": "V"},
                            "param_indep_cert": {"d": 1, "v": 0, "v0": 1},
                        },
                    ],
                    "query": {"kind": "param_indep", "law_id": "entailment", "theorem": "ParamIndep.cannot_entail"},
                }
            )
        )
        self.assertTrue(param_indep_ok.ok, param_indep_ok)
        self.assertTrue(ir.compile_check_bundle(load_golden_bundle("G05.b_cert")).ok)
        self.assertTrue(ir.compile_check_bundle(load_golden_bundle("G20.b_dv")).ok)

    def test_sibling_law_scale_does_not_pollute_selected_law_in_compile_check(self):
        bundle = ir.parse_prc_bundle(
            {
                "stage": "compile",
                "declarations": [
                    {"kind": "sys", "id": "parameters", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery"},
                    {
                        "kind": "law",
                        "id": "dv",
                        "stratum": "S1/Std3",
                        "premises": [{"op": "lt", "left": 0, "right": "θ"}],
                        "conclusion": {"op": "bool", "value": True},
                    },
                    {
                        "kind": "law",
                        "id": "bad",
                        "stratum": "S1/0ax",
                        "scale_sort": "natOrderedScale",
                        "conclusion": {"op": "le", "left": 1, "right": 0},
                    },
                ],
                "query": {"kind": "continuous_periphery", "system_id": "parameters", "law_id": "dv"},
            }
        )
        res = ir.compile_check_bundle(bundle)
        self.assertTrue(res.ok, res.diagnostics)
        self.assertEqual(res.exit_code, 0)

class TestIteration6IR(unittest.TestCase):
    def test_container_alias_dependencies_and_taint(self):
        reading = {"kind": "reading", "id": "r", "delta_premise": ["extra"], "src_span": "test"}
        for kind in ("sys", "pair", "map", "run_monitor"):
            for aliases in ({"let_aliases": [["a", "r.field", []]]},
                            {"aliases": {"a": {"op": "call", "name": "r"}}}):
                with self.subTest(kind=kind, aliases=aliases):
                    d = {"kind": kind, "id": "d", **aliases}
                    bundle = ir.parse_prc_bundle({"declarations": [reading, d]})
                    self.assertIn("r", ir._collect_alias_refs(bundle.by_id["d"], bundle.by_id))
                    self.assertIn(ir.COMPILE_ERR_READ_IMPORT,
                                  [x["code"] for x in ir.compile_check_bundle(bundle).diagnostics])
            tainted = {"kind": kind, "id": "d", "let_aliases": [["a", "True", ["V"]]]}
            self.assertIn(ir.COMPILE_ERR_TAINT_DROP, [x["code"] for x in check(tainted).diagnostics])

    def test_alias_reference_forms_and_lexical_shadowing(self):
        for value in ("r.field ∧ True", {"op": "ident", "name": "r"},
                      {"op": "field", "target": "r", "field": "v"},
                      {"op": "pair_compose", "left": "r", "right": "S"},
                      {"op": "domain_op", "indices": ["r"]}):
            with self.subTest(value=value):
                self.assertTrue(any(x == "r" or x.startswith("r.") for x in ir._alias_reference_names(value)))
        d = ir.parse_prc_bundle({"declarations": [{"kind": "sys", "id": "S", "params": {"r": "Prop"},
            "let_aliases": [["a", "r", []], ["b", "a", []]]}]}).by_id["S"]
        self.assertEqual(ir._collect_alias_refs(d), ())

    def test_raw_s1_primitives_all_containers_and_payloads(self):
        payloads = [{"aliases": {"x": "善 ∧ True"}}, {"let_aliases": [["x", "生生 ∧ True", []]]},
                    {"expr": {"op": "atom", "name": "仁"}}, {"params": {"x": "善 → Prop"}},
                    {"conclusion": {"op": "atom", "name": "善"}},
                    {"premises": [{"op": "atom", "name": "善"}]},
                    {"val_obj_decls": [{"id": "x", "expr": "善"}]}]
        for kind in ("law", "sys", "pair", "map"):
            for payload in payloads:
                with self.subTest(kind=kind, payload=payload):
                    self.assertIn(ir.COMPILE_ERR_SMUGGLE,
                                  [d["code"] for d in check({"kind": kind, "id": "d", **payload}).diagnostics])
        self.assertTrue(check({"kind": "sys", "id": "S", "enums": [".生生"]}).ok)
        self.assertTrue(check({"kind": "law", "id": "L", "aliases": {"a": "«见道».«道»", "b": "«义»"}}).ok)

    def test_claim_expr_and_qualified_scale_scope(self):
        systems = [{"kind": "sys", "id": name, "scale_sort": scale} for name, scale in
                   (("A", "natOrderedScale"), ("B", "natEqScale"))]
        for kind in ("law", "claim"):
            decl = {"kind": kind, "id": "t", "params": {"a": "A.State", "b": "B.State"},
                    "expr": "2 < 1"}
            self.assertIn(ir.COMPILE_ERR_SCALE_AMBIGUITY, [d["code"] for d in check(*systems, decl).diagnostics])
        scoped = {"kind": "law", "id": "t", "imports": ["A"], "expr": "2 < 1"}
        self.assertTrue(check(*systems, scoped).ok)
        self.assertIn(ir.COMPILE_ERR_HOMOGRAPH, [d["code"] for d in check(
            {"kind": "sys", "id": "S", "predicates": {"L": [True, False]}},
            {"kind": "claim", "id": "c", "expr": {"op": "同", "arg": "L"}}).diagnostics])


class TestIteration7IR(unittest.TestCase):
    def test_parameters_commitments_and_conflicts(self):
        for kind in ("sys", "pair", "map", "law", "claim", "run_monitor"):
            raw = {"kind": kind, "id": "t", "params": [["x", "Prop"], ["limit", 4]]}
            with self.subTest(kind=kind):
                self.assertEqual(ir._parse_decl(raw).params, {"x": "Prop", "limit": 4})
                for value in (["x"], [["x", "Prop"], ["x", "Prop"]]):
                    with self.assertRaises(ValueError):
                        ir._parse_decl({**raw, "params": value})
                with self.assertRaises(ir.PrcCompileError) as exc:
                    ir._parse_decl({**raw, "bindings": {"x": "Nat"}})
                self.assertEqual(exc.exception.code, ir.COMPILE_ERR_SCOPE_COLLISION)
                with self.assertRaises(ValueError):
                    ir._parse_decl({**raw, "V_set": [4]})
                for slots in ({"V_set": [" "]}, {"let_aliases": [["a", "True", [""]]]}):
                    self.assertIn(ir.COMPILE_ERR_TAINT_DROP, {d["code"] for d in check({**raw, **slots}).diagnostics})

    def test_semantic_slots_and_opaque_data(self):
        reading = {"kind": "reading", "id": "Read", "src_span": "source", "delta_premise": ["d"]}
        for key, val in (("params", [["x", "Read.State"]]), ("conclusion", {"op": "atom", "name": "Read"}),
                         ("expr", {"op": "forall", "var": "x", "var_types": {"x": "Read"}, "body": True}),
                         ("ir_slot_ext", {"nested": [{"opaque": "Read"}]})):
            with self.subTest(key=key):
                self.assertEqual(check(reading, {"kind": "law", "id": "L", key: val}).verdict,
                                 ir.COMPILE_ERR_READ_IMPORT)
        bound = {"kind": "law", "id": "L", "conclusion": {"kind": "FORALL", "var": "Read",
                 "body": {"op": "at", "state": "Read"}}}
        self.assertTrue(check(reading, bound).ok)
        for kind, field, val in (
            ("pair", "interchange_proof", "善"), ("pair", "right_cancellative_proof", "善"),
            ("map", "mapping", {"field": "善"}), ("map", "revocable_proof", "善"),
            ("sys", "clocks", {"x": "善"}), ("sys", "relations", {"善": []}),
            ("sys", "predicates", {"善": []}), ("sys", "bindings", {"x": "善"}),
            ("sys", "ops", [{"op": "通", "type": "善"}]), ("sys", "ops", [{"op": "gfp", "type": "善"}]),
            ("law", "premises", [{"op": "善"}]), ("law", "id", "善"),
        ):
            with self.subTest(kind=kind, field=field, val=val):
                self.assertEqual(check({"kind": kind, "id": "t", field: val}).verdict, ir.COMPILE_ERR_SMUGGLE)
        self.assertTrue(check({"kind": "sys", "id": "D", "enums": [".生生"]}).ok)
        for stratum, verdict in (("S2", ir.COMPILE_ERR_STRATUM), ("S2@V", ir.COMPILE_ERR_SMUGGLE),
                                 ("U", ir.COMPILE_ERR_STRATUM), (None, ir.COMPILE_ERR_STRATUM)):
            self.assertEqual(check({"kind": "law", "id": "L", "val_obj_decls": [
                {"id": "x", "stratum": stratum, "table": ["善"]}]}).verdict, verdict)
        self.assertTrue(check({"kind": "law", "id": "L", "val_obj_decls": [{"table": ["善"]}]}).ok)

    def test_revocable_proof_resolution(self):
        read = {"kind": "reading", "id": "Read", "src_span": "source", "delta_premise": ["d"]}
        offer = {"kind": "offer", "id": "善"}
        for name, verdict in (("Read", ir.COMPILE_ERR_READ_IMPORT), ("善", ir.COMPILE_ERR_SMUGGLE),
                              ("stray", ir.COMPILE_ERR_REVOCABLE), ("pf", ir.VERDICT_PASSED_TYPECHECK),
                              ("hRev", ir.VERDICT_PASSED_TYPECHECK), ("lemmaA", ir.VERDICT_PASSED_TYPECHECK)):
            with self.subTest(name=name):
                handoff = {"kind": "map", "id": "H", "map_kind": "handoff",
                           "revocable_proof": f"revocable[P,Q,s,c] by {name}"}
                self.assertEqual(check(read, offer, {"kind": "law", "id": "lemmaA"}, handoff).verdict, verdict)
        self.assertTrue(ir.is_revocable_evidence("hRev"))
        self.assertFalse(ir.is_revocable_evidence("hRev", {"hRev": "Nat"}))

    def test_scale_scope_context_and_overlay(self):
        systems = [{"kind": "sys", "id": k, "scale_sort": scale} for k, scale in
                   (("A", "natOrderedScale"), ("B", "natEqScale"))]
        cmp = {"op": "lt", "left": 1, "right": 2}
        pair = {"kind": "pair", "id": "P", "left_sys": "A", "right_sys": "A", "scale_sort": "natOrderedScale",
                "interchange_proof": "hI", "right_cancellative_proof": "hRC", "allowed": cmp}
        self.assertTrue(check(*systems, pair).ok)
        for key, value in (("mapping", cmp), ("expr", "1 < 2"), ("let_aliases", [["g", "1 < 2", []]])):
            decl = {"kind": "map", "id": "m", key: value}
            self.assertEqual(check(*systems, decl).verdict, ir.COMPILE_ERR_SCALE_AMBIGUITY)
            self.assertTrue(check(*systems, {**decl, "source": "A"}).ok)
        for wrapper in ("model", "problem"):
            query = {wrapper: {"law_id": "L", "pair_id": "P", "op_check": cmp}}
            bundle = ir.parse_prc_bundle({"declarations": [*systems, pair, {"kind": "law", "id": "L", "expr": cmp}],
                                          "query": query})
            self.assertTrue(ir.compile_check_bundle(bundle).ok)
        marked = {"op": "le", "scale_sort": "natOrderedScale", "left": {"op": "const", "value": "0"}, "right": 1}
        self.assertTrue(check(*systems, {"kind": "law", "id": "L", "expr": marked}).ok)
        self.assertFalse(ir._parse_decl({**systems[0], "scale_sort_explicit": False}).scale_sort_explicit)

    def test_connective_normalization_preserves_identity_and_scope(self):
        self.assertEqual(ir.normalize_prop_ast({"kind": "AND", "args": [], "id": "h"}),
                         {"op": "bool", "value": True, "id": "h"})
        for op in ("and", "or", "imp", "iff"):
            with self.assertRaises(ValueError):
                ir.normalize_prop_ast({"op": op, "left": True, "args": [False]})
        node = {"kind": "FORALL", "var": "false", "body": {"kind": "ident", "name": "false"}}
        self.assertEqual(ir.normalize_prop_ast(node)["body"], {"op": "atom", "name": "false"})
        with self.assertRaises(ValueError):
            ir.resolve_node_scale({"scale_sort": "natEqScale", "scale": "natOrderedScale"})
