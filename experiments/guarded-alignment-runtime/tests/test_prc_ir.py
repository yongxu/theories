"""Exact inputs, surface operators, strata, and reading identity."""

import unittest
from fractions import Fraction

from guarded_alignment import prc_ir as ir
from guarded_alignment.lean_witness import verify_lean_witness_source
from guarded_alignment.prc_cases import load_golden_bundle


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
        self.assertEqual(check(law, wrapper).verdict, "COMPILE_ERROR:独不推义")
        projection = {"kind": "law", "id": "projection", "aliases": {"local": "mechanism"},
                      "conclusion": {"op": "local"}, "target_stratum": "S3"}
        self.assertEqual(check(law, projection).verdict, "COMPILE_ERROR:独不推义")
        self.assertEqual(check({**law, "val_obj_decls": [{"id": "signal", "stratum": "S3"}]}).verdict,
                         "COMPILE_ERROR:独不推义")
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
                    self.assertEqual((res.verdict, res.exit_code), ("COMPILE_ERROR:独不推义", 4))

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

        # Law -> Map(source=V_s3) -> Offer(S3) => COMPILE_ERROR:独不推义 + TAINT_ERASURE
        res_s3 = check(
            offer,
            {"kind": "map", "id": "M_map", "map_kind": "obs", "source": "V_s3", "target": "Obs"},
            {"kind": "law", "id": "L_top", "stratum": "S1/0ax", "imports": ["M_map"]},
        )
        self.assertEqual((res_s3.ok, res_s3.verdict, res_s3.exit_code), (False, "COMPILE_ERROR:独不推义", 4), res_s3)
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
            ({"kind": "sys", "id": "S_bad", "imports": ["V"]}, "COMPILE_ERROR:独不推义"),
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
        self.assertNotIn("VALID", ir.EXIT_CODES_ZERO)
