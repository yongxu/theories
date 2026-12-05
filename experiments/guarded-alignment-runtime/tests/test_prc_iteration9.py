"""Iteration 9 regressions for the surface codec, dependency closure and offline targets."""

import unittest

from guarded_alignment import prc_ir as ir, prc_surface as surface, target_a, target_b


READ = {"kind": "reading", "id": "Read", "src_span": "source", "delta_premise": ["delta"]}
OFFER = {"kind": "offer", "id": "V"}
LAW = {"kind": "law", "id": "L"}
CLAIM = {"kind": "claim", "id": "C"}
SYSTEM = {"kind": "sys", "id": "S", "scale_sort": "natOrderedScale"}
TRUE_CMP = {"op": "lt", "left": 1, "right": 2}
FALSE_CMP = {"op": "lt", "left": 2, "right": 1}


def bundle(*decls, query=None, stage="refute"):
    return ir.parse_prc_bundle({"stage": stage, "declarations": list(decls), "query": query or {}})


def check(*decls, query=None):
    return ir.compile_check_bundle(bundle(*decls, query=query)).verdict


def compile_a(b):
    return target_a.compile_target_a(b, verify_lean=False, smt_mode="off")


def evaluate_b(b):
    return target_b.evaluate_target_b(b, verify_lean=False, smt_mode="off")


def wrapped(layer, fields):
    return {layer: fields} if layer else fields


class SurfaceTests(unittest.TestCase):
    def rebuild(self, b):
        ast = surface.bundle_to_ast(b)
        parsed = surface.parse_surface(surface.to_wen(ast))
        self.assertEqual(surface.to_ascii(parsed), surface.to_ascii(ast))
        return ir.parse_prc_bundle(surface.ast_to_bundle(parsed, stage=b.stage))

    def test_commitment_tag_and_inventory_are_independent(self):
        for stratum, values, expected in (
            ("S2", ["V"], ir.COMPILE_ERR_TAINT_DROP),
            ("S2@V", [], ir.COMPILE_ERR_TAINT_DROP),
            ("S2", ["Other", "V"], ir.COMPILE_ERR_TAINT_DROP),
            ("S2@V", ["Other", "V"], ir.VERDICT_PASSED_TYPECHECK),
            ("S2@V", ["V", "Other", "V"], ir.VERDICT_PASSED_TYPECHECK),
        ):
            with self.subTest(stratum=stratum, values=values):
                b = bundle(OFFER, {**CLAIM, "stratum": stratum, "V_set": values})
                rebuilt = self.rebuild(b)
                self.assertEqual((rebuilt.by_id["C"].stratum, rebuilt.by_id["C"].V_set), (stratum, tuple(values)))
                for version in (b, rebuilt):
                    self.assertEqual(ir.compile_check_bundle(version).verdict, expected)
        clean = surface.to_wen(surface.bundle_to_ast({"declarations": [{**CLAIM, "stratum": "S2@V", "V_set": ["V"]}]}))
        self.assertEqual(clean.strip(), "测 C [S2@V]")

    def test_named_modal_fields_preserve_structure_and_dependencies(self):
        for goal in (
            {"op": "closed", "predicate": "Read"},
            {"op": "box", "relation": "Read", "predicate": "P"},
            {"op": "exact_summary", "summary": "Read", "live": "L"},
            {"op": "not", "arg": {"op": "closed", "relation": "Q", "predicate": "Read"}},
        ):
            with self.subTest(goal=goal):
                claim = {**CLAIM, "conclusion": goal}
                self.assertEqual(self.rebuild(bundle(claim)).by_id["C"].conclusion, goal)
                self.assertEqual(check(READ, claim), ir.COMPILE_ERR_READ_IMPORT)
                with self.assertRaises(surface.SurfaceParseError) as caught:
                    self.rebuild(bundle(READ, claim))
                self.assertEqual(caught.exception.code, ir.COMPILE_ERR_READ_IMPORT)

    def test_scalar_import_and_all_resolved_reference_owners(self):
        self.assertEqual(self.rebuild(bundle({**LAW, "imports": "Read"})).by_id["L"].imports, ("Read",))
        for kind in ("sys", "pair", "map", "law", "claim", "offer", "run_monitor", "reading"):
            with self.subTest(kind=kind):
                decl = {**(READ if kind == "reading" else {}), "kind": kind, "id": "D", "resolved_ref": "Read"}
                rebuilt = self.rebuild(bundle(decl)).by_id["D"]
                self.assertEqual(rebuilt.raw["resolved_ref"], "Read")
                self.assertIn("Read", ir._collect_alias_refs(rebuilt, {"Read"}))
        for decl in ({**LAW, "imports": "Read"}, {**SYSTEM, "resolved_ref": "Read"}):
            with self.assertRaises(surface.SurfaceParseError) as caught:
                self.rebuild(bundle(READ, decl))
            self.assertEqual(caught.exception.code, ir.COMPILE_ERR_READ_IMPORT)

    def test_query_overlay_survives_text_and_lowering(self):
        for layer in (None, "model", "problem"):
            query = wrapped(layer, {"goal": "Read", "carrier": {"extra": {"predicates": {"Read": []}}}})
            b = self.rebuild(bundle(READ, CLAIM, query=query))
            self.assertEqual(b.query, query)
            self.assertEqual(ir.compile_check_bundle(b).verdict, ir.COMPILE_ERR_READ_IMPORT)
        query = {"law_id": "first", "model": {"env": {"x": True}}, "problem": {"n": 2}}
        b = self.rebuild(bundle({**LAW, "id": "first"}, {**LAW, "id": "last"}, query=query))
        self.assertEqual(b.query, query)
        self.assertEqual(ir.select_obligation_decl(b).id, "first")
        derived = surface.ast_to_bundle(surface.parse_surface("law L := True"))
        self.assertNotIn("ir_query", surface.to_ascii(surface.bundle_to_ast(derived)))

    def test_pair_structured_guard_is_data(self):
        pair = {"kind": "pair", "id": "Pair", "left_sys": "S", "right_sys": "T",
                "allowed": {"guard": "neutral"}, "scale_sort": "natOrderedScale",
                "interchange_proof": "hI", "right_cancellative_proof": "hRC"}
        rebuilt = self.rebuild(bundle(SYSTEM, {**SYSTEM, "id": "T"}, pair)).by_id["Pair"]
        self.assertEqual((rebuilt.interchange_proof, rebuilt.right_cancellative_proof), ("hI", "hRC"))
        self.assertEqual((rebuilt.left_sys, rebuilt.right_sys, rebuilt.allowed), ("S", "T", pair["allowed"]))


class DependencyTests(unittest.TestCase):
    def test_all_declaration_slots_contribute_edges(self):
        for kind in ("sys", "pair", "map", "run_monitor", "offer", "reading", "claim", "law"):
            for key in ("ops", "premises", "conclusion"):
                with self.subTest(kind=kind, key=key):
                    expr = {"op": "atom", "name": "Read"}
                    decl = {**(READ if kind == "reading" else {}), "kind": kind, "id": "D",
                            key: expr if key == "conclusion" else [expr]}
                    b = bundle(READ, decl, {**CLAIM, "id": "Use", "imports": ["D"]})
                    self.assertIn("Read", ir._collect_alias_refs(b.by_id["D"], b.by_id))
                    codes = {d["code"] for d in ir.compile_check_bundle(b).diagnostics}
                    self.assertIn(ir.COMPILE_ERR_READ_IMPORT, codes)

    def test_nested_carrier_and_unshadowable_table_names(self):
        for name in ("relations", "predicates", "fixed_relations"):
            for carrier in ({name: {"Read": []}}, {"extra": [{"more": {name: {"Read": []}}}]}):
                with self.subTest(name=name, carrier=carrier):
                    self.assertEqual(check(READ, {**SYSTEM, "params": {"Read": "Prop"}, "carrier": carrier}),
                                     ir.COMPILE_ERR_READ_IMPORT)
        self.assertEqual(check(READ, {**LAW, "params": {"Read": "Prop"}, "predicates": {"Read": []}}),
                         ir.COMPILE_ERR_READ_IMPORT)

    def test_discriminators_and_dependent_binder_types(self):
        for key in ("op", "kind"):
            for op, fields in (("atom", {"name": "x"}), ("bool", {"value": False}),
                               ("forall", {"var": "x", "body": True})):
                self.assertEqual(check({**READ, "id": op}, {**LAW, "conclusion": {key: op, **fields}}),
                                 ir.VERDICT_PASSED_TYPECHECK)
            self.assertEqual(check(READ, {**LAW, "conclusion": {key: "Read"}}), ir.COMPILE_ERR_READ_IMPORT)
        for op in ("forall", "exists"):
            q = {"op": op, "vars": ["Read", "x"], "var_types": {"Read": "Type", "x": "Read"}, "body": True}
            self.assertEqual(check(READ, {**LAW, "conclusion": q}), ir.VERDICT_PASSED_TYPECHECK)
            self.assertEqual(check(READ, {**LAW, "conclusion": {**q, "vars": ["x", "Read"]}}),
                             ir.COMPILE_ERR_READ_IMPORT)
            malformed = bundle({**LAW, "conclusion": {**q, "var_types": []}})
            self.assertEqual(ir.compile_check_bundle(malformed).verdict, "INVALID_INPUT")
            self.assertEqual(evaluate_b(malformed)["verdict"], "INVALID_INPUT")

    def test_query_sources_without_a_mechanical_target(self):
        for decls, name, code in (((READ,), "Read", ir.COMPILE_ERR_READ_IMPORT),
                                  ((OFFER,), "V", ir.COMPILE_ERR_SMUGGLE),
                                  ((), "善", ir.COMPILE_ERR_SMUGGLE)):
            for layer in (None, "model", "problem"):
                for fields in ({"goal": name}, {name: []}, {"predicates": {name: []}},
                               {"carrier": {"extra": {"fixed_relations": {name: []}}}}):
                    with self.subTest(name=name, layer=layer, fields=fields):
                        self.assertEqual(check(*decls, query=wrapped(layer, fields)), code)

    def test_overlay_scope_follows_the_selected_obligation(self):
        tainted = {**CLAIM, "stratum": "S2@V", "V_set": ["V"]}
        for layer in (None, "model", "problem"):
            overlay = wrapped(layer, {"predicates": {"V": []}})
            for selected, expected in (({"claim_id": "C", "system_id": "S"}, ir.VERDICT_PASSED_TYPECHECK),
                                       ({"system_id": "S"}, ir.COMPILE_ERR_SMUGGLE)):
                raw = bundle(OFFER, SYSTEM, tainted, query={**overlay, **selected})
                self.assertEqual(ir.compile_check_bundle(raw).verdict, expected)
                ast = surface.parse_surface(surface.to_wen(surface.bundle_to_ast(raw)))
                restored = ir.parse_prc_bundle(surface.ast_to_bundle(ast))
                self.assertEqual(ir.compile_check_bundle(restored).verdict, expected)
            self.assertEqual(check(OFFER, SYSTEM, CLAIM, query={**overlay, "claim_id": "C"}), ir.COMPILE_ERR_TAINT_DROP)
            for fields in ({"Read": []}, {"goal": "Read"}, {"carrier": {"x": {"relations": {"Read": []}}}}):
                self.assertEqual(check(READ, CLAIM, query=wrapped(layer, fields)), ir.COMPILE_ERR_READ_IMPORT)

    def test_val_obj_strata_for_all_mechanical_declarations(self):
        for kind in ("sys", "pair", "map", "claim", "run_monitor", "law"):
            for st, expected in (("S3", ir.COMPILE_ERR_SMUGGLE), ("U", ir.COMPILE_ERR_STRATUM),
                                 ("S1", ir.VERDICT_PASSED_TYPECHECK)):
                with self.subTest(kind=kind, stratum=st):
                    decl = {"kind": kind, "id": "D", "val_obj_decls": [{"id": "x", "stratum": st}]}
                    if kind == "pair":
                        decl.update(left_sys="S", right_sys="S", scale_sort="natOrderedScale",
                                    interchange_proof="hI", right_cancellative_proof="hRC")
                    self.assertEqual(check(SYSTEM, decl), expected)

    def test_component_identity_and_suffixes_at_entry_points(self):
        for name, ref, expected in (
            ("«Foo».Bar", "Foo.«Bar»", ir.COMPILE_ERR_READ_IMPORT),
            ("Foo.Bar", "«Foo.Bar»", ir.VERDICT_PASSED_TYPECHECK),
            ("«Foo.Bar»", "_root_.Foo.Bar", ir.VERDICT_PASSED_TYPECHECK),
            ("Read", "_root_.Read", ir.COMPILE_ERR_READ_IMPORT),
            ("Read!", "«Read!»", ir.COMPILE_ERR_READ_IMPORT),
            ("Read", "Read!", ir.VERDICT_PASSED_TYPECHECK),
        ):
            with self.subTest(name=name, ref=ref):
                self.assertEqual(check({**READ, "id": name}, {**LAW, "imports": [ref]}), expected)
                text = f'reading {name} {{src_span = "s"; delta_premise = ["d"]}}\nlaw L {{imports = [{ref}]}}'
                try:
                    raw = surface.ast_to_bundle(surface.parse_surface(text))
                    actual = ir.compile_check_bundle(ir.parse_prc_bundle(raw)).verdict
                except surface.SurfaceParseError as exc:
                    actual = exc.code
                self.assertEqual(actual, expected)
        self.assertEqual(ir.check_s1_forbidden_tokens(ir.extract_qualified_tokens("善!")), set())
        self.assertEqual(ir.check_s1_forbidden_tokens(ir.extract_qualified_tokens("_root_.善")), {"善"})
        report = compile_a(bundle({**LAW, "params": {"Read!": "Prop"}, "expr": "Read!"}))
        self.assertEqual(report["expected_signature"], "¬ (∀ (Read! : Prop), Read!)")

    def test_map_source_and_attachment_share_name_identity(self):
        system = {**SYSTEM, "carrier": {"kind": "Fin", "n": 2}}
        obs = {"kind": "map", "id": "M", "source": "«S»", "attached_to": "_root_.S"}
        self.assertEqual(check(system, {**obs, "mapping": [0, 1]}), ir.VERDICT_PASSED_TYPECHECK)
        self.assertEqual(check(system, {**obs, "mapping": [0]}), ir.COMPILE_ERR_OBS_DOMAIN_MISMATCH)
        self.assertEqual(check(system, {**obs, "attached_to": "T"}), ir.COMPILE_ERR_OBS_DOMAIN_MISMATCH)


class TargetTests(unittest.TestCase):
    def test_fixed_relations_merge_with_carrier_and_constrain_replay(self):
        edge = [[0, 1]]
        for fixed in (["R"], {"R": edge}):
            carrier = {"kind": "Fin", "n": 2, "fixed_relations": fixed}
            system = {**SYSTEM, "carrier": carrier, "fixed_relations": {"Q": [[1, 0]]}}
            if isinstance(fixed, list):
                system["relations"] = {"R": edge}
            b = bundle(system, query={"schema": "modal", "goal": {"op": "closed"}})
            model = target_b._problem(b)
            self.assertEqual(set(model["fixed_relations"]), {"R", "Q"})
            self.assertEqual(model["R"], edge)
            self.assertEqual(model["Q"], [[1, 0]])
            invalid = target_b.replay_smt_model(b, {"n": 2, "R": [[1, 0]], "P": [False, True]}, "refute")
            self.assertEqual(invalid["verdict"], "REJECTED_TAMPER:SMT_MODEL_REPLAY")
        b = bundle({**SYSTEM, "carrier": {"fixed_relations": ["R"], "n": 2}},
                   query={"kind": "modal", "goal": {"op": "closed"}})
        self.assertEqual(evaluate_b(b)["verdict"], "INVALID_INPUT")

    def test_mixed_scale_quantifier_domains(self):
        for kind, size, body, stage, expected in (
            ("Unit", 1, False, "refute", ir.VERDICT_REFUTED),
            ("Empty", 0, False, "witness", ir.VERDICT_WITNESS_FOUND),
            ("Nat", 2, True, "witness", ir.VERDICT_UNDECIDED_BOUNDED),
            ("Fin", 2, True, "witness", ir.VERDICT_WITNESS_FOUND),
            ("Fin", -1, False, "witness", "INVALID_INPUT"),
            ("Fin", -1, False, "refute", "INVALID_INPUT"),
        ):
            with self.subTest(kind=kind, size=size, stage=stage):
                carrier = {"kind": kind, "n": size}
                q = {"op": "forall", "var": "x", "var_types": {"x": "«S».State"}, "body": body}
                law = {**LAW, "conclusion": {"op": "and", "left": q, "right": TRUE_CMP}}
                self.assertEqual(evaluate_b(bundle({**SYSTEM, "carrier": carrier}, law, stage=stage))["verdict"], expected)
                if size < 0:
                    self.assertEqual(evaluate_b(bundle({**SYSTEM, "carrier": carrier}, {**LAW, "conclusion": q},
                                                       stage=stage))["verdict"], expected)

    def test_mixed_scale_atoms_use_the_authored_environment(self):
        law = {**LAW, "params": {"false": "Prop"}, "scale_sort": "natOrderedScale", "expr": "false ∧ (1 < 2)"}
        for value, stage, expected in ((False, "refute", ir.VERDICT_REFUTED),
                                       (True, "witness", ir.VERDICT_WITNESS_FOUND)):
            b = bundle({**law, "env": {"false": value}}, stage=stage)
            self.assertEqual(evaluate_b(b)["verdict"], expected)
        missing = bundle(law)
        self.assertEqual(evaluate_b(missing)["verdict"], ir.VERDICT_UNDECIDED_BOUNDED)
        self.assertEqual(compile_a(missing)["verdict"], ir.COMPILE_ERR_MISSING_PREMISE)
        quantified = {"op": "forall", "var": "u", "var_types": {"u": "Unit"},
                      "body": {"op": "atom", "name": "false"}}
        goal = {"op": "and", "left": quantified, "right": TRUE_CMP}
        mixed = {**LAW, "scale_sort": "natOrderedScale", "params": law["params"], "conclusion": goal}
        self.assertEqual(evaluate_b(bundle(mixed, query={"kind": "modal"}))["verdict"], ir.VERDICT_UNDECIDED_BOUNDED)
        self.assertEqual(evaluate_b(bundle({**mixed, "env": {"false": False}}))["verdict"], ir.VERDICT_REFUTED)
        self.assertEqual(compile_a(bundle({**law, "env": {"false": True}}))["verdict"], ir.COMPILE_ERR_MISSING_PREMISE)
        self.assertEqual(compile_a(bundle({**law, "env": {"false": False}}))["verdict"], ir.VERDICT_REFUTED)

    def test_scale_terms_have_one_meaning_and_consume_all_tokens(self):
        for op in ("const", "lit", "num", "nat", "rational", "zero", "add"):
            term = {"op": op, "expr": 0, "value": 3, "left": 1, "right": 2}
            b = bundle({**SYSTEM, "ops": [{**TRUE_CMP, "left": term}]})
            with self.subTest(op=op):
                self.assertEqual(ir.compile_check_bundle(b).verdict, "INVALID_INPUT")
                self.assertEqual(compile_a(b)["verdict"], "INVALID_INPUT")
                self.assertEqual(evaluate_b(b)["verdict"], "INVALID_INPUT")
                with self.assertRaises(ValueError):
                    target_b._eval_scale_term(term, "natOrderedScale", ("natOrderedScale",))
        for text in ("(1) 99", "(0 + 1) 99"):
            b = bundle({**SYSTEM, "ops": [{**TRUE_CMP, "left": text}]})
            for run in (compile_a, evaluate_b):
                self.assertIn(run(b)["verdict"], ("INVALID_INPUT", ir.COMPILE_ERR_PRECEDENCE))
            with self.assertRaises(ValueError):
                target_b._eval_scale_term(text, "natOrderedScale", ("natOrderedScale",))

    def test_query_boolean_forms_and_environment_agreement(self):
        for layer in (None, "model", "problem"):
            for value in (False, True):
                law = {**LAW, "premises": [True], "conclusion": value}
                query = wrapped(layer, {"conclusion": value, "premises": [True]})
                b = bundle(law, query=query)
                self.assertEqual(compile_a(b)["verdict"], ir.VERDICT_OBLIGATION_EMITTED if value else ir.VERDICT_REFUTED)
                self.assertEqual(evaluate_b(b)["verdict"], ir.VERDICT_UNDECIDED_BOUNDED if value else ir.VERDICT_REFUTED)
        law = {**LAW, "params": {"x": "Prop"}, "conclusion": {"op": "atom", "name": "x"}}
        for left in (True, 1):
            b = bundle(law, query={"problem": {"env": {"x": left}}, "model": {"env": {"x": False}}})
            self.assertEqual((compile_a(b)["verdict"], compile_a(b)["exit_code"]), ("INVALID_INPUT", 4))
            self.assertEqual(evaluate_b(b)["verdict"], "INVALID_INPUT")
        b = bundle(law, query={"problem": {"env": {"x": False}}, "model": {"env": {"x": False}}})
        self.assertEqual(compile_a(b)["verdict"], ir.VERDICT_REFUTED)
        self.assertEqual(evaluate_b(b)["verdict"], ir.VERDICT_REFUTED)

    def test_replay_checks_static_firewall_before_model(self):
        goal = {"op": "closed"}
        model = {"n": 2, "R": [[0, 1]], "P": [True, False]}
        tainted = {**CLAIM, "stratum": "S2@V", "V_set": ["V"], "conclusion": goal}
        replay = target_b.replay_smt_model(bundle(tainted), model, "refute")
        self.assertEqual((replay["verdict"], replay["taint"], replay["smt_replayed"]),
                         (ir.VERDICT_REFUTED, ["V"], True))
        for dep, expected in ((None, ir.VERDICT_REFUTED), (READ, ir.COMPILE_ERR_READ_IMPORT),
                              (OFFER, ir.COMPILE_ERR_SMUGGLE)):
            law = {**LAW, "conclusion": goal, "imports": [dep["id"]] if dep else []}
            b = bundle(*([dep] if dep else []), law, query={"n": 2})
            result = target_b.replay_smt_model(b, model, "refute")
            self.assertEqual(result["verdict"], expected, result)
            self.assertEqual(result.get("smt_replayed", False), dep is None)

    def test_run_monitor_taint_on_bounded_result(self):
        monitor = {"kind": "run_monitor", "id": "M", "stratum": "S2@V", "V_set": ["V"], "imports": ["V"]}
        for selection in ({}, {"run_id": "M"}, {"monitor_id": "M"}):
            b = bundle(OFFER, monitor, query={"model": selection, "conclusion": False})
            result = evaluate_b(b)
            self.assertEqual((result["verdict"], result["taint"]), (ir.VERDICT_REFUTED, ["V"]))

    def test_authored_atom_text_and_tree_have_the_same_witness(self):
        for fields in ({"expr": "x"}, {"conclusion": {"op": "atom", "name": "x"}}):
            b = bundle({**LAW, **fields, "params": {"x": "Prop"}, "env": {"x": False}})
            result = evaluate_b(b)
            self.assertEqual((result["verdict"], result["witness"]), (ir.VERDICT_REFUTED, {"env": {"x": False}}))

    def test_system_scale_paths_preserve_the_complete_obligation(self):
        for fields, expected in (
            ({"ops": [{"expr": FALSE_CMP}]}, ir.VERDICT_REFUTED),
            ({"ops": [{"expr": "2 < 1"}]}, ir.VERDICT_REFUTED),
            ({"ops": [FALSE_CMP], "premises": [False]}, ir.VERDICT_UNDECIDED_BOUNDED),
            ({"ops": [TRUE_CMP], "conclusion": FALSE_CMP}, ir.VERDICT_REFUTED),
            ({"scale_sort": "realPeriphery"}, ir.VERDICT_UNBOUNDED_DELEGATE),
            ({"ops": [FALSE_CMP], "scale_sort": "realPeriphery"}, ir.VERDICT_UNBOUNDED_DELEGATE),
            ({"ops": [{**FALSE_CMP, "left": "3/2"}], "scale_sort": "exactRational"}, ir.VERDICT_REFUTED),
        ):
            b = bundle({**SYSTEM, **fields})
            with self.subTest(fields=fields):
                for run in (compile_a, evaluate_b):
                    self.assertEqual(run(b)["verdict"], expected)

    def test_registered_binder_shadowing_applies_to_params_and_aliases(self):
        law = {**LAW, "premises": [{"op": "atom", "name": "hR"}]}
        query = {"law_id": "L", "theorem": "quotient_blindness"}
        for name in ("hR", "«hR»", "«hAgree»"):
            for slots in ({"params": {name: "Prop"}}, {"aliases": {name: "True"}},
                          {"let_aliases": [[name, "True", []]]}):
                with self.subTest(slots=slots):
                    loc = target_a.localize_missing_premises(bundle({**law, **slots}, query=query))
                    self.assertNotIn("hAgree", loc["satisfied_binders"])
                    self.assertIn("premise_mismatch", [row["role"] for row in loc["missing_premises"]])
