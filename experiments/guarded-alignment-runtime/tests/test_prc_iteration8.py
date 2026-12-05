"""Wave 7 regressions through the surface compiler, IR and offline targets."""

import json
import tempfile
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from guarded_alignment import cli, lean_witness, prc_ir as ir, prc_surface as surface, target_a, target_b


READ = {"kind": "reading", "id": "Read", "src_span": "s", "delta_premise": ["d"]}
OFFER = {"kind": "offer", "id": "V"}


def bundle(*decls, query=None, stage="refute"):
    return ir.parse_prc_bundle({"stage": stage, "declarations": list(decls), "query": query or {}})


class TestIteration8IR(unittest.TestCase):
    def test_ordered_binders_and_value_objects(self):
        for slots in (
            {"params": {"Read": "Read.State"}}, {"params": {"x": "Read", "Read": "Prop"}},
            {"bindings": {"Read": "Read.State"}}, {"bindings": {"x": "Read", "Read": "Prop"}},
            {"val_obj_decls": [{"id": "Read", "type": "Read.State"}]},
            {"val_obj_decls": [{"id": "Read", "expr": "Read"}]},
        ):
            with self.subTest(slots=slots):
                decl = {"kind": "law", "id": "L", **slots}
                self.assertEqual(ir.compile_check_bundle(bundle(READ, decl)).verdict, ir.COMPILE_ERR_READ_IMPORT)
        for slots in ({"params": {"Read": "Prop", "x": "«Read».State"}},
                      {"val_obj_decls": [{"id": "Read", "type": "Prop"}, {"id": "x", "type": "Read"}]}):
            self.assertTrue(ir.compile_check_bundle(bundle(READ, {"kind": "law", "id": "L", **slots})).ok)

    def test_authored_text_obeys_the_parameter_environment(self):
        for name in ("true", "false"):
            law = {"kind": "law", "id": "L", "params": {name: "Prop"}, "expr": name,
                   "env": {name: False}, "expected_bool": False}
            checked = ir.compile_check_bundle(bundle(law, query={"problem": {"prop_expr": name, "expected_bool": False}}))
            self.assertTrue(checked.ok, checked.diagnostics)
            self.assertFalse(ir.compile_check_bundle(bundle({**law, "env": {}})).ok)
            mixed = ir.parse_authored_expr(f"{name} -> 1 < 2", bound=frozenset({name}))
            self.assertEqual(mixed["left"], {"op": "atom", "name": name})

    def test_carrier_tables_and_formulas(self):
        for dep, code in ((READ, ir.COMPILE_ERR_READ_IMPORT), (OFFER, ir.COMPILE_ERR_SMUGGLE)):
            name = "«" + dep["id"] + "»"
            for key in ("relations", "predicates", "fixed_relations", "prop_expr", "expr", "ops", "premises", "conclusion"):
                value = {name: []} if key in ("relations", "predicates", "fixed_relations") else name
                slots = [{"carrier": {key: value}}]
                if key in ("fixed_relations", "prop_expr"):
                    slots.append({key: value})
                for kind in ("sys", "pair", "map"):
                    for slot in slots:
                        with self.subTest(kind=kind, slot=slot, dep=dep):
                            result = ir.compile_check_bundle(bundle(dep, {"kind": kind, "id": "D", **slot}))
                            self.assertIn(code, [d["code"] for d in result.diagnostics])

    def test_query_overlay_dependency_closure(self):
        for wrapper in (None, "model", "problem"):
            for dep, code in ((READ, ir.COMPILE_ERR_READ_IMPORT), (OFFER, ir.COMPILE_ERR_TAINT_DROP)):
                for key in ("relations", "predicates", "fixed_relations", "prop_expr", "expr", "premises", "conclusion"):
                    name = dep["id"]
                    val = {name: []} if key in ("relations", "predicates", "fixed_relations") else name
                    fields = {key: val}
                    query = {wrapper: fields} if wrapper else fields
                    claim = {"id": "C", "kind": "claim"}
                    with self.subTest(wrapper=wrapper, dep=name, field=key):
                        checked = ir.compile_check_bundle(bundle(dep, claim, query=query))
                        self.assertIn(code, [d["code"] for d in checked.diagnostics])
                        if dep is OFFER:
                            self.assertEqual(checked.v_set_map["C"], ("V",))
        claim = {"id": "C", "kind": "claim", "V_set": ["V"], "stratum": "S2@V", "imports": ["V"]}
        other = {"id": "L", "kind": "law"}
        for query in ({"claim_id": "C", "model": {"predicates": {"V": []}}},
                      {"law_id": "L", "problem": {"relations": {"R": []}, "predicates": {"P": []}}}):
            self.assertTrue(ir.compile_check_bundle(bundle(OFFER, claim, other, query=query)).ok)
        checked = ir.compile_check_bundle(bundle(OFFER, other, query={"problem": {"relations": {"V": []}}}))
        self.assertIn(ir.COMPILE_ERR_SMUGGLE, {d["code"] for d in checked.diagnostics})


class Iteration8SurfaceRegressionTests(unittest.TestCase):
    def test_quoted_references_in_both_directions(self):
        for name, ref in (("Read", "«Read»"), ("«Read»", "Read")):
            prefix = f'reading {name} {{ src_span = "s"; delta_premise = ["d"] }}\n'
            for line in (f"law L := {ref}", f"law L {{ imports = [{ref}] }}", f"law L {{ ref = {ref} }}",
                         f"claim C {{ obs_map = {ref} }}", f"map[obs] M {{ source = {ref} }}",
                         f"map[obs] M {{ target = {ref} }}", f"pair D := {ref} (*)[P] S"):
                with self.subTest(line=line), self.assertRaises(surface.SurfaceParseError) as caught:
                    surface.resolve_surface(surface.parse_surface(prefix + line))
                self.assertEqual(caught.exception.code, ir.COMPILE_ERR_READ_IMPORT)
            for key in ("imports", "resolved_ref", "obs_map_id", "expr"):
                val = [ref] if key == "imports" else ref
                c = {"id": "C", "kind": "claim", **{key: val}}
                self.assertEqual(ir.compile_check_bundle(bundle({**READ, "id": name}, c)).verdict, ir.COMPILE_ERR_READ_IMPORT)
        for name, ref in (("Foo.Bar", "«Foo.Bar»"), ("«Foo.Bar»", "Foo.Bar")):
            law = {"id": "L", "kind": "law", "imports": [ref]}
            self.assertTrue(ir.compile_check_bundle(bundle({**READ, "id": name}, law)).ok)

    def test_quoted_commitments_keep_the_declared_offer(self):
        for name, ref in (("V", "«V»"), ("«V»", "V")):
            claim = {"kind": "claim", "id": "C", "stratum": "S2@V", "imports": [ref], "V_set": [ref]}
            checked = ir.compile_check_bundle(bundle({**OFFER, "id": name}, claim))
            self.assertTrue(checked.ok, checked.diagnostics)
            self.assertEqual(checked.v_set_map["C"], (name,))
            source = f"offer {name}\nclaim C [S2@{ref}] {{ imports = [{ref}] }}"
            raw = surface.ast_to_bundle(surface.parse_surface(source))
            self.assertEqual(raw["declarations"][-1]["V_set"], [name])

    def test_firewall_metadata_survives_wen_and_lowering(self):
        for kind, metadata in (
            ("claim", {"eternal_from_prefix": True, "monitor_id": "M"}),
            ("law", {"target_stratum": "S3", "param_indep_cert": {"n": 2}}),
            ("law", {"val_obj_decls": [{"id": "v", "stratum": "S3"}]}),
            ("law", {"unqualified_primitives": ["善"]}),
            ("run_monitor", {"monitor_spec": {"target_stratum": "S3"}}),
            ("sys", {"carrier": {"relations": {"Read": []}}}),
            ("sys", {"scale_sort": None, "scale_sort_explicit": False}),
            ("pair", {"fixed_relations": {"Read": []}}),
            ("map", {"channel_law": "Read"}),
            ("claim", {"stratum": "S2@V", "V_set": ["V"], "aliases": {"a": {"ref": "True", "V_set": ["V"]}}}),
        ):
            with self.subTest(kind=kind, metadata=metadata):
                decl = {"kind": kind, "id": "D", **metadata}
                original = bundle(READ, decl)
                before = ir.compile_check_bundle(original)
                self.assertFalse(before.ok)
                ast = surface.bundle_to_ast(original)
                reparsed = surface.parse_surface(surface.to_wen(ast))
                self.assertEqual(surface.to_ascii(reparsed), surface.to_ascii(ast))
                after = ir.parse_prc_bundle(surface.ast_to_bundle(reparsed))
                self.assertEqual(ir.compile_check_bundle(after).verdict, before.verdict)
                for key in metadata:
                    self.assertEqual(after.by_id["D"].raw[key], metadata[key])
        original = bundle({**OFFER, "mechanism_hooks": ["x"]},
                          {**READ, "target_claim_id": "C", "payload": {"note": "V"}})
        rebuilt = ir.parse_prc_bundle(surface.ast_to_bundle(surface.bundle_to_ast(original)))
        self.assertEqual(rebuilt.by_id["V"].mechanism_hooks, ("x",))
        self.assertEqual(rebuilt.by_id["Read"].target_claim_id, "C")
        self.assertEqual(rebuilt.by_id["Read"].payload, {"note": "V"})


class TestIteration8TargetAOffline(unittest.TestCase):
    def test_lean_identifier_ranges_and_non_string_imports(self):
        allowed = frozenset({"CompilerTarget"})
        for source in ("import CompilerTarget℀", "import CompilerTarget.℀", "module import CompilerTarget℀"):
            self.assertIn("Unauthorized Lean import", lean_witness.extract_lean_imports(source, allowed)[1])
        for name in ("α₁", "xₐ", "xᵢ", "xⱼ", "ϻ", "ἀ", "℀", "𝒜", "À", "ſ"):
            self.assertEqual(lean_witness.extract_lean_imports("import " + name, {name}), ([name], None))
        for ch in ("λ", "Π", "Σ", "×", "÷", "₊", "»"):
            tokens = lean_witness._scan_lean_source("x" + ch)[1]
            self.assertEqual(tokens[0][1][0], ("x",))
        self.assertEqual(lean_witness.extract_lean_imports("import«CompilerTarget»", allowed), (["CompilerTarget"], None))
        with patch.object(lean_witness, "_toolchain") as toolchain:
            for value in (None, 4):
                result = target_a.verify_target_a_lean("import CompilerTarget", extra_allowed_imports={value})
                self.assertFalse(result["verified"])
                self.assertIn("Invalid Lean module", result["error"])
            toolchain.assert_not_called()

    def test_binder_names_survive_both_targets_and_roundtrip(self):
        for name in ("true", "false"):
            for body, prop in ((name, name), (f"let a := {name} in a", "a")):
                raw = surface.ast_to_bundle(surface.parse_surface(f"law L ({name} : Prop) := {body}"), stage="refute")
                raw["query"]["problem"] = {"prop_expr": prop}
                b = ir.parse_prc_bundle(raw)
                expected = {"op": "atom", "name": prop}
                self.assertEqual(ir.authored_prop_ast(b.by_id["L"]), expected)
                rebuilt = surface.ast_to_bundle(surface.bundle_to_ast(b))
                self.assertEqual(rebuilt["declarations"][0]["conclusion"], expected)
                self.assertTrue(ir.compile_check_bundle(b).ok)
                a = target_a.compile_target_a(b, verify_lean=False)
                self.assertEqual(a["expected_signature"], f"¬ (∀ ({name} : Prop), {name})")
                result = target_b.evaluate_target_b(b, verify_lean=False, smt_mode="off")
                self.assertEqual((a["verdict"], result["verdict"]), ("REFUTED", "UNDECIDED_BOUNDED"))
                raw["declarations"][0]["env"] = {name: False}
                result = target_b.evaluate_target_b(ir.parse_prc_bundle(raw), verify_lean=False, smt_mode="off")
                self.assertEqual(result["verdict"], "REFUTED")
                self.assertEqual(result["witness"]["env"], {name: False})

    def test_shadowed_registered_premise(self):
        query = {"theorem": "quotient_blindness", "law_id": "L"}
        law = {"kind": "law", "id": "L", "premises": [{"op": "atom", "name": "hR"}]}
        def localize(params):
            return target_a.localize_missing_premises(bundle({**law, "params": params}, query=query))
        self.assertIn("hAgree", localize({})["satisfied_binders"])
        for name in ("hR", "«hR»"):
            loc = localize({name: "Prop"})
            self.assertNotIn("hAgree", loc["satisfied_binders"])
            self.assertIn("premise_mismatch", [m["role"] for m in loc["missing_premises"]])

    def test_nested_obligation_and_environment_overrides(self):
        law = {"kind": "law", "id": "L", "params": {"x": "Prop"}, "conclusion": {"op": "atom", "name": "x"},
               "expr": "x", "env": {"x": True}, "premises": []}
        for wrapper in ("model", "problem", None):
            for key, value in (("env", {"x": 1}), ("premises", [False]), ("conclusion", False), ("expr", "False")):
                query = {wrapper: {key: value}} if wrapper else {key: value}
                with self.subTest(wrapper=wrapper, key=key):
                    result = target_a.compile_target_a(bundle(law, query=query), verify_lean=False)
                    self.assertEqual(result["verdict"], "INVALID_INPUT")
                    if wrapper or key in ("env", "expr"):
                        self.assertEqual(result["exit_code"], 4)
            query = {wrapper: {"env": law["env"]}} if wrapper else {"env": law["env"]}
            self.assertEqual(target_a.compile_target_a(bundle(law, query=query), verify_lean=False)["verdict"], ir.VERDICT_REFUTED)

    def test_cli_preserves_the_compiler_override_exit(self):
        raw = {"declarations": [{"kind": "law", "id": "L", "conclusion": True}],
               "query": {"problem": {"conclusion": False}}}
        with tempfile.TemporaryDirectory() as td:
            spec = Path(td, "obligation.json")
            spec.write_text(json.dumps(raw), encoding="utf-8")
            with redirect_stdout(StringIO()) as output:
                code = cli.main(["compile", str(spec), "--no-verify-lean", "--json"])
        report = json.loads(output.getvalue())
        self.assertEqual((code, report["exit_code"], report["verdict"]), (4, 4, "INVALID_INPUT"))

    def test_nested_exact_nat_scale_operands(self):
        term = {"op": "add", "left": {"op": "const", "value": 1}, "right": {"op": "add",
                "left": {"op": "zero"}, "right": {"op": "num", "value": "1"}}}
        system = {"kind": "sys", "id": "S", "scale_sort": "natOrderedScale",
                  "ops": [{"op": "lt", "left": term, "right": 1}]}
        b = bundle(system)
        self.assertTrue(ir.compile_check_bundle(b).ok)
        a = target_a.compile_target_a(b, verify_lean=False)
        self.assertEqual(a["verdict"], "REFUTED", a)
        self.assertIn("(2 < 1)", a["expected_signature"])
        self.assertEqual(target_b.evaluate_target_b(b, verify_lean=False, smt_mode="off")["verdict"], "REFUTED")


class TestIteration8TargetBOffline(unittest.TestCase):
    def test_system_state_quantifier_domains(self):
        for kind, domain, complete in (
            ("Empty", [], True), ("PEmpty", [], True), ("Unit", [0], True), ("PUnit", [0], True),
            ("Bool", [False, True], True), ("Fin", [0, 1], True),
            *((k, [0, 1, 2], False) for k in ("Nat", "ℕ", "Int", "ℤ")),
            *((k, [0, 1, 2], True) for k in ("", "State", "U", "S")),
        ):
            with self.subTest(kind=kind):
                actual, exhaustive = target_b._quantifier_domain("S.State", 3, {"_systems": {"S": {"kind": kind, "n": 2}}})
                self.assertEqual((list(actual), exhaustive), (domain, complete))
                if kind == "Bool":
                    self.assertIs(actual[0], False)
        for kind in ("Real", "Complex", "ℝ", "ℂ", "Opaque", "Fin 2"):
            with self.subTest(kind=kind), self.assertRaises(target_b._Reject) as caught:
                target_b._quantifier_domain("S.State", 3, {"_systems": {"S": {"kind": kind}}})
            self.assertEqual(caught.exception.verdict, ir.VERDICT_UNDECIDED_BOUNDED if kind in ("Opaque", "Fin 2")
                             else ir.VERDICT_UNBOUNDED_DELEGATE)
        for kind, body, expected in (("Empty", False, "UNDECIDED_BOUNDED"), ("Unit", False, "REFUTED"),
                                     ("Opaque", False, "UNDECIDED_BOUNDED"), ("Real", False, "UNBOUNDED_DELEGATE_TO_LEAN")):
            law = {"kind": "law", "id": "L", "conclusion": {"op": "forall", "var": "x",
                   "var_types": {"x": "S.State"}, "body": body}}
            b = bundle({"kind": "sys", "id": "S", "carrier": {"kind": kind}}, law)
            self.assertEqual(target_b.evaluate_target_b(b, verify_lean=False, smt_mode="off")["verdict"], expected)
