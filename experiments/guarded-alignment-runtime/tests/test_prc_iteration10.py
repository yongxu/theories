"""Wave 9 reproductions at the IR, Wen, compiler, replay and CLI entry points."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from guarded_alignment import cli, prc_ir as ir, prc_runtime, prc_surface as surf, target_a, target_b


LAW = {"kind": "law", "id": "L"}
SYS = {"kind": "sys", "id": "S", "scale_sort": "natOrderedScale"}
READ = {"kind": "reading", "id": "Read", "src_span": "source", "delta_premise": ["delta"]}
MONITOR = {"kind": "run_monitor", "id": "M", "stratum": "S2@V", "V_set": ["V"]}
CLOSED = {"op": "closed"}
MODEL = {"n": 2, "R": [[0, 1]], "P": [True, False]}


def bundle(*decls, query=None, stage="refute"):
    return ir.parse_prc_bundle({"declarations": list(decls), "query": query or {}, "stage": stage})


def evaluate(b):
    return target_b.evaluate_target_b(b, verify_lean=False, smt_mode="off")


def compile_a(b):
    return target_a.compile_target_a(b, verify_lean=False, smt_mode="off")


def roundtrip(b):
    module = surf.parse_surface(surf.to_wen(surf.bundle_to_ast(b)))
    return ir.parse_prc_bundle(surf.ast_to_bundle(module, stage=b.stage))


class Iteration10IRTests(unittest.TestCase):
    def test_quantifier_wrapper_dependencies_and_conflicts(self):
        for op in ("forall", "exists"):
            for dep, expr, verdict in (
                (READ, "Read", ir.COMPILE_ERR_READ_IMPORT),
                ({"kind": "offer", "id": "V"}, "V", ir.COMPILE_ERR_SMUGGLE),
                (None, "善", ir.COMPILE_ERR_SMUGGLE),
                (None, False, "INVALID_INPUT"),
            ):
                with self.subTest(op=op, expr=expr):
                    goal = {"op": op, "var": "x", "body": True, "expr": expr}
                    b = bundle(*([dep] if dep else []), {**LAW, "conclusion": goal})
                    self.assertEqual(ir.compile_check_bundle(b).verdict, verdict)
                    self.assertEqual(compile_a(b)["verdict"], verdict)
                    self.assertEqual(evaluate(b)["verdict"], verdict)

    def test_global_table_names_survive_parameter_shadowing(self):
        for name in ("Read", "R", "P"):
            read = {**READ, "id": name}
            for kind in ("sys", "claim", "law", "map"):
                owner = {"kind": kind, "id": "D", "params": {name: "Prop"}, name: []}
                self.assertEqual(ir.compile_check_bundle(bundle(read, owner)).verdict, ir.COMPILE_ERR_READ_IMPORT)
            for key in ("predicate", "relation"):
                law = {**LAW, "params": {name: "Prop"}, "conclusion": {"op": "closed", key: name}}
                self.assertEqual(ir.compile_check_bundle(bundle(read, law)).verdict, ir.COMPILE_ERR_READ_IMPORT)

    def test_query_envelope_names_are_not_dependencies(self):
        for key, value in (("model", {"conclusion": True}), ("problem", {"goal": True}),
                           ("trace", []), ("sub_ids", ["x"]), ("sub_verdicts", {"x": "REFUTED"})):
            self.assertTrue(ir.compile_check_bundle(bundle({**READ, "id": key}, LAW, query={key: value})).ok)
        self.assertEqual(ir.compile_check_bundle(bundle(READ, LAW, query={"model": {"Read": []}})).verdict,
                         ir.COMPILE_ERR_READ_IMPORT)

    def test_scale_wrappers_grammar_and_environments(self):
        for term, code in (({"expr": 0, "value": 3}, "INVALID_INPUT"), ("(1) 99", ir.COMPILE_ERR_PRECEDENCE)):
            b = bundle({**SYS, "ops": [{"op": "lt", "left": term, "right": 1}]})
            self.assertEqual(ir.compile_check_bundle(b).verdict, code)
            for run in (compile_a, evaluate):
                self.assertIn(run(b)["verdict"], (code, "INVALID_INPUT"))
        for value in (True, 0):
            b = bundle(LAW, query={"model": {"env": {"x": False}}, "problem": {"env": {"x": value}}})
            for report in (ir.compile_check_bundle(b).to_dict(), evaluate(b), compile_a(b)):
                self.assertEqual(report["verdict"], "INVALID_INPUT")

    def test_value_object_entries_require_objects(self):
        for kind in ("law", "claim", "sys", "pair", "map", "run_monitor"):
            for entry in ("bad", None):
                with self.subTest(kind=kind, entry=entry), self.assertRaises(ValueError):
                    bundle({"kind": kind, "id": "D", "val_obj_decls": [entry]})


class Iteration10SurfaceRegressionTests(unittest.TestCase):
    def test_metadata_and_resolved_commitment_agree(self):
        for replacement in (["B"], [], ["A", "B"]):
            extension = json.dumps(json.dumps({"V_set": replacement}))
            src = f'claim C [S2@A] {{ ir_metadata = {extension} }}'
            with self.assertRaises(surf.SurfaceParseError) as caught:
                surf.ast_to_bundle(surf.parse_surface(src))
            self.assertEqual(caught.exception.code, ir.COMPILE_ERR_TAINT_DROP)
        for kind, field, bad in (("law", "dependencies", 1), ("law", "dependencies", "Read"),
                                 ("run_monitor", "monitor_spec", None), ("run_monitor", "monitor_spec", [])):
            extension = json.dumps(json.dumps({field: bad}))
            with self.subTest(field=field, bad=bad), self.assertRaises(ValueError):
                surf.ast_to_bundle(surf.parse_surface(f"{kind} D {{ ir_metadata = {extension} }}"))

    def test_literals_and_bound_boolean_names(self):
        for name, literal in (("True", True), ("False", False)):
            for authored in (literal, {"op": "atom", "name": name}):
                b = bundle({**LAW, "params": {name: "Prop"}, "conclusion": authored, "env": {name: not literal}})
                restored = roundtrip(b)
                self.assertEqual(restored.by_id["L"].conclusion, b.by_id["L"].conclusion)
                holds = literal if type(authored) is bool else not literal
                for version in (b, restored):
                    self.assertEqual(evaluate(version)["verdict"], ir.VERDICT_UNDECIDED_BOUNDED if holds else ir.VERDICT_REFUTED)

    def test_numeric_overlay_and_conflicting_numeric_fields(self):
        cmp = {"op": "lt", "left": 2, "right": 1, "scale_sort": "natOrderedScale"}
        for value in (2, {"op": "const", "value": "2"}):
            b = bundle({**LAW, "conclusion": cmp}, query={"model": {"conclusion": {**cmp, "left": value}}})
            for version in (b, roundtrip(b)):
                self.assertEqual(evaluate(version)["verdict"], ir.VERDICT_REFUTED)
                self.assertEqual(compile_a(version)["verdict"], ir.VERDICT_REFUTED)
        for op in ("num", "const"):
            conflict = {"op": op, "value": 1, "expr": 0}
            with self.assertRaises(ValueError):
                roundtrip(bundle({**LAW, "conclusion": {**cmp, "left": conflict}}))

    def test_query_identity_ambiguity_and_alpha_equivalence(self):
        b = bundle(LAW, {**LAW, "id": "last"})
        restored = roundtrip(b)
        self.assertEqual(restored.query, {})
        self.assertEqual(evaluate(restored)["verdict"], "INVALID_INPUT")
        modules = [surf.bundle_to_ast(bundle(LAW, query={"model": {"env": {"p": x}}})) for x in (True, False, 1)]
        for other in modules[1:]:
            self.assertFalse(surf.alpha_equiv(modules[0], other))
            self.assertFalse(ir.same_ir(surf.alpha_normalize_resolved(surf.resolve_surface(modules[0])),
                                        surf.alpha_normalize_resolved(surf.resolve_surface(other))))
        self.assertTrue(surf.alpha_equiv(modules[0], surf.parse_surface(surf.to_wen(modules[0]))))

    def test_flat_tables_and_pair_evidence(self):
        b = bundle({**SYS, **MODEL}, {**LAW, "conclusion": CLOSED})
        restored = roundtrip(b)
        self.assertEqual(evaluate(restored)["witness"], evaluate(b)["witness"])
        for key in MODEL:
            self.assertEqual(restored.by_id["S"].raw[key], MODEL[key])
        pair = {"kind": "pair", "id": "pair0", "left_sys": "S", "right_sys": "S",
                "interchange_proof": "hI", "right_cancellative_proof": "hRC", "allowed": {"guard": "neutral"},
                "scale_sort": "natOrderedScale"}
        for conclusion in (None, False):
            raw = pair if conclusion is None else {**pair, "conclusion": conclusion}
            orig = bundle(SYS, raw)
            rebuilt = roundtrip(orig)
            self.assertTrue(ir.compile_check_bundle(rebuilt).ok)
            for key in pair:
                self.assertEqual(rebuilt.by_id["pair0"].raw[key], pair[key])
            if conclusion is not None:
                self.assertTrue(ir.same_ir(rebuilt.by_id["pair0"].raw["conclusion"], conclusion, proposition=True))
                for stage in ("refute", "compile"):
                    b_stage = bundle(SYS, raw, stage=stage)
                    rt_stage = roundtrip(b_stage)
                    for version in (b_stage, rt_stage):
                        compiled = compile_a(version)
                        self.assertEqual(compiled["verdict"], "INVALID_INPUT")
                        self.assertIn("conclusion_mismatch",
                                      [row["role"] for row in compiled.get("missing_premises", ())])

    def test_policy_imports_false_body_and_firewalls(self):
        pol = {"kind": "policy", "id": "pi", "imports": "Base", "conclusion": False}
        def rebuild(policy, *decls):
            raw = {"declarations": list(decls), "metadata": {"policies": [policy]}}
            return surf.ast_to_bundle(surf.parse_surface(surf.to_wen(surf.bundle_to_ast(raw))))
        result = rebuild(pol)["metadata"]["policies"][0]
        self.assertEqual(result["imports"], ["Base"])
        self.assertEqual(result["conclusion"], {"op": "bool", "value": False})
        for fields, code in (({"stratum": "S2@V", "V_set": []}, ir.COMPILE_ERR_TAINT_DROP),
                             ({"resolved_ref": "«Read»"}, ir.COMPILE_ERR_READ_IMPORT)):
            with self.assertRaises(surf.SurfaceParseError) as caught:
                rebuild({**pol, **fields}, READ)
            self.assertEqual(caught.exception.code, code)


class Iteration10TargetTests(unittest.TestCase):
    def test_taint_on_implicit_monitor_and_replay_and_compiler_fallback(self):
        b = bundle(MONITOR, {**LAW, "conclusion": CLOSED}, query={"n": 2})
        for report in (evaluate(b), target_b.replay_smt_model(b, MODEL, "refute"), compile_a(b)):
            self.assertEqual((report["verdict"], report["taint"]), (ir.VERDICT_REFUTED, ["V"]))

    def test_modal_bound_names_require_boolean_values(self):
        goal = {"op": "and", "left": {"op": "atom", "name": "false"}, "right": CLOSED}
        law = {**LAW, "conclusion": goal, "params": {"false": "Prop"}}
        for env, verdict in (({}, ir.VERDICT_UNDECIDED_BOUNDED), ({"false": 0}, "INVALID_INPUT"),
                             ({"false": False}, ir.VERDICT_REFUTED)):
            self.assertEqual(evaluate(bundle(law, query={"env": env, **MODEL}))["verdict"], verdict)

    def test_fixed_marker_only_exempts_the_referenced_tables(self):
        for marker in (["Q"], {"Q": [[0, 1]]}):
            b = bundle({**SYS, "fixed_relations": marker, "P": [False, False]}, {**LAW, "conclusion": CLOSED},
                       query={"n": 2}, stage="witness")
            self.assertEqual(evaluate(b)["verdict"], ir.VERDICT_UNDECIDED_BOUNDED)
            self.assertEqual(target_b.replay_smt_model(b, {**MODEL, "P": [False, False]}, "witness")["verdict"],
                             "REJECTED_TAMPER:DEGENERATE_CLOSED_MODEL")
            self.assertIn("p_0", target_b._smt_script(target_b._problem(b), 2, "witness"))
        b = bundle({**SYS, "fixed_relations": {"Q": [[0, 1]]}}, {**LAW, "conclusion": {**CLOSED, "rel": "Q"}},
                   query={"n": 2, "P": [False, False]}, stage="witness")
        self.assertEqual(evaluate(b)["verdict"], ir.VERDICT_WITNESS_FOUND)

    def test_conflicting_goals_and_system_tables(self):
        yes = {"op": "lt", "left": 0, "right": 1}
        no = {**yes, "left": 2}
        for b in (bundle({**SYS, "ops": [yes]}, query={"expr": no}),
                  bundle({**LAW, "conclusion": True}, query={"goal": False}),
                  bundle(query={"expr": True, "model": {"goal": False}})):
            for run in (compile_a, evaluate):
                self.assertEqual(run(b)["verdict"], "INVALID_INPUT")
        owner = {**SYS, "carrier": {"n": 2, "relations": {"R": [[0, 1]]}}}
        for edges, expected in (([[0, 1]], ir.VERDICT_REFUTED), ([[1, 0]], "INVALID_INPUT")):
            b = bundle({**owner, "relations": {"R": edges}}, {**LAW, "conclusion": CLOSED}, query={"P": MODEL["P"]})
            self.assertEqual(evaluate(b)["verdict"], expected)

    def test_parameter_certificate_must_match_the_authored_obligation(self):
        cert = {"law": [[True, True]], "Target": [[True, False]]}
        law = {**LAW, "param_indep_cert": cert, "premises": [False], "conclusion": True}
        for run in (compile_a, evaluate):
            self.assertEqual(run(bundle(law))["verdict"], "INVALID_INPUT")
            good = {**LAW, "param_indep_cert": cert, "premises": [True], "conclusion": {"op": "eq", "left": "v", "right": 0}}
            self.assertEqual(run(bundle(good))["verdict"], ir.VERDICT_REFUTED)
            sibling = {**LAW, "id": "other", "conclusion": True}
            b = bundle(law, sibling, stage="compiler_typecheck", query={"law_id": "other"})
            self.assertEqual(run(b)["verdict"], ir.VERDICT_PASSED_TYPECHECK)

    def test_replay_periphery_delegation(self):
        for field in ({"scale_sort": "realPeriphery"}, {"carrier": {"kind": "Real"}}):
            b = bundle({**SYS, **field}, {**LAW, "conclusion": CLOSED}, query={"system_id": "S"})
            self.assertEqual(target_b.replay_smt_model(b, MODEL, "refute")["verdict"], ir.VERDICT_UNBOUNDED_DELEGATE)

    def test_exact_summary_uses_both_named_tables(self):
        goal = {"op": "exact_summary", "summary": "qGood", "live": "LGood"}
        src = {**SYS, "n": 2, "obs": [0, 0], "live": [[True, False]]}
        for q, live in (([0, 1], [[True, False]]), ([0, 0], [[True, True]])):
            b = bundle({**src, "qGood": q, "LGood": live}, {**LAW, "conclusion": goal}, stage="witness")
            result = evaluate(b)
            self.assertEqual(result["verdict"], ir.VERDICT_WITNESS_FOUND)
            self.assertEqual(result["witness"]["obs"], q)
            self.assertEqual(list(result["witness"]["live"][0]), live[0])

    def test_reading_lock_recomputes_sub_ids(self):
        reads = [{**READ, "id": name, "target_claim_id": name} for name in ("a", "b")]
        child = {"stage": "refute", "declarations": [{**LAW, "conclusion": False}]}
        b = bundle(*reads, stage="reading_lock",
                   query={"sub_ids": ["b"], "obligations": {"b": child},
                          "sub_verdicts": {"a": "WITNESS_FOUND", "b": "WITNESS_FOUND"}})
        self.assertEqual(evaluate(b)["verdict"], ir.VERDICT_CONTESTED_READING)

    def test_registered_premise_shadowing(self):
        for fields in ({"bindings": {"«hR»": "Prop"}}, {"val_obj_decls": [{"id": "«hR»", "stratum": "S1"}]}):
            b = bundle({**LAW, **fields, "premises": [{"op": "atom", "name": "hR"}]},
                       query={"theorem": "quotient_blindness", "law_id": "L"})
            loc = target_a.localize_missing_premises(b)
            self.assertNotIn("hAgree", loc["satisfied_binders"])
            self.assertIn("premise_mismatch", [row["role"] for row in loc["missing_premises"]])

    def test_monitor_source_identity(self):
        system = {**SYS, "carrier": {"kind": "Fin", "n": 2}, "predicates": {"safe": [False, True]}}
        obs = {"kind": "map", "id": "obs", "source": "«S»", "attached_to": "_root_.S", "mapping": [0, 1]}
        mon = {"kind": "run_monitor", "id": "m", "system_id": "S", "obs_map_id": "obs",
               "premise_inventory": ["safe"], "trajectory": [{"state": 0}],
               "monitor_spec": {"mode": "predicate", "premise": "safe"}}
        self.assertEqual(prc_runtime.evaluate_target_c_monitor(bundle(system, obs, mon))["verdict"], ir.VERDICT_REFUTED)

    def test_cli_firewall_verdict_and_exit_code(self):
        for b, code in ((bundle({**LAW, "val_obj_decls": [{"id": "v", "stratum": "S3"}]}), ir.COMPILE_ERR_SMUGGLE),
                        (bundle(READ, LAW, query={"model": {"goal": "Read"}}), ir.COMPILE_ERR_READ_IMPORT)):
            with tempfile.TemporaryDirectory() as td:
                for ext, content in (("json", json.dumps(b.raw)), ("wen", surf.to_wen(surf.bundle_to_ast(b)))):
                    path = Path(td) / ("source." + ext)
                    path.write_text(content, encoding="utf-8")
                    for command in ("parse", "roundtrip"):
                        with self.subTest(ext=ext, command=command), redirect_stdout(io.StringIO()) as out:
                            status = cli.main([command, str(path), "--json", "--no-verify-lean"])
                            report = json.loads(out.getvalue())
                            self.assertEqual((status, report["verdict"]), (ir.verdict_exit_code(code), code))
