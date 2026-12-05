"""Blind PRC2 conformance cases. The checked-in JSON supplies all expected results.

The fixtures use ASCII concept IDs and separate glyph aliases. Math and ASCII
fallback calls name those IDs. Pair indices are type-denoting globals. Register
inputs contain the four additive Scope fields. Valuations use exact integers and tagged Rat values.
An AST-only or manifest-only failure has the empty origin span [0, 0].

The published signatures omit the Phase 4B record fields. This corpus uses
id/params/constructors for 型 and id/params/ret/body/totality for 函. It uses
start_line/start_col/end_line/end_col for the line and scalar-column adapter.

Run from the runtime directory with
python3 -B -O -m unittest discover -s tests -p test_zh_grammar.py
"""

import json
import sys
import unittest
from collections import defaultdict
from dataclasses import fields, is_dataclass, replace
from pathlib import Path
from unittest.mock import patch


RUNTIME = Path(__file__).resolve().parents[1]
GOLDEN = RUNTIME / "guarded_alignment" / "zh_grammar_golden_v1.json"
SURFACES = ("math", "zh", "ascii")
POSITIVES = frozenset(
    "蜜蜂 蜂蜜 牛奶 奶牛 守策 守核 闭集 折限 穿率 穿透 耗尽 补耗 分合 道闭 "
    "道之不动 所不闭 非所闭 无扶即亡 步步 人人 靡不有初".split()
)
EXACT_SPELLINGS = {
    "拟确[L, q]", "exact_summary[L, q]", "通[q, L]", "以 q 确拟 L",
    "ExactSummary(live:=L, summary:=q)",
}


def unique_object(items):
    result = {}
    for key, value in items:
        if key in result:
            raise ValueError(f"Duplicate JSON key {key!r}")
        result[key] = value
    return result


def invalid_constant(token):
    raise ValueError(f"Invalid JSON constant {token!r}")


def reference_json():
    return json.loads(GOLDEN.read_text(encoding="utf-8"),
                      object_pairs_hook=unique_object, parse_constant=invalid_constant)


def reading_key(reading):
    return tuple((part is not None, (part or "").encode("utf-8")) for part in reading)


class IndependentCorpusTests(unittest.TestCase):
    """These checks can run before any implementation is available."""

    @classmethod
    def setUpClass(cls):
        cls.data = reference_json()

    def test_inventory(self):
        self.assertEqual(set(self.data), {"version", "schema_id", "scopes", "cases", "phase4b_hooks"})
        self.assertIs(type(self.data["version"]), int)
        self.assertEqual(self.data["version"], 1)
        self.assertEqual(self.data["schema_id"], "prc-zh-grammar-v1")
        cases = self.data["cases"]
        self.assertEqual(len(cases), len({case["id"] for case in cases}))
        self.assertEqual({c["family"] for c in cases}, {f"F{i}" for i in range(1, 9)})
        self.assertEqual({c["entry"] for c in cases},
                         {"expr", "productive", "register", "lower", "evaluate"})
        core_positives = [c for c in cases if c["family"] == "F8" and c["wasm_pure"]]
        self.assertCountEqual([c["source"] for c in core_positives], POSITIVES)
        self.assertTrue(any(c["host_lean_only"] for c in cases))
        groups = defaultdict(list)
        for case in cases:
            if "alpha_equiv_group" in case:
                groups[case["alpha_equiv_group"]].append(case)
        self.assertTrue(EXACT_SPELLINGS.issubset(c["source"] for c in groups["exact-summary"]))
        for name, members in groups.items():
            with self.subTest(group=name):
                self.assertGreater(len(members), 1)
                for c in members[1:]:
                    self.assertEqual(c["expect"]["ok"]["ast"], members[0]["expect"]["ok"]["ast"])

    def test_wire_records(self):
        for case in self.data["cases"]:
            with self.subTest(case=case["id"]):
                keys = {"id", "family", "scope", "entry", "source", "expected_type",
                        "expect", "wasm_pure", "host_lean_only"}
                if case["entry"] in {"lower", "register", "evaluate"}:
                    keys.add("input")
                if "alpha_equiv_group" in case:
                    keys.add("alpha_equiv_group")
                self.assertEqual(set(case), keys)
                self.assertIn(case["scope"], self.data["scopes"])
                self.assertIs(type(case["wasm_pure"]), bool)
                self.assertIs(type(case["host_lean_only"]), bool)
                self.assertNotEqual(case["wasm_pure"], case["host_lean_only"])
                expect = case["expect"]
                self.assertEqual(len(expect), 1)
                if "error" in expect:
                    error = expect["error"]
                    self.assertEqual(set(error), {"code", "span", "readings"})
                    self.assertTrue(error["code"].startswith("E-"))
                    start, end = error["span"]
                    raw = case["source"].encode("utf-8")
                    self.assertTrue(0 <= start <= end <= len(raw))
                    raw[:start].decode("utf-8")
                    raw[:end].decode("utf-8")
                    self.assertEqual(error["readings"], sorted(error["readings"], key=reading_key))
                elif case["entry"] in {"expr", "productive"}:
                    success = expect["ok"]
                    self.assertEqual(set(success), {"ast", "type", *SURFACES})
                    for surface in SURFACES:
                        self.assertIsInstance(success[surface], str)
                        self.assertTrue(success[surface])
                else:
                    key = {"evaluate": "value", "register": "registered",
                           "lower": "obligation"}[case["entry"]]
                    self.assertEqual(set(expect), {key})

    def test_renaming_preserves_the_entire_scope(self):
        original = self.data["scopes"]["gold"]
        renamed = self.data["scopes"]["renamed"]
        self.assertEqual(set(original), set(renamed))
        for key in original.keys() - {"declarations"}:
            self.assertEqual(original[key], renamed[key])
        originals = {d["id"]: d for d in original["declarations"]}
        replacements = {d["id"]: d for d in renamed["declarations"]}
        self.assertEqual(set(originals), set(replacements))
        substitution = {}
        for name, old in originals.items():
            new = replacements[name]
            self.assertEqual(dict(old, aliases=[]), dict(new, aliases=[]))
            self.assertEqual(len(old["aliases"]), len(new["aliases"]))
            for left, right in zip(old["aliases"], new["aliases"]):
                self.assertEqual(left["namespace"], right["namespace"])
                self.assertEqual(len(left["spelling"]), len(right["spelling"]))
                for a, b in zip(left["spelling"], right["spelling"]):
                    if a.isascii():
                        self.assertEqual(a, b)
                    else:
                        self.assertNotEqual(a, b)
                        self.assertEqual(substitution.setdefault(a, b), b)
        self.assertEqual(len(set(substitution.values())), len(substitution))


class GrammarConformanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if str(RUNTIME) not in sys.path:
            sys.path.insert(0, str(RUNTIME))
        from guarded_alignment import zh_grammar

        cls.api = zh_grammar
        cls.data = zh_grammar.load_golden_json(GOLDEN.read_text(encoding="utf-8"))
        cls.scopes = {name: zh_grammar.scope_from_dict(raw)
                      for name, raw in cls.data["scopes"].items()}

    def test_loading_and_scopes(self):
        self.assertEqual(self.data, reference_json())
        for name, scope in self.scopes.items():
            with self.subTest(scope=name):
                self.assertEqual(self.api.validate_scope(scope), ())
                self.assertEqual(self.api.scope_to_dict(scope), self.data["scopes"][name])

    def test_duplicate_json_keys(self):
        # Use complete otherwise-valid documents. A schema rejection of an
        # unrelated, incomplete object would not exercise duplicate detection.
        raw = json.dumps(self.data, ensure_ascii=False)
        for fragment, duplicate in [
            ('"version": 1', '"version": 1, "version": 1'),
            ('"family": "F1"', '"family": "F1", "family": "F1"'),
        ]:
            with self.subTest(fragment=fragment):
                self.assertIn(fragment, raw)
                with self.assertRaises(ValueError):
                    self.api.load_golden_json(raw.replace(fragment, duplicate, 1))

    def check_outcome(self, result, diagnostic, expect):
        if "error" not in expect:
            self.assertIsNone(diagnostic)
            self.assertIsNotNone(result)
            return
        self.assertIsNone(result)
        self.assertIsNotNone(diagnostic)
        error = expect["error"]
        self.assertEqual(diagnostic.code.value, error["code"])
        self.assertEqual([diagnostic.primary.start_byte, diagnostic.primary.end_byte], error["span"])
        readings = [[c.kind.value, c.witness, c.focus.value if c.focus is not None else None]
                    for c in diagnostic.candidates]
        # Comparing the original order also detects unstable diagnostic ordering.
        self.assertEqual(readings, error["readings"])

    def check_ast(self, actual, wire):
        expected = self.api.expr_from_dict(wire)
        self.assertTrue(self.api.alpha_equiv(actual, expected))
        self.assertEqual(actual, expected)
        self.assertEqual(self.api.expr_to_dict(actual), wire)

    def check_expression(self, case, scope, expected_type):
        result, diag = self.api.elaborate(case["source"], scope, expected_type=expected_type,
                                          entry=case["entry"])
        self.check_outcome(result, diag, case["expect"])
        if result is None:
            return None
        gold = case["expect"]["ok"]
        self.check_ast(result.ast, gold["ast"])
        self.assertEqual(self.api.ty_to_dict(result.ty), gold["type"])
        printers = (self.api.print_math, self.api.print_zh, self.api.print_ascii)
        for surface, printer in zip(SURFACES, printers):
            with self.subTest(surface=surface):
                literal = gold[surface]
                self.assertEqual(getattr(result, surface), literal)
                self.assertEqual(printer(result.ast, scope), literal)
                # The canonical surface must stand on its own in this scope.
                again, diag = self.api.elaborate(literal, scope)
                self.assertIsNone(diag)
                self.assertIsNotNone(again)
                self.check_ast(again.ast, gold["ast"])
                self.assertEqual(self.api.ty_to_dict(again.ty), gold["type"])
                self.assertEqual(printer(again.ast, scope), literal)
        return result.ast

    def check_register(self, case, scope):
        extension = case["input"]
        before = self.data["scopes"][case["scope"]]
        updated, diag = self.api.register_extension(scope, extension)
        self.check_outcome(updated, diag, case["expect"])
        self.assertEqual(self.api.scope_to_dict(scope), before)
        if updated is not None:
            self.assertIs(case["expect"]["registered"], True)
            self.assertEqual(self.api.validate_scope(updated), ())
            after = self.api.scope_to_dict(updated)
            for key, additions in extension.items():
                self.assertCountEqual(after[key], before[key] + additions)

    def check_lower(self, case, scope):
        args = dict(case["input"])
        args["target_obligation"] = self.api.expr_from_dict(args["target_obligation"])
        result, diag = self.api.lower_obligation(case["source"], scope, **args)
        self.check_outcome(result, diag, case["expect"])
        if result is not None:
            self.check_ast(result, case["expect"]["obligation"])

    def check_evaluation(self, case, scope, expected_type):
        parsed, diag = self.api.elaborate(case["source"], scope, expected_type=expected_type)
        self.assertIsNone(diag, "Finite evaluation requires successful elaboration")
        self.assertIsNotNone(parsed)
        value, diag = self.api.evaluate_finite(parsed.ast, scope, case["input"]["valuation"])
        self.check_outcome(value, diag, case["expect"])
        if value is None:
            return
        expected = case["expect"]["value"]
        if type(expected) is bool:
            self.assertIs(value, expected)
        else:
            self.assertEqual(expected["tag"], "Rat")
            self.assertIsInstance(value, self.api.Rat)
            self.assertEqual((value.num, value.den), (expected["num"], expected["den"]))

    def test_all_cases(self):
        groups = {}
        for case in self.data["cases"]:
            with self.subTest(case=case["id"], source=case["source"]):
                scope = self.scopes[case["scope"]]
                raw = case["expected_type"]
                ty = None if raw is None else self.api.ty_from_dict(raw)
                entry = case["entry"]
                if entry in {"expr", "productive"}:
                    tree = self.check_expression(case, scope, ty)
                    if "alpha_equiv_group" in case:
                        self.assertIsNotNone(tree)
                        first = groups.setdefault(case["alpha_equiv_group"], tree)
                        self.assertTrue(self.api.alpha_equiv(first, tree))
                        self.assertEqual(first, tree)
                elif entry == "register":
                    self.check_register(case, scope)
                elif entry == "lower":
                    self.check_lower(case, scope)
                elif entry == "evaluate":
                    self.check_evaluation(case, scope, ty)
                else:
                    self.fail(f"Unknown golden entry {entry!r}")

    def test_limits(self):
        for label, source in [
            ("source bytes", "界" * 349_526),
            ("tokens", "P 且 " * 32_768 + "P"),
            ("nesting", "(" * 257 + "P" + ")" * 257),
            ("decimal digits", "7" * 1025),
        ]:
            with self.subTest(limit=label):
                value, diag = self.api.elaborate(source, self.scopes["logic"])
                self.assertIsNone(value)
                self.assertIsNotNone(diag)
                self.assertEqual(diag.code.value, "E-LIMIT")

    def test_alpha_equivalence_distinguishes_readings(self):
        cases = {c["id"]: c for c in self.data["cases"]}
        for left, right in [
            ("f3-agent", "f3-patient"),
            ("f3-patient", "f3-intersection"),
            ("f3-agent", "f3-intersection"),
            ("f4-not-inside", "f4-not-outside"),
            ("f6-wide-native", "f6-iff-root"),
            ("f6-premises-0", "f6-one-premise-0"),
        ]:
            with self.subTest(left=left, right=right):
                a = self.api.expr_from_dict(cases[left]["expect"]["ok"]["ast"])
                b = self.api.expr_from_dict(cases[right]["expect"]["ok"]["ast"])
                self.assertFalse(self.api.alpha_equiv(a, b))

    def round_trip(self, source, scope, **kwargs):
        result, diagnostic = self.api.elaborate(source, scope, **kwargs)
        self.assertIsNone(diagnostic)
        for surface in SURFACES:
            text = getattr(result, surface)
            parsed, diagnostic = self.api.elaborate(text, scope)
            self.assertIsNone(diagnostic)
            self.assertTrue(self.api.alpha_equiv(parsed.ast, result.ast))
            self.assertEqual(parsed.ty, result.ty)
            self.assertEqual(getattr(parsed, surface), text)
        return result

    def test_nominal_namespaces_require_explicit_edges(self):
        g = self.api
        base = self.scopes["logic"]
        value = replace(base.declarations[0], id="auditValue", kind=g.RoleKind.OTHER,
                        ty=g.NamedTy("Audit.Prop"), aliases=())
        scope = replace(base, declarations=base.declarations + (value,))
        self.assertEqual(g.validate_scope(scope), ())
        for result, diagnostic in (
            g.lower_obligation("auditValue", scope),
            g.elaborate("auditValue ∧ auditValue", scope),
        ):
            self.assertIsNone(result)
            self.assertIsNotNone(diagnostic)
        declared = replace(scope, subtype_edges=(("Audit.Prop", "Other.Prop"), ("Other.Prop", "Prop")))
        _, diagnostic = g.elaborate("auditValue ∧ auditValue", declared)
        self.assertIsNone(diagnostic)

    def test_expected_types_are_closed_and_well_formed(self):
        g = self.api
        for ty in (
            g.NamedTy("Missing"),
            g.IndexTy("Quantity", (g.Term(g.Bound(0)),)),
            g.IndexTy("Quantity", (g.Prop(g.Global("P")),)),
            g.IndexTy("UnknownFamily", (g.Prop(g.Global("P")),)),
            g.FnTy((g.Param(g.RoleSlot.ARG, g.NamedTy("Missing")),), g.NamedTy("Prop")),
        ):
            with self.subTest(ty=ty):
                value, diagnostic = g.elaborate("1", self.scopes["logic"], expected_type=ty)
                self.assertIsNone(value)
                self.assertIn(diagnostic.code.value, ("E-BINDER-TYPE", "E-SCOPE"))

    def test_expected_scale_survives_standalone_printing(self):
        g = self.api
        scope = self.scopes["math"]
        for scale in ("natOrderedScale", "natEqScale"):
            ty = g.IndexTy("Quantity", (g.Term(g.Global(scale)),))
            for source in ("1", "1/2", "1 / 2", "1 + 2"):
                result = self.round_trip(source, scope, expected_type=ty)
                self.assertEqual(result.ty, ty)
                value, diagnostic = g.evaluate_finite(result.ast, scope, {})
                self.assertIsNone(diagnostic)
                self.assertIsInstance(value, g.Rat)

    def test_dependent_inference_strengthens_to_the_outer_context(self):
        scope = self.scopes["math"]
        head = "∀ m : Scale, ∀ f : FnType(arg:=Quantity[m], returns:=Prop), "
        inferred = self.round_trip(head + "∀ x, f(x)", scope)
        explicit = self.round_trip(head + "∀ x : Quantity[m], f(x)", scope)
        self.assertEqual(inferred.ast, explicit.ast)
        # A constraint under another binder must remove both intervening levels.
        deeper = self.round_trip(head + "∀ x, ∀ unused : Live, f(x)", scope)
        written = self.round_trip(head + "∀ x : Quantity[m], ∀ unused : Live, f(x)", scope)
        self.assertEqual(deeper.ast, written.ast)
        recursive = "∀ x, ∀ f : FnType(arg:=Pair[x,x], returns:=Prop), f(x)"
        _, diagnostic = self.api.elaborate(recursive, scope)
        self.assertEqual(diagnostic.code.value, "E-BINDER-TYPE")

    def test_unannotated_quantifiers_consume_each_token_once(self):
        g = self.api
        take = g._Parser.take
        for count in (2, 4, 6, 8, 16, 32):
            with self.subTest(count=count):
                positions = []
                def counted(parser, kind=None):
                    positions.append(parser.i)
                    return take(parser, kind)
                names = [f"x{i}" for i in range(count)]
                source = "".join(f"∀ {name}, " for name in names) + " ∧ ".join(names)
                with patch.object(g._Parser, "take", counted):
                    result, diagnostic = g.elaborate(source, self.scopes["logic"])
                self.assertIsNone(diagnostic)
                self.assertEqual(positions, list(range(5 * count - 1)))
                typed, diagnostic = g.elaborate(result.math, self.scopes["logic"])
                self.assertIsNone(diagnostic)
                self.assertTrue(g.alpha_equiv(typed.ast, result.ast))

    def test_left_spines_print_flat_and_right_groups_survive(self):
        scope = self.scopes["math"]
        source = " +[natOrderedScale] ".join(["1"] * 257)
        value = self.round_trip(source, scope)
        for surface in SURFACES:
            self.assertEqual(getattr(value, surface).count("("), 1)
        for op in ("∧", "∨"):
            for source, groups in [(f"P {op} Q {op} R", 1), (f"P {op} (Q {op} R)", 2)]:
                value = self.round_trip(source, self.scopes["logic"])
                self.assertEqual(value.math.count("("), groups)

    def test_printers_handle_deep_programmatically_constructed_trees(self):
        g = self.api
        expr = g.Prop(g.Global("P"))
        not_fn = g.Term(g.Global("core.not"))
        for _ in range(1600):
            expr = g.Prop(g.Apply(not_fn, (g.Binding(g.RoleSlot.PRED, expr),)))
        for printer, op in ((g.print_math, "¬"), (g.print_zh, "非"), (g.print_ascii, "~")):
            self.assertEqual(printer(expr, self.scopes["logic"]), (op + "(") * 1600 + "P" + ")" * 1600)

    def test_shadowed_directed_operator_uses_qualified_fallback(self):
        g = self.api
        base = self.scopes["math"]
        shadowed = g.Spelling("glyph", "Directed", "core.div", (), (g.RoleSlot.LEFT, g.RoleSlot.RIGHT))
        scope = replace(base, spellings=tuple(shadowed if s.text == "Directed" else s for s in base.spellings))
        value = self.round_trip("自 A 至 B", scope)
        self.assertEqual(value.math, "«core.directed»(src:=A, dst:=B)")
        self.assertEqual(value.ascii, value.math)

    def test_host_dpi_obligation_retains_channel_and_support(self):
        """UmegakiDPI.umegakiRelEnt_dpi_kraus at fixed channel and state parameters."""
        g = self.api
        case = next(c for c in self.data["cases"] if c["id"] == "f8-host-umegaki")
        self.assertTrue(case["host_lean_only"])
        self.assertFalse(case["wasm_pure"])
        scope = self.scopes[case["scope"]]
        node = self.round_trip(case["source"], scope).ast.node
        self.assertIsInstance(node, g.Telescope)
        self.assertEqual(len(node.premises), 1)
        self.assertEqual(node.premises[0].proposition.node.fn.node.id, "SupportLe")
        comparison = node.conclusion.node
        self.assertEqual(comparison.fn.node.id, "core.le")
        scale, left, right = (b.value for b in comparison.bindings)
        self.assertEqual(scale, g.Term(g.Global("realScale")))
        self.assertEqual(left.node.fn.node.id, "RelEnt")
        self.assertEqual(right.node.fn.node.id, "RelEnt")
        for output, original in zip(left.node.bindings, right.node.bindings, strict=True):
            application = output.value.node
            self.assertEqual(application.fn.node.id, "KrausChannel.applyDensity")
            self.assertEqual(application.bindings[0].value, g.Term(g.Global("Φ")))
            self.assertEqual(application.bindings[1].value, original.value)
        _, diagnostic = g.elaborate("Φ(Φ)", scope)
        self.assertEqual(diagnostic.code.value, "E-ROLE-TYPE")

    def test_wire_rejects_proposition_callees_empty_indices_and_unreduced_rationals(self):
        g = self.api
        proposition = {"tag": "Prop", "node": {"tag": "Global", "id": "P"}}
        call = {"tag": "Apply", "fn": proposition,
                "bindings": [{"role": "arg", "value": proposition}]}
        with self.assertRaises(ValueError):
            g.expr_from_dict({"tag": "Prop", "node": call})
        with self.assertRaises(ValueError):
            g.ty_from_dict({"tag": "IndexTy", "family": "Quantity", "indices": []})
        with self.assertRaises(ValueError):
            g.expr_from_dict({"tag": "Term", "node": {"tag": "Rat", "num": "2", "den": "4"}})

    def test_token_disambiguation(self):
        # Entry field names for the explanatory metadata are not part of the API.
        entries = self.api.CANONICAL_TOKEN_DISAMBIGUATION
        self.assertIsInstance(entries, tuple)
        for token in ("而", "非", "不及", "同于", "不逾", "闭", "核", "通", "策", "读"):
            with self.subTest(token=token):
                self.assertTrue(any(token in tuple(getattr(e, f.name) for f in fields(e))
                                    for e in entries))

    def test_cultural_advisories_are_a_side_channel(self):
        spellings = ("自闭", "机心", "守信", "无常", "折足")
        scope = self.scopes["gold"]
        for spelling in spellings:
            with self.subTest(spelling=spelling):
                warnings = self.api.check_cultural_advisories((spelling,))
                self.assertIsInstance(warnings, tuple)
                self.assertTrue(warnings)
                for warning in warnings:
                    self.assertIsInstance(warning, self.api.CulturalAdvisory)
                    self.assertNotIsInstance(warning, self.api.GrammarDiagnostic)
                atom = dict(self.data["scopes"]["gold"]["declarations"][0])
                atom.update(id="advisedAtom", aliases=[{"namespace": "glyph", "spelling": spelling}])
                ext = {"declarations": [atom], "facets": [], "spellings": [], "subtype_edges": []}
                updated, diag = self.api.register_extension(scope, ext)
                self.assertIsNone(diag)
                self.assertIsNotNone(updated)
                result, diag = self.api.elaborate(spelling, updated)
                self.assertIsNone(diag)
                self.assertIsNotNone(result)
                self.check_ast(result.ast, {"tag": "Term", "node": {"tag": "Global", "id": "advisedAtom"}})
                self.assertEqual(result.advisories, warnings)

    def test_byte_span_to_line_col(self):
        source = "中α\n«若β»终"
        # 5 bytes precede LF. «若β» occupies bytes 6..15 and four scalars.
        for span, result in [
            ((3, 5), (1, 2, 1, 3)),
            ((6, 15), (2, 1, 2, 5)),
            ((5, 13), (1, 3, 2, 4)),
            ((18, 18), (2, 6, 2, 6)),
        ]:
            with self.subTest(span=span):
                self.assertEqual(self.api.byte_span_to_line_col(source, self.api.Span(*span)),
                                 dict(zip(("start_line", "start_col", "end_line", "end_col"), result)))

    def test_phase4b_serialization(self):
        hooks = self.data["phase4b_hooks"]
        self.assertIn("InductiveDecl", {h["tag"] for h in hooks})
        self.assertEqual({h["totality"] for h in hooks if h["tag"] == "FunctionDecl"},
                         {"total", "partial"})
        for raw in hooks:
            with self.subTest(declaration=raw["id"]):
                decl = self.api.phase4b_decl_from_dict(raw)
                self.assertIsInstance(decl, {"InductiveDecl": self.api.InductiveDecl,
                                             "FunctionDecl": self.api.FunctionDecl}[raw["tag"]])
                self.assertTrue(is_dataclass(decl))
                if raw["tag"] == "FunctionDecl":
                    self.assertEqual(decl.totality.value, raw["totality"])
                self.assertEqual(self.api.phase4b_decl_to_dict(decl), raw)

    def test_wall3_algebra_roles_strata_and_rule2(self):
        g = self.api
        self.assertEqual(len(g.WALL3_ALGEBRA_SPEC), 8)
        for gen in ("K_1", "K_2", "K_3", "K_4", "K_5", "K_6a", "K_6b", "K_6c"):
            self.assertIn(gen, g.WALL3_ALGEBRA_SPEC)

        # RoleSlot 23 -> 11 -> 8 retraction & lossy 11 -> 8 restoration check
        self.assertEqual(len(g.CggRoleSlot), 11)
        self.assertEqual(len(g.KernelRoleSlot), 8)
        for kr in g.KernelRoleSlot:
            cgg = g.embed_kernel8_to_cgg11(kr)
            self.assertEqual(g.project_cgg11_to_kernel8(cgg), kr)
        for zh_r in g.RoleSlot:
            c11 = g.project_zh23_to_cgg11(zh_r)
            k8 = g.project_zh23_to_kernel8(zh_r)
            self.assertEqual(g.project_cgg11_to_kernel8(c11), k8)
            sub = g.role_sub_tag(c11)
            self.assertEqual(g.restore_role_slot_11(k8, sub), c11)

        # Stratum partial order S1 <= S2 <= S3 + strictly isolated U
        S = g.KernelStratum
        self.assertTrue(g.stratum_le(S.S1, S.S2))
        self.assertTrue(g.stratum_le(S.S2, S.S3))
        self.assertFalse(g.stratum_le(S.S3, S.S1))
        self.assertTrue(g.stratum_le(S.U, S.U))
        self.assertFalse(g.stratum_le(S.U, S.S1))
        self.assertFalse(g.stratum_le(S.S2, S.U))
        self.assertIsNone(g.stratum_join_isolated(S.U, S.S1))
        self.assertEqual(g.stratum_join_isolated(S.U, S.U), S.U)
        self.assertEqual(g.stratum_join_isolated(S.S1, S.S3), S.S3)

        # Rule 2 honest lexicalization: unmapped_yet (如), idiom_drift (T1-T4), 否则, 当 split
        self.assertEqual(g.classify_surface_token_rule2("如")["rule2_tag"], "unmapped_yet")
        self.assertEqual(g.classify_surface_token_rule2("假如")["rule2_tag"], "unmapped_yet_frame")
        self.assertEqual(g.classify_surface_token_rule2("如果")["rule2_tag"], "unmapped_yet_frame")
        self.assertEqual(g.classify_surface_token_rule2("如何")["rule2_tag"], "unmapped_yet_frame")
        for idiom, expected_tag in (("东西", "idiom_drift"), ("马上", "idiom_drift"), ("左右", "idiom_drift_when_approx")):
            info = g.classify_surface_token_rule2(idiom)
            self.assertEqual(info["rule2_tag"], expected_tag)
            self.assertIn("T1", info["criteria"])
        self.assertEqual(g.classify_surface_token_rule2("左右", context_tag="chiral_pair")["rule2_tag"], "compositional")
        self.assertEqual(g.CLASSICAL_REDUCTIONS_WALL3["否则"], ("不", "然", "则"))
        self.assertEqual(g.DANG_THREE_WAY_SPLIT["当[↔]"]["glyph"], "即")
        self.assertEqual(g.DANG_THREE_WAY_SPLIT["当[now]"]["glyph"], "今")
        self.assertEqual(g.DANG_THREE_WAY_SPLIT["当[O]"]["glyph"], "应")
        self.assertEqual(g.CHANG_THREE_WAY_SPLIT["常[恒]"]["stratum"], "S1")
        self.assertEqual(g.CHANG_THREE_WAY_SPLIT["常[频]"]["stratum"], "S2")
        self.assertEqual(g.CHANG_THREE_WAY_SPLIT["常[纲]"]["stratum"], "S3")
        self.assertEqual(g.classify_surface_token_rule2("常")["error_code"], "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY")
        self.assertEqual(g.classify_surface_token_rule2("常", context_tag="常[频]")["rule2_tag"], "chang_split_resolved")

    def test_everyday_temporal_mix_auditor(self):
        g = self.api
        mixed = "过去三年没出过事，现在指标也正常，当继续沿用旧规则，以后必然永远安全"
        rep = g.audit_everyday_temporal_mix(mixed)
        self.assertFalse(rep["ok"])
        self.assertEqual(rep["clause_count"], 4)
        self.assertEqual(rep["time_support"]["diff_subgroup"], "full_v4")
        self.assertEqual(rep["time_support"]["preserved_bits"], 0)
        self.assertTrue(rep["time_support"]["split_required"])
        self.assertTrue(rep["fw1_leap_detected"])
        self.assertTrue(rep["fw2_leap_detected"])
        self.assertEqual([lk["code"] for lk in rep["homograph_leaks"]], ["E-CGG-FW2-DANG-LEAK"])
        self.assertIn("过去三年没出过事", rep["recommended_tracks"]["ji_past_s2"])
        self.assertIn("现在指标也正常", rep["recommended_tracks"]["jin_present_live"])
        self.assertIn("以后必然永远安全", rep["recommended_tracks"]["dao_invariant_s1"])
        self.assertIn("以后必然永远安全", rep["recommended_tracks"]["wei_future_s3"])

        pure_past = g.audit_everyday_temporal_mix("过去三年样本稳定")
        self.assertTrue(pure_past["ok"])
        self.assertEqual(pure_past["time_support"]["atoms"], ["ji"])
        self.assertEqual(pure_past["time_support"]["diff_subgroup"], "trivial")
        self.assertFalse(pure_past["requires_track_split"])

        chang_leak = g.audit_everyday_temporal_mix("系统常保稳定，常理应当如此")
        self.assertFalse(chang_leak["ok"])
        self.assertIn("E-CGG-FW2-CHANG-LEAK", [lk["code"] for lk in chang_leak["homograph_leaks"]])

        # Full 24-slot F5 lexicon coverage & colloquial meta-denial scope
        for ch in ("始", "终", "尽", "先", "后", "早", "晚", "仍", "遂", "待", "再", "渐", "顿", "愈", "永", "恒", "已", "既", "曾", "今", "将", "未", "暂"):
            self.assertIn(ch, g.F5_TEMPORAL_LEXICON)

        fw1_denial = g.audit_everyday_temporal_mix("并非过去三年没出过事以后就必然永远安全")
        self.assertTrue(fw1_denial["ok"])
        self.assertTrue(fw1_denial["fw1_meta_denial"])
        self.assertFalse(fw1_denial["fw1_leap_detected"])
        self.assertEqual(fw1_denial["time_support"]["diff_subgroup"], "full_v4")

        fw2_denial = g.audit_everyday_temporal_mix("不能由现在指标正常推出应当一直不变")
        self.assertTrue(fw2_denial["ok"])
        self.assertTrue(fw2_denial["fw2_meta_denial"])
        self.assertFalse(fw2_denial["fw2_leap_detected"])


if __name__ == "__main__":
    unittest.main()
