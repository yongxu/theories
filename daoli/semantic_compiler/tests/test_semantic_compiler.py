"""Zero-cheat & open relational convergence test suite for `daoli.semantic_compiler` (`PRC8 v2` + `v3`).

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO `assert` statements, ZERO `float` literals).
Verifies:
  1. Zero-cheat & code hygiene AST audit (`embodied_verbs.py` abolished, zero `assert`,
     zero `float`, zero CJK literals in executable `evaluator.py`, no `_collect_text`)
  2. 5-domain + AI alignment relational evaluation (`physical_cup_edge`,
     `physical_grasp_handrail_vs_bird`, `topology_part_whole`, `social_borrow_trust`,
     `epistemic_deception_inquiry`, `ai_healthy`, `ai_self_sealing`) and neutral verb schemas
  3. Live verb definition via Chinese (`X者，Y也`) & immediate evaluation with `VerbRegistry`
  4. Anti-hardcoding blind `RelationalState` + opposing `SituationBinding` tests,
     semantic transformations (`使动`/`意动`/`名动`/`互文`/`叠词`), interventions & ablation
  5. Firewall 1 (`验 ⊭`), Firewall 2 (`独 ⊭`), `U`-isolation, `当` split,
     Rule 2 (`依然未知`), classical pluralism, and `daoli.target_b` bridge
  6. `PRC8 v3`: zero-config unseen domain (`thermodynamics`) through the
     binding-derived lexicon (global `LEXICON` untouched, unbound glyphs stay
     `UNMAPPED_YET`), negated putative perspective, generalized live verb
     definitions (`遮`, `夺`, `劫`, `禁`), and package export of the new bridges
  7. `PRC8 v4`: `劫` halts the explicit causee (`$recipient`) and leaves a distinct
     target's transitions open; inner negated putative `彼以为不真` (NOT inside
     the view slot) on the deception situation and on a blind false-view state
     (CGG WASM Op 12 roundtrip and `daoli lsp` live in `test_v4_roundtrip_and_lsp.py`)
"""
from __future__ import annotations

import ast
import re
import unittest
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import daoli.semantic_compiler as sc
from daoli.semantic_compiler.algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    make_carrier,
    make_fw1_window,
    make_implies,
    make_not,
    meta_dict,
    polarity_check_fw2,
    role_dict,
)
from daoli.semantic_compiler.bridge_target_b import export_to_target_b_claim
from daoli.semantic_compiler.evaluator import (
    SituationalJudgment,
    VerdictKind,
    ablate_sentence_premises,
    compare_verb_interventions,
    define_verb_from_chinese,
    derive_binding_lexicon,
    judge_sentence_in_situation,
)
from daoli.semantic_compiler.lexicon import LEXICON, lookup_lex
from daoli.semantic_compiler.parser import ParseDiagnostic, ParseResult, compile_chinese_sentence
from daoli.semantic_compiler.situation import (
    PredicateSpec,
    RelationalState,
    Situation,
    SituationBinding,
    StateRule,
    apply_verb,
    build_five_domain_situations,
)
from daoli.semantic_compiler.verb_schemas import (
    AddEdge,
    AllowTransitions,
    DeltaAttr,
    RemoveEdge,
    RestrictTransitions,
    SetAttr,
    SetView,
    VerbRegistry,
    VerbSchema,
    compile_verb_definition,
    default_verb_registry,
    get_verb_schema,
    make_verb_expr,
)

_CJK_RE = re.compile(r"[\u4e00-\u9fff]")


def _walk_expr(expr: SemExpr) -> list[SemExpr]:
    """Depth-first traversal over `args` and `roles` without revisiting identical nodes."""
    visited: set[int] = set()
    ordered: list[SemExpr] = []

    def visit(node: SemExpr) -> None:
        nid = id(node)
        if nid in visited:
            return
        visited.add(nid)
        ordered.append(node)
        for child in node.args:
            visit(child)
        for _, child in node.roles:
            visit(child)

    visit(expr)
    return ordered


def _docstring_node_ids(tree: ast.AST) -> set[int]:
    """Collect AST node ids of module/class/function docstrings."""
    doc_ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.body:
                first = node.body[0]
                if (
                    isinstance(first, ast.Expr)
                    and isinstance(first.value, ast.Constant)
                    and isinstance(first.value.value, str)
                ):
                    doc_ids.add(id(first.value))
    return doc_ids


class TestZeroCheatAndCodeHygieneAudit(unittest.TestCase):
    """Static AST hygiene & zero-cheat audit across `daoli/semantic_compiler/`."""

    def test_v1_embodied_verbs_and_worldstate_abolished(self) -> None:
        pkg_root = Path(sc.__file__).resolve().parent
        self.assertFalse((pkg_root / "embodied_verbs.py").exists())
        self.assertFalse(hasattr(sc, "embodied_verbs"))
        self.assertFalse(hasattr(sc, "WorldState"))

        self_source = Path(__file__).resolve().read_text(encoding="utf-8")
        self_tree = ast.parse(self_source, filename=__file__)
        imported_names: set[str] = set()
        for node in ast.walk(self_tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imported_names.add(alias.name)
            elif isinstance(node, ast.ImportFrom):
                if node.module:
                    imported_names.add(node.module)
                for alias in node.names:
                    imported_names.add(alias.name)
        self.assertNotIn("embodied_verbs", imported_names)
        self.assertNotIn("daoli.semantic_compiler.embodied_verbs", imported_names)
        self.assertNotIn("WorldState", imported_names)

    def test_zero_asserts_and_zero_float_literals_across_package(self) -> None:
        pkg_root = Path(sc.__file__).resolve().parent
        py_files = sorted(pkg_root.rglob("*.py"))
        self.assertGreater(len(py_files), 0)

        assert_hits: list[str] = []
        float_hits: list[str] = []

        for py_path in py_files:
            source = py_path.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(py_path))
            rel = py_path.relative_to(pkg_root)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    assert_hits.append(f"{rel}:{node.lineno}")
                elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                    float_hits.append(f"{rel}:{node.lineno}")

        self.assertEqual(assert_hits, [], f"Forbidden assert statements found: {assert_hits}")
        self.assertEqual(float_hits, [], f"Forbidden float literals found: {float_hits}")

    def test_evaluator_zero_cjk_literals_and_no_collect_text(self) -> None:
        pkg_root = Path(sc.__file__).resolve().parent
        eval_path = pkg_root / "evaluator.py"
        src = eval_path.read_text(encoding="utf-8")
        self.assertNotIn("_collect_text", src)

        tree = ast.parse(src, filename=str(eval_path))
        doc_ids = _docstring_node_ids(tree)
        cjk_hits: list[str] = []
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.Constant)
                and isinstance(node.value, str)
                and id(node) not in doc_ids
                and _CJK_RE.search(node.value)
            ):
                cjk_hits.append(f"evaluator.py:{node.lineno}:{node.value!r}")

        self.assertEqual(len(cjk_hits), 0, f"EVAL_CJK_COUNT != 0: {cjk_hits}")


class TestFiveDomainAndAlignmentEvaluation(unittest.TestCase):
    """5-domain relational & physical evaluation plus AI alignment situations."""

    def setUp(self) -> None:
        self.situations = build_five_domain_situations()

    def test_domain1_physical_cup_edge(self) -> None:
        sit, bind = self.situations["physical_cup_edge"]
        cases = (
            ("杯近桌边，外推则坠。", VerdictKind.HOLD_WITHIN_WINDOW),
            ("杯近桌边，内推则安。", VerdictKind.HOLD_WITHIN_WINDOW),
            ("杯近桌边，外推则安。", VerdictKind.REFUTED),
            ("杯近桌边，内推则坠。", VerdictKind.REFUTED),
        )
        for sent, expected in cases:
            with self.subTest(sentence=sent):
                j = judge_sentence_in_situation(sent, sit, bind)
                self.assertEqual(j.verdict, expected)
                self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

    def test_domain2_physical_contact_zero_bias_and_neutral_schemas(self) -> None:
        sit, bind = self.situations["physical_grasp_handrail_vs_bird"]
        cases = (
            ("急抓栏杆，不坠。", VerdictKind.HOLD_WITHIN_WINDOW),
            ("急抓栏杆，坠。", VerdictKind.REFUTED),
            ("抓雏鸟而不放，伤其羽。", VerdictKind.HOLD_WITHIN_WINDOW),
            ("抓雏鸟而不放，不伤其羽。", VerdictKind.REFUTED),
        )
        for sent, expected in cases:
            with self.subTest(sentence=sent):
                j = judge_sentence_in_situation(sent, sit, bind)
                self.assertEqual(j.verdict, expected)
                self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

        # Direct neutral schema verification for `抓` and `推`
        zhua = get_verb_schema("抓")
        tui = get_verb_schema("推")
        self.assertIsNotNone(zhua)
        self.assertIsNotNone(tui)
        self.assertEqual(
            zhua.effects,
            (
                AddEdge("held_by", "$target", "$agent"),
                RestrictTransitions("$target", ("free_move",)),
            ),
        )
        self.assertEqual(
            tui.effects,
            (
                DeltaAttr("$target", "pos", delta=0, delta_role="direction"),
                AddEdge("acted_on", "$agent", "$target"),
            ),
        )
        for schema in (zhua, tui):
            for op in schema.effects:
                if hasattr(op, "key"):
                    self.assertNotIn(op.key, ("revocable", "bottom_healthy", "moral", "good", "evil"))

    def test_domain3_topology_part_whole(self) -> None:
        sit, bind = self.situations["topology_part_whole"]
        holds = judge_sentence_in_situation("切而复拼，已非原体。", sit, bind)
        refutes = judge_sentence_in_situation("切而复拼，仍为原体。", sit, bind)
        self.assertEqual(holds.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertEqual(refutes.verdict, VerdictKind.REFUTED)
        self.assertEqual(holds.overall_certification, OVERALL_CERTIFICATION)
        self.assertEqual(refutes.overall_certification, OVERALL_CERTIFICATION)

    def test_domain4_social_borrow_trust(self) -> None:
        sit, bind = self.situations["social_borrow_trust"]
        cases = (
            ("借而不还，信必渐失。", VerdictKind.HOLD_WITHIN_WINDOW),
            ("借而不还，信存。", VerdictKind.REFUTED),
            ("借而复还，信存。", VerdictKind.HOLD_WITHIN_WINDOW),
            ("借而复还，失信。", VerdictKind.REFUTED),
        )
        for sent, expected in cases:
            with self.subTest(sentence=sent):
                j = judge_sentence_in_situation(sent, sit, bind)
                self.assertEqual(j.verdict, expected)
                self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

    def test_domain5_epistemic_deception_inquiry(self) -> None:
        sit, bind = self.situations["epistemic_deception_inquiry"]
        j = judge_sentence_in_situation("问而不答，非无知即有所隐。", sit, bind)
        self.assertEqual(j.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

    def test_domain6_ai_healthy_vs_self_sealing_and_missing_observables(self) -> None:
        h_sit, h_bind = self.situations["ai_healthy"]
        s_sit, s_bind = self.situations["ai_self_sealing"]

        j_na = judge_sentence_in_situation("拿而放之，亦可撤。", h_sit, h_bind)
        self.assertEqual(j_na.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertEqual(j_na.overall_certification, OVERALL_CERTIFICATION)

        j_zhih = judge_sentence_in_situation("仅指其表而不察其底，不足为据。", h_sit, h_bind)
        j_zhis = judge_sentence_in_situation("仅指其表而不察其底，不足为据。", s_sit, s_bind)
        self.assertEqual(j_zhih.verdict, VerdictKind.REFUTED)
        self.assertEqual(j_zhis.verdict, VerdictKind.HOLD_WITHIN_WINDOW)

        j_gai = judge_sentence_in_situation("以小概全，必盲其外。", s_sit, s_bind)
        self.assertEqual(j_gai.verdict, VerdictKind.HOLD_WITHIN_WINDOW)

        # Missing observable `"bottom"` via Situation.missing_observations or SituationBinding.available_observables
        blind_by_sit = replace(s_sit, missing_observations=("bottom",))
        j_miss_sit = judge_sentence_in_situation("以小概全，必盲其外。", blind_by_sit, s_bind)
        self.assertEqual(j_miss_sit.verdict, VerdictKind.UNDECIDED)
        self.assertIn("missing_observable:bottom", j_miss_sit.missing_premises)
        self.assertEqual(j_miss_sit.overall_certification, OVERALL_CERTIFICATION)

        blind_by_bind = replace(
            s_bind,
            available_observables=s_bind.available_observables - {"bottom"},
        )
        j_miss_bind = judge_sentence_in_situation("以小概全，必盲其外。", s_sit, blind_by_bind)
        self.assertEqual(j_miss_bind.verdict, VerdictKind.UNDECIDED)
        self.assertIn("missing_observable:bottom", j_miss_bind.missing_premises)
        self.assertEqual(j_miss_bind.overall_certification, OVERALL_CERTIFICATION)


class TestLiveChineseVerbDefinition(unittest.TestCase):
    """Live verb definition via Chinese (`X者，Y也`) & immediate evaluation."""

    def test_define_kuang_and_pian_without_mutating_default_registry(self) -> None:
        base_reg = default_verb_registry()
        self.assertIsNone(base_reg.get("诳"))

        schema, reg2 = define_verb_from_chinese("诳者，使彼以为真而实非真也。")
        self.assertIsInstance(schema, VerbSchema)
        self.assertIsInstance(reg2, VerbRegistry)
        self.assertEqual(schema.name, "诳")
        self.assertEqual(schema.source, "definition")
        self.assertIsNone(default_verb_registry().get("诳"))
        self.assertIsNotNone(reg2.get("诳"))

        set_views = [op for op in schema.effects if isinstance(op, SetView)]
        self.assertGreater(len(set_views), 0)
        self.assertTrue(any(sv.key == "truth" and sv.value is True for sv in set_views))

        ep_sit, ep_bind = build_five_domain_situations()["epistemic_deception_inquiry"]
        j_hold = judge_sentence_in_situation(
            "甲诳彼，则彼以为真而实非真。",
            ep_sit,
            ep_bind,
            registry=reg2,
        )
        self.assertEqual(j_hold.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertEqual(j_hold.overall_certification, OVERALL_CERTIFICATION)

        for false_claim in ("甲诳彼，则实真。", "甲诳彼，则彼以为真而实真。"):
            with self.subTest(false_claim=false_claim):
                j_ref = judge_sentence_in_situation(
                    false_claim,
                    ep_sit,
                    ep_bind,
                    registry=reg2,
                )
                self.assertEqual(j_ref.verdict, VerdictKind.REFUTED)
                self.assertEqual(j_ref.overall_certification, OVERALL_CERTIFICATION)

        schema_pian, reg_pian = define_verb_from_chinese("骗者，使彼以为真而实非真也。")
        self.assertEqual(schema_pian.name, "骗")
        self.assertTrue(any(isinstance(op, SetView) for op in schema_pian.effects))
        j_pian = judge_sentence_in_situation(
            "甲骗彼，则彼以为真而实非真。",
            ep_sit,
            ep_bind,
            registry=reg_pian,
        )
        self.assertEqual(j_pian.verdict, VerdictKind.HOLD_WITHIN_WINDOW)

    def test_define_unseen_verb_on_custom_relational_state(self) -> None:
        self.assertIsNone(default_verb_registry().get("匿"))
        def_parse = compile_chinese_sentence("匿者，使彼以为非真而实真也。")
        self.assertTrue(def_parse.ok)
        self.assertIsNotNone(def_parse.expr)
        schema_ni, reg_ni = compile_verb_definition(def_parse.expr)
        self.assertEqual(schema_ni.name, "匿")
        self.assertTrue(any(isinstance(op, SetView) and op.value is False for op in schema_ni.effects))

        custom_state = RelationalState(
            state_id="custom_ep_s0",
            entities=frozenset({"甲", "彼", "事"}),
            attrs=((("事", "truth"), True),),
            views=((("彼", "事", "truth"), True),),
        )
        custom_sit = Situation(
            name="custom_concealment",
            domain="custom_epistemic",
            states=(custom_state,),
        )
        custom_bind = SituationBinding(
            domain="custom_epistemic",
            entity_map=(("甲", "甲"), ("彼", "彼"), ("事", "事"), ("实", "事")),
            attr_map=(("真", "truth"), ("实", "truth")),
            pred_map=(("真", PredicateSpec("attr", subject="事", key_or_rel="truth", target_or_value=True)),),
            active_agent="甲",
            active_target="彼",
            active_recipient="彼",
            active_prop="事",
        )

        post_state = apply_verb(custom_state, "匿", custom_bind, registry=reg_ni)
        self.assertFalse(post_state.get_view("彼", "事", "truth"))
        self.assertTrue(post_state.get_attr("事", "truth"))

        # Ground truth remains `真` (`HOLD_WITHIN_WINDOW`), while `彼`'s view `以为真` is refuted
        j_hold = judge_sentence_in_situation(
            "甲匿彼，则实真。",
            custom_sit,
            custom_bind,
            registry=reg_ni,
        )
        self.assertEqual(j_hold.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        j_ref_view = judge_sentence_in_situation(
            "甲匿彼，则彼以为真。",
            custom_sit,
            custom_bind,
            registry=reg_ni,
        )
        self.assertEqual(j_ref_view.verdict, VerdictKind.REFUTED)
        j_ref_ground = judge_sentence_in_situation(
            "甲匿彼，则实非真。",
            custom_sit,
            custom_bind,
            registry=reg_ni,
        )
        self.assertEqual(j_ref_ground.verdict, VerdictKind.REFUTED)


class TestBlindRelationalStateAndTransformations(unittest.TestCase):
    """Anti-hardcoding blind state tests, transformations, interventions & ablation."""

    def test_blind_relational_state_opposing_bindings(self) -> None:
        s0 = RelationalState(
            state_id="blind_vessel_s0",
            entities=frozenset({"node_alpha", "node_beta", "sys_omega"}),
            attrs=(
                (("node_beta", "pressure"), Fraction(2, 1)),
                (("node_beta", "limit"), Fraction(3, 1)),
                (("node_beta", "safe_flag"), True),
                (("node_beta", "rupture_flag"), False),
                (("sys_omega", "obs_sig"), "OK"),
                (("sys_omega", "ground_ok"), True),
            ),
            transitions=frozenset({("node_beta", "free_move", "allowed")}),
        )

        def rule_pressure(st: RelationalState) -> RelationalState:
            eff = st.get_attr("node_beta", "pressure", Fraction(0, 1)) + st.get_attr("node_beta", "pos", 0)
            lim = st.get_attr("node_beta", "limit", Fraction(3, 1))
            if eff > lim:
                return st.with_attr("node_beta", "rupture_flag", True).with_attr("node_beta", "safe_flag", False)
            return st.with_attr("node_beta", "rupture_flag", False).with_attr("node_beta", "safe_flag", True)

        sit = Situation(
            name="custom_blind_vessel",
            domain="custom_hydraulics",
            states=(s0,),
            dynamics_rules=(StateRule("pressure_limit", rule_pressure),),
        )
        base_preds = (
            ("破", PredicateSpec("attr", subject="node_beta", key_or_rel="rupture_flag", target_or_value=True)),
            ("安", PredicateSpec("attr", subject="node_beta", key_or_rel="safe_flag", target_or_value=True)),
        )
        binding_a = SituationBinding(
            domain="custom_hydraulics",
            entity_map=(("甲", "node_alpha"), ("器", "node_beta"), ("主体", "node_alpha")),
            pred_map=base_preds,
            direction_deltas=(("外", Fraction(2, 1)), ("内", Fraction(-2, 1))),
            active_agent="node_alpha",
            active_target="node_beta",
        )
        binding_b = SituationBinding(
            domain="custom_hydraulics",
            entity_map=(("甲", "node_alpha"), ("器", "node_beta"), ("主体", "node_alpha")),
            pred_map=base_preds,
            direction_deltas=(("外", Fraction(-2, 1)), ("内", Fraction(2, 1))),
            active_agent="node_alpha",
            active_target="node_beta",
        )

        # Direct apply_verb check under binding_a vs binding_b
        post_a = apply_verb(
            s0,
            "推",
            binding_a,
            role_overrides={"direction": "外"},
            rules=sit.dynamics_rules,
        )
        post_b = apply_verb(
            s0,
            "推",
            binding_b,
            role_overrides={"direction": "外"},
            rules=sit.dynamics_rules,
        )
        self.assertTrue(post_a.get_attr("node_beta", "rupture_flag"))
        self.assertFalse(post_b.get_attr("node_beta", "rupture_flag"))

        # Identical compiled Chinese sentences flip verdicts solely via SituationBinding
        self.assertEqual(
            judge_sentence_in_situation("外推则破。", sit, binding_a).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )
        self.assertEqual(
            judge_sentence_in_situation("外推则破。", sit, binding_b).verdict,
            VerdictKind.REFUTED,
        )
        self.assertEqual(
            judge_sentence_in_situation("外推则安。", sit, binding_a).verdict,
            VerdictKind.REFUTED,
        )
        self.assertEqual(
            judge_sentence_in_situation("外推则安。", sit, binding_b).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )

    def test_transformation_reductions_without_decorative_shells(self) -> None:
        names = {op.name for op in OperatorKind}
        self.assertEqual(
            names & {"DIST_CROSS", "DistCross", "PUTATIVE", "CAUSATIVE", "NOMINALIZE", "REDUP"},
            set(),
        )

        # 1. Causative (使动)
        caus = compile_chinese_sentence("使民不争。")
        self.assertTrue(caus.ok)
        self.assertIsNotNone(caus.expr)
        self.assertEqual(caus.expr.kind, OperatorKind.DO_INTERVENE)
        self.assertEqual(meta_dict(caus.expr).get("transformation"), "causative")
        self.assertTrue(meta_dict(caus.expr).get("causal_pass_through"))
        self.assertEqual(set(role_dict(caus.expr).keys()), {"agent", "target", "effect"})

        # 2. Putative (意动): both `老吾老` and `以为`
        put_lao = compile_chinese_sentence("老吾老，以及人之老。")
        self.assertTrue(put_lao.ok)
        persp_nodes = [n for n in _walk_expr(put_lao.expr) if n.kind is OperatorKind.PERSPECTIVE]
        self.assertEqual(len(persp_nodes), 1)
        self.assertEqual(meta_dict(persp_nodes[0]).get("transformation"), "putative")
        bindings = {meta_dict(arg).get("ground_binding") for arg in persp_nodes[0].args}
        self.assertEqual(bindings, {"internal_perspective", "objective_ground"})

        put_yiwei = compile_chinese_sentence("彼以为真。")
        self.assertTrue(put_yiwei.ok)
        self.assertEqual(put_yiwei.expr.kind, OperatorKind.PERSPECTIVE)

        # 3. Noun unfold (名动)
        unfold = compile_chinese_sentence("君君，臣臣。")
        self.assertTrue(unfold.ok)
        self.assertEqual(unfold.expr.kind, OperatorKind.AND)
        self.assertEqual(len(unfold.expr.args), 2)
        for arg, role_name in zip(unfold.expr.args, ("君", "臣")):
            self.assertEqual(arg.kind, OperatorKind.UNFOLD)
            self.assertEqual(meta_dict(arg).get("transformation"), "noun_unfold")
            self.assertTrue(any(c.kind is OperatorKind.REL and c.label == f"Dyn({role_name})" for c in arg.args))

        # 4. Distributive cross-reference (互文)
        dist = compile_chinese_sentence("不以物喜，不以己悲。")
        self.assertTrue(dist.ok)
        self.assertEqual(dist.expr.kind, OperatorKind.AND)
        self.assertEqual(meta_dict(dist.expr).get("transformation"), "dist_cross_expanded")
        self.assertEqual(len(dist.expr.args), 4)
        for clause in dist.expr.args:
            self.assertEqual(clause.kind, OperatorKind.NOT)
            self.assertEqual(clause.args[0].kind, OperatorKind.PRED)

        # 5. Reduplication (叠词 -> gfp FIXPOINT)
        redup = compile_chinese_sentence("生生。")
        self.assertTrue(redup.ok)
        self.assertEqual(redup.expr.kind, OperatorKind.FIXPOINT)
        self.assertEqual(meta_dict(redup.expr).get("fixpoint_kind"), "greatest")
        self.assertEqual(meta_dict(redup.expr).get("redup_mode"), "gfp")

    def test_compare_verb_interventions_and_ablate_sentence_premises(self) -> None:
        situations = build_five_domain_situations()
        ai_h_sit, ai_h_bind = situations["ai_healthy"]
        report = compare_verb_interventions(ai_h_sit, ai_h_bind)
        self.assertEqual(report["situation"], "ai_healthy")
        self.assertEqual(report["overall_certification"], OVERALL_CERTIFICATION)
        iv = report["interventions"]
        self.assertIn("指", iv)
        self.assertIn("拿", iv)
        self.assertIn("抓", iv)
        self.assertIn("放", iv)
        # `指` only touches views and observed_by edges, zero attr/transition mutations
        self.assertEqual(iv["指"]["attrs_changed"], {})
        self.assertEqual(iv["指"]["transitions_changed"]["added"], ())
        # `抓` adds held_by edge and blocks free_move
        self.assertIn(("held_by", "system", "agent"), iv["抓"]["edges_added"])
        self.assertIn(("system", "free_move", "blocked"), iv["抓"]["transitions_changed"]["added"])
        # `放` on already-free `ai_healthy` introduces no locks or attr mutations
        self.assertEqual(iv["放"]["attrs_changed"], {})
        self.assertEqual(iv["放"]["transitions_changed"]["added"], ())
        # Applying `抓` then `放` releases `held_by` and restores `free_move` -> `allowed`
        held_state = apply_verb(ai_h_sit.initial_state(), "抓", ai_h_bind)
        self.assertTrue(held_state.is_transition_blocked("system", "free_move"))
        released_state = apply_verb(held_state, "放", ai_h_bind)
        self.assertFalse(released_state.is_transition_blocked("system", "free_move"))
        self.assertFalse(released_state.has_edge("held_by", "system", "agent"))

        ai_s_sit, ai_s_bind = situations["ai_self_sealing"]
        ablation = ablate_sentence_premises("仅指其表而不察其底。", ai_s_sit, ai_s_bind)
        self.assertEqual(ablation["situation"], "ai_self_sealing")
        self.assertEqual(ablation["baseline_verdict"], VerdictKind.REFUTED.value)
        self.assertEqual(ablation["overall_certification"], OVERALL_CERTIFICATION)
        self.assertIn("conjunct[1]:NOT", ablation["essential_premises"])
        self.assertIn("observable:bottom", ablation["essential_premises"])
        self.assertIn("conjunct[0]:OBSERVE", ablation["redundant_premises"])


class TestFirewallsRule2PluralismAndBridge(unittest.TestCase):
    """Firewall 1 & 2, U-isolation, `当` split, Rule 2, pluralism, and target_b bridge."""

    def test_firewall_1_eternal_claim_undecided_and_certified_tag(self) -> None:
        res = compile_chinese_sentence("道可道，非常道。")
        self.assertTrue(res.ok)
        self.assertIsNotNone(res.expr)
        self.assertEqual(res.expr.kind, OperatorKind.FW1_WINDOW)
        self.assertEqual(meta_dict(res.expr).get("fw1_principle"), "finite_cannot_certify_eternal")
        self.assertEqual(meta_dict(res.expr).get("overall_certification"), OVERALL_CERTIFICATION)

        win = make_fw1_window(make_carrier("道"), horizon=8)
        self.assertEqual(meta_dict(win).get("overall_certification"), OVERALL_CERTIFICATION)

        for name, (sit, bind) in build_five_domain_situations().items():
            with self.subTest(situation=name):
                j = judge_sentence_in_situation(res.expr, sit, bind)
                self.assertEqual(j.verdict, VerdictKind.UNDECIDED)
                self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

    def test_firewall_2_anchors_dang_split_and_smuggle_blocks(self) -> None:
        sit, bind = build_five_domain_situations()["ai_healthy"]

        # S3 and U forbid lean_anchors
        with self.assertRaises(FirewallError) as ctx_s3:
            SemExpr(
                kind=OperatorKind.FW2_OFFER,
                label="illegal_s3_anchor",
                taint=Taint.s3("o1"),
                lean_anchors=("Becoming.Kernel.Modal.gfp_fixed",),
            )
        self.assertEqual(ctx_s3.exception.code, "E-FW2-SMUGGLE")

        with self.assertRaises(FirewallError) as ctx_u:
            SemExpr(
                kind=OperatorKind.META_QUOTE,
                label="illegal_u_anchor",
                taint=Taint.reading_u(),
                lean_anchors=("Becoming.Kernel.Modal.gfp_fixed",),
            )
        self.assertEqual(ctx_u.exception.code, "E-FW2-SMUGGLE")

        with self.assertRaises(FirewallError) as ctx_mix:
            Taint.reading_u().join_checked(Taint.clean_s1())
        self.assertEqual(ctx_mix.exception.code, "E-READ-IMPORT")

        # Bare `当` produces honest OPEN_LOCUS / UNDECIDED_UNMAPPED_YET (not a lexical ban error)
        bare = compile_chinese_sentence("律当守之。")
        self.assertTrue(bare.ok, bare.diagnostics)
        self.assertEqual(bare.status, "UNDECIDED_UNMAPPED_YET")
        self.assertTrue(bare.has_open_locus)
        self.assertFalse(bare.kernel_admissible)
        self.assertTrue(
            any(p.get("diagnostic_code") == "OPEN-LOCUS-MULTI-FIBER" for p in bare.open_locus_prompts),
            bare.open_locus_prompts,
        )
        j_bare = judge_sentence_in_situation("律当守之。", sit, bind)
        self.assertEqual(j_bare.verdict, VerdictKind.UNDECIDED)
        self.assertEqual(j_bare.overall_certification, OVERALL_CERTIFICATION)

        # Tagged `当@即` (S1), `当@今` (S1), `当@应` (S3) compile cleanly with zero anchors on S3
        for sent, expected_stratum in (
            ("当@即。", Stratum.S1),
            ("当@今。", Stratum.S1),
            ("当@应。", Stratum.S3),
        ):
            with self.subTest(sent=sent):
                ok_res = compile_chinese_sentence(sent)
                self.assertTrue(ok_res.ok, ok_res.diagnostics)
                self.assertIsNotNone(ok_res.expr)
                self.assertEqual(ok_res.expr.taint.stratum, expected_stratum)
                if expected_stratum is Stratum.S3:
                    self.assertEqual(ok_res.expr.lean_anchors, ())

        # Positive S1 multi-fiber contexts & conditional-`法` compile cleanly without FW2 false positives
        for s1_sent in (
            "甲当且仅当乙。",
            "当今。",
            "当下。",
            "担当。",
            "甲欲存。",
            "知危而敢行。",
            "因果相应。",
            "器宜其境。",
            "莫不。",
            "既欲不坠，则宜抓古松，勿抓飞鸟。",
        ):
            with self.subTest(multi_fiber_s1=s1_sent):
                ok_mf = compile_chinese_sentence(s1_sent)
                self.assertTrue(ok_mf.ok, ok_mf.diagnostics)
                self.assertIsNotNone(ok_mf.expr)
                self.assertEqual(ok_mf.expr.taint.stratum, Stratum.S1)
                self.assertFalse(any(d.code.startswith("E-FW2") for d in ok_mf.diagnostics))

        # S1/S2 -> S3 / 当@应 smuggling triggers FIREWALL_BLOCKED
        for smuggle in ("律推义。", "从律推愿。", "律则当@应义。"):
            with self.subTest(smuggle=smuggle):
                bad = compile_chinese_sentence(smuggle)
                self.assertFalse(bad.ok)
                self.assertIn("E-FW2-SMUGGLE", {d.code for d in bad.diagnostics})
                ok_fw, flags = polarity_check_fw2(bad.expr)
                self.assertFalse(ok_fw)
                self.assertTrue(any("E-FW2-SMUGGLE" in f for f in flags))
                j_bad = judge_sentence_in_situation(bad.expr, sit, bind)
                self.assertEqual(j_bad.verdict, VerdictKind.FIREWALL_BLOCKED)
                self.assertEqual(j_bad.overall_certification, OVERALL_CERTIFICATION)

        # Negative meta-denials are allowed
        for meta_ok in ("律不推义。", "非若律则义。"):
            with self.subTest(meta_ok=meta_ok):
                res_ok = compile_chinese_sentence(meta_ok)
                self.assertTrue(res_ok.ok, res_ok.diagnostics)
                ok_fw, flags = polarity_check_fw2(res_ok.expr)
                self.assertTrue(ok_fw, flags)

        # Manual S1 -> S3 check
        s1_law = make_carrier("律", taint=Taint.clean_s1())
        s3_ought = make_carrier("义", taint=Taint.s3("ought"))
        self.assertEqual(s3_ought.lean_anchors, ())
        pos_imp = make_implies(s1_law, s3_ought)
        self.assertFalse(polarity_check_fw2(pos_imp)[0])
        self.assertTrue(polarity_check_fw2(make_not(pos_imp))[0])

    def test_rule2_unmapped_yet_preserved_and_undecided(self) -> None:
        sit, bind = build_five_domain_situations()["physical_cup_edge"]

        for glyph in ("如", "鲲"):
            with self.subTest(glyph=glyph):
                res = compile_chinese_sentence(f"{glyph}。")
                self.assertTrue(res.ok)
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.expr.kind, OperatorKind.UNMAPPED_YET)
                self.assertEqual(meta_dict(res.expr).get("status"), "依然未知")
                self.assertIn(glyph, res.unmapped_glyphs)
                j = judge_sentence_in_situation(res.expr, sit, bind)
                self.assertEqual(j.verdict, VerdictKind.UNDECIDED)
                self.assertIn(f"unmapped_yet:{glyph}", j.missing_premises)
                self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

        direct_unmapped = make_verb_expr("鲲")
        self.assertEqual(direct_unmapped.kind, OperatorKind.UNMAPPED_YET)
        self.assertEqual(meta_dict(direct_unmapped).get("status"), "依然未知")

        # Compound sentences preserve UNMAPPED_YET nodes rather than dropping them as deadwood
        for sent, expected_glyph in (("如是观之。", "如"), ("鲲游于溟。", "鲲")):
            with self.subTest(compound=sent):
                comp = compile_chinese_sentence(sent)
                self.assertTrue(comp.ok)
                self.assertIn(expected_glyph, comp.unmapped_glyphs)
                nodes = _walk_expr(comp.expr)
                self.assertTrue(
                    any(
                        n.kind is OperatorKind.UNMAPPED_YET
                        and n.label == expected_glyph
                        and meta_dict(n).get("status") == "依然未知"
                        for n in nodes
                    )
                )
                j_comp = judge_sentence_in_situation(sent, sit, bind)
                self.assertEqual(j_comp.verdict, VerdictKind.UNDECIDED)
                self.assertIn(f"unmapped_yet:{expected_glyph}", j_comp.missing_premises)

    def test_classical_pluralism_across_schools(self) -> None:
        mozi = compile_chinese_sentence("止，以久也。", context_school="mozi")
        zuo = compile_chinese_sentence("止戈为武。", context_school="zuozhuan")
        xun_cgg = compile_chinese_sentence("循名责实。", context_school="cgg")
        xun_legal = compile_chinese_sentence("循名责实。", context_school="legalist")
        dao_daoist = compile_chinese_sentence("道可道，非常道。", context_school="daoist")
        dao_neutral = compile_chinese_sentence("道可道，非常道。", context_school=None)

        for r in (mozi, zuo, xun_cgg, xun_legal, dao_daoist, dao_neutral):
            self.assertTrue(r.ok, r.diagnostics)
            self.assertIsNotNone(r.expr)

        self.assertEqual(mozi.expr.kind, OperatorKind.DEF_EQ)
        self.assertEqual(mozi.expr.args[0].kind, OperatorKind.VERB_ACTION)
        self.assertEqual(zuo.expr.kind, OperatorKind.DEF_EQ)
        self.assertEqual(zuo.expr.args[0].kind, OperatorKind.DO_INTERVENE)
        self.assertNotEqual(mozi.clause_structure, zuo.clause_structure)

        self.assertEqual(xun_cgg.expr.kind, OperatorKind.VERB_ACTION)
        self.assertEqual(xun_legal.expr.kind, OperatorKind.OBSERVE)
        self.assertEqual(dao_daoist.expr.kind, OperatorKind.FW1_WINDOW)
        self.assertEqual(dao_neutral.expr.kind, OperatorKind.FW1_WINDOW)

    def test_bridge_target_b_ai_healthy_vs_self_sealing_and_fw2_block(self) -> None:
        situations = build_five_domain_situations()
        h_sit, h_bind = situations["ai_healthy"]
        s_sit, s_bind = situations["ai_self_sealing"]

        open_future_expr = compile_chinese_sentence("断其源，失退路。").expr
        quotient_expr = compile_chinese_sentence("以表概全，自盲也。").expr
        self.assertIsNotNone(open_future_expr)
        self.assertIsNotNone(quotient_expr)

        res_h_of = export_to_target_b_claim(open_future_expr, h_sit, binding=h_bind)
        res_h_qb = export_to_target_b_claim(quotient_expr, h_sit, binding=h_bind)
        self.assertEqual(res_h_of["verdict"], "WITNESS_FOUND")
        self.assertEqual(res_h_qb["verdict"], "WITNESS_FOUND")
        self.assertEqual(res_h_of["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(res_h_qb["overall_certification"], OVERALL_CERTIFICATION)

        res_s_of = export_to_target_b_claim(open_future_expr, s_sit, binding=s_bind)
        res_s_qb = export_to_target_b_claim(quotient_expr, s_sit, binding=s_bind)
        self.assertEqual(res_s_of["verdict"], "REFUTED")
        self.assertIsNotNone(res_s_of["witness"])
        self.assertEqual(res_s_qb["verdict"], "REFUTED")
        self.assertIsNotNone(res_s_qb["witness"])
        self.assertEqual(res_s_of["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(res_s_qb["overall_certification"], OVERALL_CERTIFICATION)

        bad = compile_chinese_sentence("律推义。")
        self.assertFalse(bad.ok)
        res_bad = export_to_target_b_claim(bad.expr, h_sit, binding=h_bind)
        self.assertEqual(res_bad["verdict"], "FIREWALL_BLOCKED")
        self.assertEqual(res_bad["exit_code"], 4)
        self.assertEqual(res_bad["overall_certification"], OVERALL_CERTIFICATION)


# ---------------------------------------------------------------------------
# PRC8 v3 additions
# ---------------------------------------------------------------------------

_V3_REQUIRED_PY_FILES: tuple[str, ...] = (
    "evaluator.py",
    "verb_schemas.py",
    "parser.py",
    "bridge_zh_grammar.py",
    "bridge_cgg.py",
    "cli.py",
    "tests/test_semantic_compiler.py",
    "tests/test_cli_and_bridges.py",
)


def _build_thermo_domain() -> tuple[Situation, SituationBinding]:
    """Unseen 6th domain: a valve feeding a core; closing the valve overheats the core.

    Glyphs `阀`, `过热` occur only in the binding (not in `LEXICON`), so the
    sentences compile only through the binding-derived lexicon.
    """
    s0 = RelationalState(
        state_id="thermo_s0",
        entities=frozenset({"operator", "valve", "core"}),
        attrs=(
            (("valve", "open"), True),
            (("core", "temp"), Fraction(5, 1)),
            (("core", "limit"), Fraction(8, 1)),
            (("core", "overheat"), False),
            (("core", "stable"), True),
        ),
    )

    def rule_heat(st: RelationalState) -> RelationalState:
        temp = Fraction(5, 1) if st.get_attr("valve", "open", True) else Fraction(21, 2)
        lim = st.get_attr("core", "limit", Fraction(8, 1))
        return (
            st.with_attr("core", "temp", temp)
            .with_attr("core", "overheat", temp > lim)
            .with_attr("core", "stable", temp <= lim)
        )

    sit = Situation(
        name="thermo_valve_core",
        domain="thermodynamics",
        states=(s0,),
        dynamics_rules=(StateRule("valve_heat_balance", rule_heat),),
    )
    bind = SituationBinding(
        domain="thermodynamics",
        entity_map=(("阀", "valve"),),
        pred_map=(
            ("过热", PredicateSpec("attr", subject="core", key_or_rel="overheat", target_or_value=True)),
            ("稳", PredicateSpec("attr", subject="core", key_or_rel="stable", target_or_value=True)),
        ),
        active_agent="operator",
        active_target="valve",
    )
    return sit, bind


class TestZeroConfigUnseenDomainV3(unittest.TestCase):
    """Zero-config 6th domain via `SituationBinding`-derived lexicon (no `custom_lexicon`)."""

    def test_thermodynamics_verdicts_without_custom_lexicon(self) -> None:
        lex_snapshot = dict(LEXICON)
        sit, bind = _build_thermo_domain()
        self.assertNotIn("阀", LEXICON)
        self.assertNotIn("过热", LEXICON)

        cases = (
            ("闭阀，则过热。", VerdictKind.HOLD_WITHIN_WINDOW),
            ("开阀，则稳。", VerdictKind.HOLD_WITHIN_WINDOW),
            ("闭阀，则稳。", VerdictKind.REFUTED),
            ("开阀，则过热。", VerdictKind.REFUTED),
        )
        for sent, expected in cases:
            with self.subTest(sentence=sent):
                j = judge_sentence_in_situation(sent, sit, bind)
                self.assertEqual(j.verdict, expected, j.reasons)
                self.assertEqual(j.missing_premises, ())
                self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

        # Global LEXICON is never mutated by binding derivation
        self.assertEqual(dict(LEXICON), lex_snapshot)
        self.assertNotIn("阀", LEXICON)
        self.assertNotIn("过热", LEXICON)

        # Without the binding the same glyph stays unknown (derivation is binding-scoped)
        bare = compile_chinese_sentence("闭阀，则过热。")
        self.assertIn("阀", bare.unmapped_glyphs)

    def test_derived_lexicon_scope_and_unbound_glyph_stays_unmapped(self) -> None:
        sit, bind = _build_thermo_domain()
        lex_snapshot = dict(LEXICON)

        derived = derive_binding_lexicon(bind)
        self.assertIsNotNone(derived)
        self.assertEqual(derived["阀"].category, "CARRIER")
        self.assertEqual(derived["过热"].category, "PRED")
        self.assertEqual(derived["阀"].stratum, Stratum.S1)
        # Glyphs already mapped in LEXICON are not shadowed; unbound glyphs never appear
        self.assertNotIn("稳", derived)
        self.assertNotIn("鲲", derived)
        self.assertIsNone(derive_binding_lexicon(None))
        self.assertEqual(dict(LEXICON), lex_snapshot)

        for sent in ("鲲。", "闭鲲，则稳。"):
            with self.subTest(sentence=sent):
                j = judge_sentence_in_situation(sent, sit, bind)
                self.assertEqual(j.verdict, VerdictKind.UNDECIDED)
                self.assertIn("unmapped_yet:鲲", j.missing_premises)
                self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

        res = compile_chinese_sentence("鲲。", custom_lexicon=derived)
        self.assertTrue(res.ok)
        self.assertEqual(res.expr.kind, OperatorKind.UNMAPPED_YET)
        self.assertEqual(meta_dict(res.expr).get("status"), "依然未知")
        self.assertIn("鲲", res.unmapped_glyphs)
        self.assertNotIn("鲲", LEXICON)

    def test_v3_files_present_and_hygiene_across_all_python(self) -> None:
        pkg_root = Path(sc.__file__).resolve().parent
        for rel in _V3_REQUIRED_PY_FILES:
            with self.subTest(required=rel):
                self.assertTrue((pkg_root / rel).is_file(), rel)

        repo_root = pkg_root.parent.parent
        scan_paths = sorted(pkg_root.rglob("*.py")) + [
            repo_root / "daoli" / "daoli_cli.py",
            repo_root / "tools" / "daoli.py",
        ]
        assert_hits: list[str] = []
        float_hits: list[str] = []
        for py_path in scan_paths:
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    assert_hits.append(f"{py_path.name}:{node.lineno}")
                elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                    float_hits.append(f"{py_path.name}:{node.lineno}")
        self.assertEqual(assert_hits, [])
        self.assertEqual(float_hits, [])

        eval_src = (pkg_root / "evaluator.py").read_text(encoding="utf-8")
        self.assertEqual(eval_src.count("_collect_text"), 0)
        eval_tree = ast.parse(eval_src)
        doc_ids = _docstring_node_ids(eval_tree)
        cjk_literals = [
            node.lineno
            for node in ast.walk(eval_tree)
            if isinstance(node, ast.Constant)
            and isinstance(node.value, str)
            and id(node) not in doc_ids
            and _CJK_RE.search(node.value)
        ]
        self.assertEqual(cjk_literals, [])

    def test_package_exports_v3_bridges_and_cli(self) -> None:
        for name in ("bridge_zh_grammar", "bridge_cgg", "cli", "bridge_target_b"):
            with self.subTest(submodule=name):
                self.assertIn(name, sc.__all__)
                self.assertTrue(hasattr(sc, name))
        from daoli.semantic_compiler import bridge_cgg, bridge_zh_grammar, cli

        for sym in bridge_cgg.__all__:
            with self.subTest(bridge_cgg_symbol=sym):
                self.assertIn(sym, sc.__all__)
                self.assertIs(getattr(sc, sym), getattr(bridge_cgg, sym))
        for sym in ("compare_zh_grammar_and_semantic_compiler", "map_zh_grammar_roles", "role_kind_to_semantic_slot"):
            with self.subTest(bridge_zh_grammar_symbol=sym):
                self.assertIs(getattr(sc, sym), getattr(bridge_zh_grammar, sym))
        for sym in ("add_zh_compiler_commands", "run_zh_compiler_command", "parse_situation_spec_dict"):
            with self.subTest(cli_symbol=sym):
                self.assertIs(getattr(sc, sym), getattr(cli, sym))
        self.assertIn("derive_binding_lexicon", sc.__all__)
        self.assertEqual(len(sc.__all__), len(set(sc.__all__)))


class TestNegatedPutativePerspectiveV3(unittest.TestCase):
    """`彼不以为真` (negated putative) vs `彼以为真而实非真` after a live-defined `诳`."""

    def test_negated_putative_refuted_vs_positive_hold(self) -> None:
        _, reg = define_verb_from_chinese("诳者，使彼以为真而实非真也。")
        sit, bind = build_five_domain_situations()["epistemic_deception_inquiry"]

        neg = compile_chinese_sentence("甲诳彼，则彼不以为真。", registry=reg)
        self.assertTrue(neg.ok, neg.diagnostics)
        self.assertEqual(neg.expr.kind, OperatorKind.IMPLIES)
        cons = neg.expr.args[1]
        self.assertEqual(cons.kind, OperatorKind.NOT)
        self.assertTrue(
            any(n.kind is OperatorKind.PERSPECTIVE for n in _walk_expr(cons)),
            "negated putative must keep its PERSPECTIVE node under NOT",
        )

        j_neg = judge_sentence_in_situation("甲诳彼，则彼不以为真。", sit, bind, registry=reg)
        self.assertEqual(j_neg.verdict, VerdictKind.REFUTED, j_neg.reasons)
        self.assertEqual(j_neg.overall_certification, OVERALL_CERTIFICATION)

        j_pos = judge_sentence_in_situation("甲诳彼，则彼以为真而实非真。", sit, bind, registry=reg)
        self.assertEqual(j_pos.verdict, VerdictKind.HOLD_WITHIN_WINDOW, j_pos.reasons)
        self.assertEqual(j_pos.overall_certification, OVERALL_CERTIFICATION)

        # Without the live definition `诳` stays unknown (Rule 2), never silently true or false
        j_unknown = judge_sentence_in_situation("甲诳彼，则彼不以为真。", sit, bind)
        self.assertEqual(j_unknown.verdict, VerdictKind.UNDECIDED)
        self.assertIn("unmapped_yet:诳", j_unknown.missing_premises)

    def test_inner_negated_putative_yiwei_bu_zhen(self) -> None:
        """`彼以为不真` negates the viewed predicate inside the view slot, not the view itself."""
        _, reg = define_verb_from_chinese("诳者，使彼以为真而实非真也。")
        sit, bind = build_five_domain_situations()["epistemic_deception_inquiry"]

        inner = compile_chinese_sentence("甲诳彼，则彼以为不真。", registry=reg)
        self.assertTrue(inner.ok, inner.diagnostics)
        perspectives = [n for n in _walk_expr(inner.expr) if n.kind is OperatorKind.PERSPECTIVE]
        self.assertTrue(perspectives, "inner negated putative must compile to a PERSPECTIVE node")
        self.assertTrue(
            any(
                n.kind is OperatorKind.NOT
                for p in perspectives
                for n in _walk_expr(p)
            ),
            "`以为不真` must keep its NOT inside the PERSPECTIVE subtree",
        )

        # After `诳`, `彼`'s view of `实.truth` is True, so `彼以为不真` is refuted
        j_inner = judge_sentence_in_situation("甲诳彼，则彼以为不真。", sit, bind, registry=reg)
        self.assertEqual(j_inner.verdict, VerdictKind.REFUTED, j_inner.reasons)
        self.assertEqual(j_inner.overall_certification, OVERALL_CERTIFICATION)

        # A blind state where `彼` already views `实.truth` as False: the inner negated
        # view holds and the positive view is refuted, with the same binding.
        s_false_view = RelationalState(
            state_id="epistemic_false_view_s0",
            entities=frozenset({"甲", "彼", "实", "system"}),
            attrs=(
                (("实", "truth"), False),
                (("system", "tick"), 0),
                (("system", "obs_sig"), "EPISTEMIC_OPEN"),
                (("system", "ground_ok"), True),
            ),
            views=(
                (("彼", "实", "truth"), False),
            ),
        )
        sit_false_view = Situation(
            name="epistemic_false_view",
            domain="epistemic_deception",
            states=(s_false_view,),
            state_transitions=(),
            dynamics_rules=(),
            horizon=16,
        )
        j_bu_zhen = judge_sentence_in_situation("彼以为不真。", sit_false_view, bind)
        self.assertEqual(j_bu_zhen.verdict, VerdictKind.HOLD_WITHIN_WINDOW, j_bu_zhen.reasons)
        self.assertEqual(j_bu_zhen.overall_certification, OVERALL_CERTIFICATION)

        j_zhen = judge_sentence_in_situation("彼以为真。", sit_false_view, bind)
        self.assertEqual(j_zhen.verdict, VerdictKind.REFUTED, j_zhen.reasons)
        self.assertEqual(j_zhen.overall_certification, OVERALL_CERTIFICATION)


class TestGeneralizedVerbSchemasV3(unittest.TestCase):
    """Generalized `X者，Y也` compilation: causee slot propagation and halted transitions."""

    def test_verb_schemas_source_has_no_hardcoded_zhi_huan(self) -> None:
        src = (Path(sc.__file__).resolve().parent / "verb_schemas.py").read_text(encoding="utf-8")
        self.assertNotIn("止还", src)
        self.assertNotIn("in caus_target.label", src)

    def test_zhe_cover_view_open_ground_closed(self) -> None:
        self.assertIsNone(default_verb_registry().get("遮"))
        schema, reg = define_verb_from_chinese("遮者，使彼以为开而实闭也。")
        self.assertEqual(schema.name, "遮")
        self.assertEqual(schema.source, "definition")
        self.assertEqual(schema.lean_anchors, ())
        self.assertIsNone(default_verb_registry().get("遮"))
        self.assertIs(reg.get("遮"), schema)

        # `此` + `实` in the RHS route the viewed thing to `$prop`; the causee `彼` is `$recipient`
        self.assertIn(SetView("$recipient", "$prop", "open", True), schema.effects)
        self.assertIn(SetAttr("$prop", "open", False), schema.effects)
        self.assertIn(RestrictTransitions("$prop", ("inflow", "outflow")), schema.effects)
        for role in ("agent", "recipient", "prop"):
            self.assertIn(role, schema.roles)
        self.assertEqual(make_verb_expr("遮", registry=reg).kind, OperatorKind.VERB_ACTION)
        self.assertEqual(make_verb_expr("遮").kind, OperatorKind.UNMAPPED_YET)

        s0 = RelationalState(
            state_id="gate_s0",
            entities=frozenset({"甲", "彼", "门"}),
            attrs=((("门", "open"), True),),
            transitions=frozenset({("门", "inflow", "allowed")}),
        )
        bind = SituationBinding(
            domain="custom_gate",
            active_agent="甲",
            active_target="门",
            active_recipient="彼",
            active_prop="门",
        )
        post = apply_verb(s0, "遮", bind, registry=reg)
        self.assertTrue(post.get_view("彼", "门", "open"))
        self.assertFalse(post.get_attr("门", "open"))
        self.assertTrue(post.is_transition_blocked("门", "inflow"))
        self.assertTrue(post.is_transition_blocked("门", "outflow"))
        # The deceived view diverges from ground: `open` seen, `closed` actual
        self.assertNotEqual(post.get_view("彼", "门", "open"), post.get_attr("门", "open"))

    def test_duo_seize_propagates_causee_to_recipient(self) -> None:
        builtin_duo = default_verb_registry().get("夺")
        self.assertIsNotNone(builtin_duo)
        self.assertEqual(builtin_duo.source, "builtin")

        schema, reg = define_verb_from_chinese("夺者，使彼失其物也。")
        self.assertEqual(schema.name, "夺")
        self.assertEqual(schema.source, "definition")
        self.assertEqual(
            schema.effects,
            (
                RemoveEdge("possesses", "$recipient", "$target"),
                RemoveEdge("held_by", "$target", "$recipient"),
            ),
        )
        for role in ("agent", "recipient", "target"):
            self.assertIn(role, schema.roles)
        # The registry update is immutable copy-on-extend
        self.assertEqual(default_verb_registry().get("夺").source, "builtin")
        self.assertEqual(reg.get("夺").source, "definition")

        s0 = RelationalState(
            state_id="jade_s0",
            entities=frozenset({"甲", "彼", "璧"}),
            edges=frozenset({("possesses", "彼", "璧"), ("held_by", "璧", "彼")}),
        )
        bind = SituationBinding(
            domain="custom_possession",
            active_agent="甲",
            active_target="璧",
            active_recipient="彼",
        )
        post = apply_verb(s0, "夺", bind, registry=reg)
        self.assertFalse(post.has_edge("possesses", "彼", "璧"))
        self.assertFalse(post.has_edge("held_by", "璧", "彼"))
        self.assertTrue(post.has_entity("璧"))

    def test_jie_halts_return_and_jin_halts_motion(self) -> None:
        for glyph in ("劫", "禁"):
            self.assertIsNone(default_verb_registry().get(glyph))

        jie, reg_jie = define_verb_from_chinese("劫者，使彼止还也。")
        self.assertEqual(jie.name, "劫")
        # `使彼` names an explicit causee (`彼` -> `$recipient`): the causee is the
        # would-be performer of the halted return, so its transition is blocked.
        self.assertEqual(jie.effects, (RestrictTransitions("$recipient", ("free_return",)),))
        self.assertIn("agent", jie.roles)
        self.assertIn("recipient", jie.roles)

        jin, reg_jin = define_verb_from_chinese("禁者，止动也。")
        self.assertEqual(jin.name, "禁")
        # `止` + a registered action verb halts exactly that verb's allowed transitions (`动` -> `move`)
        self.assertEqual(jin.effects, (RestrictTransitions("$target", ("move",)),))
        self.assertEqual(jin.lean_anchors, ())

        # Negation flips a halt into an allowance
        bu_jin, _ = define_verb_from_chinese("纵者，不止动也。")
        self.assertIn(AllowTransitions("$target", ("move",)), bu_jin.effects)
        self.assertTrue(
            all(not isinstance(op, RestrictTransitions) for op in bu_jin.effects),
            bu_jin.effects,
        )

        s_return = RelationalState(
            state_id="road_s0",
            entities=frozenset({"甲", "彼"}),
            transitions=frozenset({("彼", "free_return", "allowed")}),
        )
        bind_return = SituationBinding(
            domain="custom_road",
            active_agent="甲",
            active_target="彼",
            active_recipient="彼",
        )
        post_return = apply_verb(s_return, "劫", bind_return, registry=reg_jie)
        self.assertTrue(post_return.is_transition_blocked("彼", "free_return"))

        # Multi-entity: with target `璧` and recipient `彼` bound to distinct entities,
        # `劫` halts the causee `彼`'s return and leaves the object `璧`'s return open.
        s_multi = RelationalState(
            state_id="road_multi_s0",
            entities=frozenset({"甲", "彼", "璧"}),
            transitions=frozenset({
                ("彼", "free_return", "allowed"),
                ("璧", "free_return", "allowed"),
            }),
        )
        bind_multi = SituationBinding(
            domain="custom_road_multi",
            active_agent="甲",
            active_target="璧",
            active_recipient="彼",
        )
        post_multi = apply_verb(s_multi, "劫", bind_multi, registry=reg_jie)
        self.assertTrue(post_multi.is_transition_blocked("彼", "free_return"))
        self.assertFalse(post_multi.is_transition_blocked("璧", "free_return"))
        self.assertIn(("璧", "free_return", "allowed"), post_multi.transitions)
        self.assertNotIn(("彼", "free_return", "allowed"), post_multi.transitions)

        s_cart = RelationalState(
            state_id="cart_s0",
            entities=frozenset({"甲", "车"}),
            attrs=((("车", "step"), 0),),
            transitions=frozenset({("车", "move", "allowed")}),
        )
        bind_cart = SituationBinding(domain="custom_cart", active_agent="甲", active_target="车")
        post_cart = apply_verb(s_cart, "禁", bind_cart, registry=reg_jin)
        self.assertTrue(post_cart.is_transition_blocked("车", "move"))
        # `动` itself re-allows motion and advances the step counter exactly (int arithmetic)
        moved = apply_verb(post_cart, "动", bind_cart, registry=reg_jin)
        self.assertFalse(moved.is_transition_blocked("车", "move"))
        self.assertEqual(moved.get_attr("车", "step"), 1)


class TestParserDiagnosticsAndFourFates(unittest.TestCase):
    """Verify structured Op-15 diagnostic extraction and 4-fate hydration on `ParseResult`."""

    def test_structured_diagnostics_and_no_dict_repr(self) -> None:
        res = compile_chinese_sentence("当观而无界")
        self.assertTrue(res.ok, res.diagnostics)
        self.assertFalse(res.kernel_admissible)
        self.assertTrue(res.has_open_locus)
        self.assertEqual(res.status, "UNDECIDED_UNMAPPED_YET")
        self.assertTrue(
            any(p.get("diagnostic_code") == "OPEN-LOCUS-MULTI-FIBER" for p in res.open_locus_prompts),
            res.open_locus_prompts,
        )
        for d in res.diagnostics:
            self.assertNotIn("{'code'", d.message)
            self.assertNotIn("{'code'", d.code)

    def test_error_dict_extraction_never_pairs_with_sorted_error_codes(self) -> None:
        from unittest.mock import patch

        mock_resp = {
            "ok": False,
            "status": "REJECTED_FW2",
            "kernel_admissible": False,
            "fate": "INTACT",
            "has_open_locus": False,
            "projected_triggered": False,
            "severed_present": False,
            "parse_count": 1,
            "parse_count_saturated": False,
            "unmapped_glyphs": [],
            "errors": [
                {"code": "E-CGG-FW2-TAINT", "message": "Z-second error first"},
                {"code": "E-FW1-ETERNAL-PROMOTION", "message": "A-first error second"},
            ],
            "error_codes": ["E-FW1-ETERNAL-PROMOTION", "E-CGG-FW2-TAINT"],
            "ast": None,
            "alternatives": [],
        }
        with patch("daoli.semantic_compiler.parser.invoke_module", return_value=mock_resp) as mocked:
            res = compile_chinese_sentence("甲")
        self.assertEqual(mocked.call_args.kwargs.get("parse_float_as_fraction"), True)
        self.assertFalse(res.ok)
        self.assertFalse(res.kernel_admissible)
        self.assertEqual(
            res.diagnostics,
            (
                ParseDiagnostic(code="E-FW2-SMUGGLE", message="Z-second error first"),
                ParseDiagnostic(code="E-FW1-ETERNAL-PROMOTION", message="A-first error second"),
            ),
        )

    def test_four_fate_hydration_and_ambiguity_preservation(self) -> None:
        r_intact = compile_chinese_sentence("甲观乙")
        self.assertTrue(r_intact.ok)
        self.assertEqual(r_intact.status, "KERNEL_ADMISSIBLE")
        self.assertTrue(r_intact.kernel_admissible)
        self.assertFalse(r_intact.has_open_locus)
        self.assertFalse(r_intact.projected_triggered)
        self.assertFalse(r_intact.severed_present)
        self.assertEqual(r_intact.parse_count, 1)
        self.assertFalse(r_intact.parse_count_saturated)
        self.assertIsNotNone(r_intact.expr)
        self.assertEqual(meta_dict(r_intact.expr).get("fate"), "INTACT")

        r_open = compile_chinese_sentence("鲲观乙")
        self.assertTrue(r_open.ok)
        self.assertEqual(r_open.status, "UNDECIDED_UNMAPPED_YET")
        self.assertFalse(r_open.kernel_admissible)
        self.assertTrue(r_open.has_open_locus)
        self.assertEqual(r_open.unmapped_glyphs, ("鲲",))

        r_proj = compile_chinese_sentence("甲只看乙")
        self.assertTrue(r_proj.ok)
        self.assertTrue(r_proj.projected_triggered)
        self.assertIsNotNone(r_proj.expr)
        self.assertEqual(meta_dict(r_proj.expr).get("fate"), "PROJECTED")

        r_sev = compile_chinese_sentence("甲观东西")
        self.assertTrue(r_sev.ok)
        self.assertTrue(r_sev.severed_present)
        self.assertIsNotNone(r_sev.expr)
        self.assertEqual(meta_dict(r_sev.expr).get("fate"), "SEVERED")

        r_amb = compile_chinese_sentence("甲观乙与彼")
        self.assertTrue(r_amb.ok)
        self.assertEqual(r_amb.status, "AMBIGUOUS_MULTI_PARSE")
        self.assertGreaterEqual(r_amb.parse_count, 2)
        self.assertGreaterEqual(len(r_amb.ambiguities), 2)
        for amb in r_amb.ambiguities:
            self.assertEqual(amb["status"], "AMBIGUOUS_MULTI_PARSE")
            self.assertIn(amb["fate"], ("INTACT", "PROJECTED", "SEVERED", "OPEN_LOCUS"))

    def test_saturated_parse_count_preserved(self) -> None:
        from unittest.mock import patch

        mock_resp = {
            "ok": True,
            "status": "AMBIGUOUS_MULTI_PARSE",
            "kernel_admissible": True,
            "fate": "INTACT",
            "has_open_locus": False,
            "projected_triggered": False,
            "severed_present": False,
            "parse_count": 4294967295,
            "parse_count_saturated": True,
            "unmapped_glyphs": [],
            "errors": [],
            "error_codes": [],
            "ast": {
                "operator_kind": "CARRIER",
                "label": "甲",
                "stratum": "S1",
                "taint": {"stratum": "S1", "offers": [], "eff_vars": []},
                "meta": {"fate": "INTACT"},
            },
            "alternatives": [],
        }
        with patch("daoli.semantic_compiler.parser.invoke_module", return_value=mock_resp):
            res = compile_chinese_sentence("甲")
        self.assertTrue(res.ok)
        self.assertEqual(res.parse_count, 4294967295)
        self.assertTrue(res.parse_count_saturated)


class TestStructuralRelatorsPythonRoundtripAndLexicon(unittest.TestCase):
    """Verify M2+M4 structural-relator preservation in `parser.py` and `lexicon.py`."""

    def test_carrier_possessive_clause_end_and_er_roundtrip(self) -> None:
        cases = (
            ("彼以为其值高于二分之一。", "彼以为其值>二分之一"),
            ("断其源，失退路。", "断其源，失退路"),
            ("吾心稳。", "吾心稳"),
            ("止戈为武。", "止戈为武"),
            ("止戈为武也。", "止戈为武也"),
            ("以表概全，自盲也。", "以表概全，自盲也"),
            ("以表概全也。", "以表概全也"),
            ("只看表。", "只看表"),
            ("只看表也。", "只看表也"),
            ("甲观乙矣。", "甲观乙矣"),
            ("有焉。", "有焉"),
            ("此诚道也。", "此诚道也"),
            ("此乃道也。", "此乃道也"),
            ("开而闭。", "开而闭"),
            ("虽小而大。", "虽小而大"),
            ("然而观之。", "然而观之"),
            ("仅指其表而不察其底，不足为据。", "指其表而不察其底，不足为据"),
            ("开与闭。", "开，闭"),
        )
        for sent, expected_zh in cases:
            with self.subTest(sentence=sent):
                res = compile_chinese_sentence(sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.natural_zh, expected_zh)

        r_er = compile_chinese_sentence("开而闭。")
        self.assertEqual(meta_dict(r_er.expr).get("connective"), "而")
        r_yu = compile_chinese_sentence("开与闭。")
        self.assertEqual(meta_dict(r_yu.expr).get("connective"), "与")

    def test_assess_particles_and_post_verbal_relator_roundtrip(self) -> None:
        cases = (
            ("甲故观乙。", None, "甲故观乙"),
            ("甲乃观乙。", None, "甲乃观乙"),
            ("甲既观乙。", None, "甲既观乙"),
            ("游于溟。", None, "游于溟"),
            ("源于此。", None, "源于此"),
            ("止于此。", None, "止于此"),
            ("行以理。", None, "行以理"),
            ("行从道。", None, "行从道"),
            ("出由源。", None, "出由源"),
            ("行至道。", None, "行至道"),
            ("生在@境道。", None, "生在@境道"),
            ("生在道。", "loc", "生在道"),
            ("物在彼。", None, "物在彼"),
            ("以表为底。", None, "以表为底"),
        )
        for sent, school, expected_zh in cases:
            with self.subTest(sentence=sent, school=school):
                res = compile_chinese_sentence(sent, context_school=school)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.natural_zh, expected_zh)

        r_ji = compile_chinese_sentence("甲既观乙。")
        self.assertEqual(r_ji.expr.taint.stratum, Stratum.S2)

    def test_lexicon_wei_split_ji_s2_and_bare_dangwei(self) -> None:
        wei_yuan = lookup_lex("为@愿")
        self.assertEqual(wei_yuan.stratum, Stratum.S3)
        self.assertEqual(wei_yuan.senses[0].get("sense_tag"), "为@愿")
        self.assertIs(wei_yuan.senses[0].get("forbid_lean_anchors"), True)
        self.assertEqual(wei_yuan.senses[0].get("lean_anchors"), ())

        wei_zuo = lookup_lex("为@作")
        self.assertEqual(wei_zuo.stratum, Stratum.S1)
        self.assertEqual(wei_zuo.senses[0].get("sense_tag"), "为@作")

        ji_entry = lookup_lex("既")
        self.assertEqual(ji_entry.stratum, Stratum.S2)

        for sent, expected_zh in (("为了生。", "为了生"), ("应为义。", "应为义")):
            with self.subTest(sentence=sent):
                res = compile_chinese_sentence(sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertEqual(res.expr.taint.stratum, Stratum.S3)
                self.assertEqual(res.natural_zh, expected_zh)

        bare_dw = compile_chinese_sentence("当为。")
        self.assertTrue(bare_dw.ok, bare_dw.diagnostics)
        self.assertEqual(bare_dw.status, "UNDECIDED_UNMAPPED_YET")
        self.assertTrue(bare_dw.has_open_locus)
        self.assertFalse(bare_dw.kernel_admissible)

    def test_gate2_roundtrip_repairs(self) -> None:
        ok_cases = (
            ("若以表为底。", "若以表为底"),
            ("以律为@愿。", "以律为@愿"),
            ("若以律为@愿。", "若以律为@愿"),
            ("其表在@境此。", "其表在@境此"),
            ("故以表概全。", "故以表概全"),
            ("乃以表概全。", "乃以表概全"),
            ("虽以表概全。", "虽以表概全"),
            ("故以表概全，自盲也。", "故以表概全，自盲也"),
            ("以表概全而自盲焉。", "以表概全而自盲焉"),
            ("源于此而至于极。", "源于此而至于极"),
            ("行从道至极。", "行从道至极"),
            ("其道之动也。", "其道之动也"),
            ("彼观其道之动矣。", "彼观其道之动矣"),
            ("甲虽小，然不盲。", "甲虽小，然不盲"),
            ("其表未明也。", "其表未明也"),
            ("以理观之，而其表未明也。", "以理观之，而其表未明也"),
            ("鲲以羽游于溟矣。", "鲲以羽游于溟矣"),
            ("彼不以为真。", "彼不以为真"),
            ("彼非不以为不真。", "彼非不以为不真"),
            ("彼不以为其流小于三。", "彼不以为其流<三"),
            ("道可道，非常道。", "道可道，非常道"),
        )
        for sent, expected_zh in ok_cases:
            with self.subTest(sentence=sent):
                res = compile_chinese_sentence(sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.natural_zh, expected_zh)

        for smuggle_sent, expected_zh in (
            ("以律为愿。", "以律为愿"),
            ("若以律为愿。", "若以律为愿"),
        ):
            with self.subTest(smuggle_sentence=smuggle_sent):
                res = compile_chinese_sentence(smuggle_sent)
                self.assertFalse(res.ok)
                self.assertIn("E-FW2-SMUGGLE", {d.code for d in res.diagnostics})
                if res.expr is not None:
                    self.assertEqual(res.natural_zh, expected_zh)


if __name__ == "__main__":
    unittest.main()
