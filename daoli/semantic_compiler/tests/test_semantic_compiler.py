"""Zero-cheat & open relational convergence test suite for `daoli.semantic_compiler` (`PRC8 v2`).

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
    judge_sentence_in_situation,
)
from daoli.semantic_compiler.parser import ParseResult, compile_chinese_sentence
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
    DeltaAttr,
    RestrictTransitions,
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

        # Bare `当` triggers FIREWALL_BLOCKED (`E-FW2-DUAL-BARE`)
        bare = compile_chinese_sentence("律当守之。")
        self.assertFalse(bare.ok)
        self.assertIn("E-FW2-DUAL-BARE", {d.code for d in bare.diagnostics})
        j_bare = judge_sentence_in_situation("律当守之。", sit, bind)
        self.assertEqual(j_bare.verdict, VerdictKind.FIREWALL_BLOCKED)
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


if __name__ == "__main__":
    unittest.main()
