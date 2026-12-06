"""Tests for M7a-2 UnfoldingState, immanent Coupling, BindCoupling/UpdateSupport, and evaluator integration.

Pure Python 3.11+ stdlib; safe under ``PYTHONDONTWRITEBYTECODE=1 python3 -B -O``
(zero bare ``assert`` statements, zero ``float`` literals).
"""

from __future__ import annotations

import ast
import re
import unittest
from fractions import Fraction
from pathlib import Path

from daoli.semantic_compiler.algebra import (
    OVERALL_CERTIFICATION,
    OperatorKind,
    SemExpr,
    Taint,
    make_carrier,
    make_pred,
)
from daoli.semantic_compiler.evaluator import (
    VerdictKind,
    ablate_sentence_premises,
    compare_verb_interventions,
    judge_sentence_in_situation,
)
from daoli.semantic_compiler.situation import (
    Coupling,
    Locus,
    PredicateSpec,
    RelationalState,
    Situation,
    SituationBinding,
    StateRule,
    SupportFlow,
    TransitionStep,
    UnfoldingState,
    apply_graph_ops_unfolding,
    apply_state_rules,
    apply_verb_unfolding,
    build_five_domain_situations,
    relational_states_equivalent,
)
from daoli.semantic_compiler.verb_schemas import (
    BindCoupling,
    Precondition,
    SetAttr,
    SetView,
    UpdateSupport,
    VerbRegistry,
    VerbSchema,
    default_verb_registry,
)

_CJK_RE = re.compile(r"[\u4e00-\u9fff]")


def _docstring_node_ids(tree: ast.AST) -> set[int]:
    ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.body and isinstance(node.body[0], ast.Expr):
                val = node.body[0].value
                if isinstance(val, ast.Constant) and isinstance(val.value, str):
                    ids.add(id(val))
    return ids


class TestUnfoldingStateLosslessRoundtrip(unittest.TestCase):
    """Lossless bidirectional RelationalState <-> UnfoldingState conversion."""

    def test_five_domain_all_states_lossless_roundtrip(self) -> None:
        situations = build_five_domain_situations()
        for name, (sit, _bind) in situations.items():
            for st in sit.states:
                with self.subTest(situation=name, state_id=st.state_id):
                    u_st = UnfoldingState.from_relational_state(st)
                    self.assertIs(type(u_st), UnfoldingState)
                    self.assertEqual(u_st.step_relation, ())
                    self.assertEqual(u_st.support_flows, ())
                    rt = u_st.to_relational_state()
                    self.assertTrue(
                        relational_states_equivalent(rt, st),
                        f"Roundtrip mismatch for {name}/{st.state_id}",
                    )
                    self.assertTrue(
                        relational_states_equivalent(st.to_unfolding_state().to_relational_state(), st)
                    )
                    self.assertTrue(
                        relational_states_equivalent(RelationalState.from_unfolding_state(u_st), st)
                    )

    def test_unsorted_attrs_views_order_invariant_and_canonical_strict_eq(self) -> None:
        unsorted = RelationalState(
            state_id="order_test",
            entities=frozenset({"z_ent", "a_ent"}),
            attrs=(
                (("z_ent", "k2"), Fraction(3, 4)),
                (("a_ent", "k1"), 7),
                (("z_ent", "k1"), True),
            ),
            edges=frozenset({("linked", "z_ent", "a_ent")}),
            views=(
                (("obs_b", "z_ent", "score"), Fraction(1, 2)),
                (("obs_a", "a_ent", "visible"), False),
                (("obs_b", "z_ent", "alpha"), 2),
            ),
            transitions=frozenset({
                ("z_ent", "move", "allowed"),
                ("a_ent", "halt", "blocked"),
            }),
        )
        u_st = UnfoldingState.from_relational_state(unsorted)
        rt = u_st.to_relational_state()
        self.assertTrue(relational_states_equivalent(rt, unsorted))
        self.assertEqual(rt.attrs[0][0], ("a_ent", "k1"))
        self.assertEqual(rt.views[0][0], ("obs_a", "a_ent", "visible"))

        # Canonical sorted input with default kind=="entity" satisfies strict ==
        canonical = RelationalState(
            state_id="canonical_eq",
            entities=frozenset({"a_ent", "z_ent"}),
            attrs=(
                (("a_ent", "k1"), 7),
                (("z_ent", "k1"), True),
                (("z_ent", "k2"), Fraction(3, 4)),
            ),
            edges=frozenset({("linked", "z_ent", "a_ent")}),
            views=(
                (("obs_a", "a_ent", "visible"), False),
                (("obs_b", "z_ent", "alpha"), 2),
                (("obs_b", "z_ent", "score"), Fraction(1, 2)),
            ),
            transitions=frozenset({
                ("a_ent", "halt", "blocked"),
                ("z_ent", "move", "allowed"),
            }),
        )
        self.assertEqual(UnfoldingState.from_relational_state(canonical).to_relational_state(), canonical)
        self.assertFalse(any(k == "__locus_kind__" for (_, k), _ in canonical.to_unfolding_state().to_relational_state().attrs))

    def test_custom_locus_kind_and_extra_transitions_roundtrip(self) -> None:
        custom_u = UnfoldingState(
            state_id="custom_loci",
            loci=(
                (
                    "reservoir",
                    Locus(
                        locus_id="reservoir",
                        kind="support_reservoir",
                        attrs=(("level", Fraction(5, 2)),),
                        allowed_transitions=("inflow",),
                        blocked_transitions=("drain",),
                        extra_transitions=(("audit", "pending"), ("switch", "standby")),
                    ),
                ),
                (
                    "actor",
                    Locus(
                        locus_id="actor",
                        kind="entity",
                        attrs=(("active", True),),
                    ),
                ),
            ),
            edges=frozenset({("feeds", "reservoir", "actor")}),
            couplings=(
                Coupling(
                    observer_locus="actor",
                    observed_locus="reservoir",
                    fiber_map=(("level", Fraction(5, 2)),),
                    disturbance=(),
                ),
            ),
        )
        rel = custom_u.to_relational_state()
        self.assertIn((("reservoir", "__locus_kind__"), "support_reservoir"), rel.attrs)
        self.assertFalse(any(ent == "actor" and k == "__locus_kind__" for (ent, k), _ in rel.attrs))
        self.assertIn(("reservoir", "audit", "pending"), rel.transitions)
        self.assertIn(("reservoir", "switch", "standby"), rel.transitions)
        self.assertIn(("reservoir", "inflow", "allowed"), rel.transitions)
        self.assertIn(("reservoir", "drain", "blocked"), rel.transitions)

        lifted = UnfoldingState.from_relational_state(rel)
        res_locus = lifted.get_locus("reservoir")
        self.assertIsNotNone(res_locus)
        self.assertEqual(res_locus.kind, "support_reservoir")
        self.assertEqual(res_locus.allowed_transitions, ("inflow",))
        self.assertEqual(res_locus.blocked_transitions, ("drain",))
        self.assertEqual(res_locus.extra_transitions, (("audit", "pending"), ("switch", "standby")))
        self.assertEqual(lifted.get_locus("actor").kind, "entity")
        self.assertTrue(relational_states_equivalent(lifted.to_relational_state(), rel))


class TestGraphOpsAndVerbUnfolding(unittest.TestCase):
    """BindCoupling, UpdateSupport, SetView disturbance, and apply_verb_unfolding."""

    def test_bind_coupling_and_update_support_exact_fraction(self) -> None:
        with self.assertRaises(TypeError):
            BindCoupling("obs", "tgt", "score", float("0.5"))  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            UpdateSupport("src", "snk", "inflow", float("0.25"))  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            UpdateSupport("src", "snk", "inflow", True)  # type: ignore[arg-type]

        u0 = UnfoldingState(
            state_id="flow_s0",
            loci=(
                ("src", Locus("src", kind="support_reservoir")),
                ("sys", Locus("sys")),
                ("obs", Locus("obs")),
            ),
            support_flows=(
                SupportFlow(
                    source_locus="src",
                    sink_locus="sys",
                    channel="nutrients",
                    capacity=Fraction(1, 1),
                    flow_rate=Fraction(1, 3),
                    depleted=False,
                ),
            ),
        )
        ops = (
            BindCoupling(
                observer="$agent",
                observed="$target",
                key="integrity",
                value=Fraction(2, 3),
                disturbance=(("probe_shift", Fraction(1, 8)),),
            ),
            UpdateSupport(
                source="src",
                sink="$target",
                channel="nutrients",
                delta=Fraction(-1, 2),
            ),
        )
        u1 = apply_graph_ops_unfolding(
            u0,
            ops,
            {"agent": "obs", "target": "sys"},
        )
        c = u1.get_coupling("obs", "sys")
        self.assertIsNotNone(c)
        self.assertFalse(c.is_classical)
        self.assertEqual(c.get_fiber("integrity"), Fraction(2, 3))
        self.assertEqual(dict(c.disturbance), {"probe_shift": Fraction(1, 8)})

        self.assertEqual(len(u1.support_flows), 1)
        fl = u1.support_flows[0]
        self.assertEqual(fl.flow_rate, Fraction(-1, 6))
        self.assertTrue(fl.depleted)

        # Positive refill clears depleted flag
        u2 = apply_graph_ops_unfolding(
            u1,
            (UpdateSupport("src", "sys", "nutrients", Fraction(2, 3)),),
            {},
        )
        self.assertEqual(u2.support_flows[0].flow_rate, Fraction(1, 2))
        self.assertFalse(u2.support_flows[0].depleted)

    def test_set_view_and_apply_verb_unfolding_records_step_and_disturbance(self) -> None:
        probe_schema = VerbSchema(
            name="探",
            roles=("agent", "target"),
            preconditions=(Precondition("entity", "$target", "exists", True),),
            effects=(
                SetView("$agent", "$target", "clarity", Fraction(4, 5)),
                UpdateSupport("$agent", "$target", "attention", Fraction(-1, 4)),
            ),
            unfolding_mode="PROJECTING_NAMING",
            disturbance_keys=("clarity",),
        )
        reg = default_verb_registry().register(probe_schema)
        self.assertEqual(probe_schema.unfolding_mode, "PROJECTING_NAMING")
        self.assertEqual(probe_schema.disturbance_keys, ("clarity",))

        def _preserve_rule(rel_st: RelationalState) -> RelationalState:
            return rel_st.with_attr("sys", "checked", True)

        u0 = UnfoldingState(
            state_id="probe_s0",
            loci=(("obs", Locus("obs")), ("sys", Locus("sys"))),
        )
        bind = SituationBinding(domain="probe", active_agent="obs", active_target="sys")
        u1 = apply_verb_unfolding(
            u0,
            "探",
            bind,
            registry=reg,
            rules=(StateRule("mark_checked", _preserve_rule),),
        )
        self.assertTrue(u1.get_attr("sys", "checked"))
        c = u1.get_coupling("obs", "sys")
        self.assertIsNotNone(c)
        self.assertEqual(c.get_fiber("clarity"), Fraction(4, 5))
        self.assertEqual(dict(c.disturbance), {"clarity": Fraction(4, 5)})
        self.assertEqual(len(u1.step_relation), 1)
        step = u1.step_relation[0]
        self.assertIs(type(step), TransitionStep)
        self.assertEqual(step.outcome_status, "APPLIED")
        self.assertEqual(step.couplings_activated, (("obs", "sys"),))
        self.assertEqual(step.support_delta, (("attention", Fraction(-1, 4)),))

        # Classical observation `观` has zero disturbance
        u_classical = apply_verb_unfolding(u0, "观", bind, registry=reg)
        c_classical = u_classical.get_coupling("obs", "sys")
        self.assertIsNotNone(c_classical)
        self.assertTrue(c_classical.is_classical)
        self.assertEqual(c_classical.disturbance, ())

        # Blocked precondition records BLOCKED_PRECONDITION without mutating state
        bind_missing = SituationBinding(domain="probe", active_agent="obs", active_target="missing_locus")
        u_blocked = apply_verb_unfolding(u0, "探", bind_missing, registry=reg)
        self.assertEqual(len(u_blocked.step_relation), 1)
        self.assertEqual(u_blocked.step_relation[0].outcome_status, "BLOCKED_PRECONDITION")
        self.assertEqual(u_blocked.couplings, ())

        # apply_state_rules works directly on UnfoldingState
        u_ruled = apply_state_rules(u1, (StateRule("mark_checked", _preserve_rule),))
        self.assertIs(type(u_ruled), UnfoldingState)
        self.assertEqual(u_ruled.step_relation, u1.step_relation)
        self.assertEqual(u_ruled.support_flows, u1.support_flows)


class TestEvaluatorUnfoldingAndCouplings(unittest.TestCase):
    """Evaluator handles UnfoldingState, Coupling backaction, and non-boolean comparisons."""

    def test_evaluator_identical_results_on_unfolding_vs_relational_state(self) -> None:
        situations = build_five_domain_situations()
        cases = (
            ("physical_cup_edge", "向内推，则安。"),
            ("physical_grasp_handrail_vs_bird", "抓扶手，则稳。"),
            ("epistemic_deception_inquiry", "甲问彼，则彼有所隐。"),
            ("ai_healthy", "自校且外察。"),
            ("ai_self_sealing", "以小概全。"),
        )
        for sit_name, sentence in cases:
            sit, bind = situations[sit_name]
            u_sit = Situation(
                name=f"{sit.name}_unfolding",
                domain=sit.domain,
                states=tuple(UnfoldingState.from_relational_state(s) for s in sit.states),
                state_transitions=sit.state_transitions,
                dynamics_rules=sit.dynamics_rules,
                horizon=sit.horizon,
                missing_observations=sit.missing_observations,
                obs_attr=sit.obs_attr,
                ground_attr=sit.ground_attr,
                quotient_entity=sit.quotient_entity,
            )
            with self.subTest(situation=sit_name, sentence=sentence):
                j_rel = judge_sentence_in_situation(sentence, sit, bind)
                j_unf = judge_sentence_in_situation(sentence, u_sit, bind)
                self.assertEqual(j_unf.verdict, j_rel.verdict)
                self.assertEqual(j_unf.overall_certification, OVERALL_CERTIFICATION)

        # Direct UnfoldingState argument (without manual Situation wrapper)
        ai_sit, ai_bind = situations["ai_healthy"]
        u_ai0 = UnfoldingState.from_relational_state(ai_sit.initial_state())
        j_direct = judge_sentence_in_situation("外察。", u_ai0, ai_bind)
        self.assertEqual(j_direct.verdict, VerdictKind.HOLD_WITHIN_WINDOW)

        # compare_verb_interventions and ablate_sentence_premises accept UnfoldingState
        cmp_res = compare_verb_interventions(u_ai0, ai_bind, verbs=("观", "闭"))
        self.assertIn("观", cmp_res["interventions"])
        self.assertIn("闭", cmp_res["interventions"])
        abl_res = ablate_sentence_premises("自校且外察。", u_ai0, ai_bind)
        self.assertEqual(abl_res["baseline_verdict"], VerdictKind.HOLD_WITHIN_WINDOW.value)

    def test_classical_zero_backaction_vs_performative_disturbance(self) -> None:
        bind = SituationBinding(domain="measurement", active_agent="obs", active_target="sys")
        obs_node = make_carrier("obs")
        tgt_node = make_carrier("sys")

        u_classical = UnfoldingState(
            state_id="classical_s0",
            loci=(("obs", Locus("obs")), ("sys", Locus("sys", attrs=(("truth", True),)))),
            couplings=(
                Coupling(
                    observer_locus="obs",
                    observed_locus="sys",
                    fiber_map=(("truth", True), ("score", Fraction(3, 4))),
                    disturbance=(),
                ),
            ),
        )
        u_performative = UnfoldingState(
            state_id="performative_s0",
            loci=(("obs", Locus("obs")), ("sys", Locus("sys", attrs=(("truth", True),)))),
            couplings=(
                Coupling(
                    observer_locus="obs",
                    observed_locus="sys",
                    fiber_map=(("truth", True), ("score", Fraction(3, 4))),
                    disturbance=(("truth_drift", Fraction(1, 4)),),
                ),
            ),
        )

        obs_claim_no_backaction = SemExpr(
            kind=OperatorKind.OBSERVE,
            label="observe_non_disturbing",
            args=(tgt_node,),
            roles=(("observer", obs_node), ("observed", tgt_node)),
            taint=Taint.clean_s1(),
            meta=(("claim_non_disturbance", True),),
        )
        j_cls_obs = judge_sentence_in_situation(obs_claim_no_backaction, u_classical, bind)
        self.assertEqual(j_cls_obs.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertTrue(j_cls_obs.witness["classical_zero_backaction"])

        j_perf_obs = judge_sentence_in_situation(obs_claim_no_backaction, u_performative, bind)
        self.assertEqual(j_perf_obs.verdict, VerdictKind.REFUTED)
        self.assertIn("performative_disturbance_violates_non_disturbance", j_perf_obs.reasons)
        self.assertFalse(j_perf_obs.witness["classical_zero_backaction"])

        persp_claim_no_backaction = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="persp_non_disturbing",
            roles=(("agent", obs_node), ("target", tgt_node), ("view", make_pred("truth"))),
            taint=Taint.clean_s1(),
            meta=(("claim_non_disturbance", True),),
        )
        j_cls_p = judge_sentence_in_situation(persp_claim_no_backaction, u_classical, bind)
        self.assertEqual(j_cls_p.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertTrue(j_cls_p.witness["classical_zero_backaction"])

        j_perf_p = judge_sentence_in_situation(persp_claim_no_backaction, u_performative, bind)
        self.assertEqual(j_perf_p.verdict, VerdictKind.REFUTED)
        self.assertIn("performative_disturbance_violates_non_disturbance", j_perf_p.reasons)

        # Without claim_non_disturbance, performative coupling still holds while reporting disturbance
        persp_open = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="persp_open",
            roles=(("agent", obs_node), ("target", tgt_node), ("view", make_pred("truth"))),
            taint=Taint.clean_s1(),
        )
        j_perf_open = judge_sentence_in_situation(persp_open, u_performative, bind)
        self.assertEqual(j_perf_open.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertIn("performative_coupling_disturbance", j_perf_open.reasons)
        self.assertFalse(j_perf_open.witness["classical_zero_backaction"])
        self.assertEqual(j_perf_open.witness["disturbance"], {"truth_drift": Fraction(1, 4)})

    def test_non_boolean_fraction_and_ordinal_perspective_comparisons(self) -> None:
        bind = SituationBinding(
            domain="fractional_fibers",
            active_agent="obs_a",
            active_target="sys",
            pred_map=(
                ("high_conf", PredicateSpec("attr", subject="sys", key_or_rel="conf", target_or_value=Fraction(1, 2), op=">=")),
            ),
        )
        u_st = UnfoldingState(
            state_id="frac_s0",
            loci=(("obs_a", Locus("obs_a")), ("obs_b", Locus("obs_b")), ("sys", Locus("sys"))),
            couplings=(
                Coupling(
                    observer_locus="obs_a",
                    observed_locus="sys",
                    fiber_map=(("conf", Fraction(3, 4)), ("rank", 2)),
                    disturbance=(),
                ),
                Coupling(
                    observer_locus="obs_b",
                    observed_locus="sys",
                    fiber_map=(("conf", Fraction(1, 4)), ("rank", 5)),
                    disturbance=(),
                ),
            ),
        )

        # 1. PERSPECTIVE with PredicateSpec(op=">=", target_or_value=Fraction(1, 2))
        persp_a_high = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="persp_a_high",
            roles=(("agent", make_carrier("obs_a")), ("target", make_carrier("sys")), ("view", make_pred("high_conf"))),
            meta=(("separates_view_from_ground", True),),
        )
        self.assertEqual(
            judge_sentence_in_situation(persp_a_high, u_st, bind).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )

        persp_b_high = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="persp_b_high",
            roles=(("agent", make_carrier("obs_b")), ("target", make_carrier("sys")), ("view", make_pred("high_conf"))),
            meta=(("separates_view_from_ground", True),),
        )
        self.assertEqual(
            judge_sentence_in_situation(persp_b_high, u_st, bind).verdict,
            VerdictKind.REFUTED,
        )

        # 2. PERSPECTIVE with COMPARE inside view slot (both positive and inner-negated)
        cmp_inner = SemExpr(
            kind=OperatorKind.COMPARE,
            label="conf_gt_half",
            args=(make_carrier("conf"), make_carrier("1/2")),
            meta=(("op", ">"),),
        )
        persp_cmp = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="persp_cmp",
            roles=(("agent", make_carrier("obs_a")), ("target", make_carrier("sys")), ("view", cmp_inner)),
        )
        self.assertEqual(
            judge_sentence_in_situation(persp_cmp, u_st, bind).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )

        persp_inner_neg = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="persp_inner_neg",
            roles=(
                ("agent", make_carrier("obs_a")),
                ("target", make_carrier("sys")),
                ("view", SemExpr(kind=OperatorKind.NOT, label="not", args=(cmp_inner,))),
            ),
        )
        self.assertEqual(
            judge_sentence_in_situation(persp_inner_neg, u_st, bind).verdict,
            VerdictKind.REFUTED,
        )

        # 3. Standalone COMPARE over two PERSPECTIVE Coupling.fiber_map entries (Fraction & ordinal int)
        persp_a_conf = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="pa_conf",
            roles=(("agent", make_carrier("obs_a")), ("target", make_carrier("sys")), ("view", make_pred("conf"))),
        )
        persp_b_conf = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="pb_conf",
            roles=(("agent", make_carrier("obs_b")), ("target", make_carrier("sys")), ("view", make_pred("conf"))),
        )
        cmp_ab = SemExpr(
            kind=OperatorKind.COMPARE,
            label="a_gt_b",
            args=(persp_a_conf, persp_b_conf),
            meta=(("op", ">"),),
        )
        j_cmp = judge_sentence_in_situation(cmp_ab, u_st, bind)
        self.assertEqual(j_cmp.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertEqual(j_cmp.witness["lhs_value"], Fraction(3, 4))
        self.assertEqual(j_cmp.witness["rhs_value"], Fraction(1, 4))

        # Ordinal rank comparison: obs_a.rank (2) < obs_b.rank (5)
        persp_a_rank = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="pa_rank",
            roles=(("agent", make_carrier("obs_a")), ("target", make_carrier("sys")), ("view", make_pred("rank"))),
        )
        persp_b_rank = SemExpr(
            kind=OperatorKind.PERSPECTIVE,
            label="pb_rank",
            roles=(("agent", make_carrier("obs_b")), ("target", make_carrier("sys")), ("view", make_pred("rank"))),
        )
        cmp_rank_lt = SemExpr(
            kind=OperatorKind.COMPARE,
            label="rank_lt",
            args=(persp_a_rank, persp_b_rank),
            meta=(("op", "<"),),
        )
        self.assertEqual(
            judge_sentence_in_situation(cmp_rank_lt, u_st, bind).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )


class TestM7a2AstAndHygiene(unittest.TestCase):
    """AST checks verifying 0 bare assert, 0 float literals, 0 non-docstring CJK, and 0 _collect_text."""

    def test_m7a2_files_ast_hygiene_and_evaluator_invariants(self) -> None:
        pkg_root = Path(__file__).resolve().parents[1]
        owned_paths = (
            pkg_root / "situation.py",
            pkg_root / "verb_schemas.py",
            pkg_root / "evaluator.py",
            Path(__file__).resolve(),
        )
        assert_hits: list[str] = []
        float_hits: list[str] = []
        for path in owned_paths:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    assert_hits.append(f"{path.name}:{node.lineno}")
                elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                    float_hits.append(f"{path.name}:{node.lineno}")

        self.assertEqual(assert_hits, [], f"Bare assert found: {assert_hits}")
        self.assertEqual(float_hits, [], f"Float literal found: {float_hits}")

        eval_src = (pkg_root / "evaluator.py").read_text(encoding="utf-8")
        self.assertEqual(eval_src.count("_collect_text"), 0)
        eval_tree = ast.parse(eval_src, filename="evaluator.py")
        doc_ids = _docstring_node_ids(eval_tree)
        cjk_hits = [
            node.lineno
            for node in ast.walk(eval_tree)
            if isinstance(node, ast.Constant)
            and isinstance(node.value, str)
            and id(node) not in doc_ids
            and _CJK_RE.search(node.value)
        ]
        self.assertEqual(cjk_hits, [], f"Non-docstring CJK found in evaluator.py: {cjk_hits}")


if __name__ == "__main__":
    unittest.main()
