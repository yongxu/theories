"""Adversarial Gate 2 regression tests for Stage v7a (`PRC9`).

Pure Python 3.11+ stdlib; safe under ``python3 -B -O`` (zero bare ``assert``
statements, zero ``float`` literals).
"""

from __future__ import annotations

import json
import unittest
from fractions import Fraction

from daoli.semantic_compiler.algebra import OperatorKind
from daoli.semantic_compiler.evaluator import VerdictKind, judge_sentence_in_situation
from daoli.semantic_compiler.parser import compile_chinese_sentence
from daoli.semantic_compiler.situation import (
    Coupling,
    Locus,
    PredicateSpec,
    SituationBinding,
    UnfoldingState,
)


class TestV7aAdversarialRegressions(unittest.TestCase):
    """Regression probes capturing reproducible Stage v7a failures."""

    def test_branch_taint_json_serializable_for_fouze_and_or(self) -> None:
        """Frame 5c (`否则`) and Frame 8 (`或`) must record str branch names in BranchTaint."""
        cases = (
            "若常@频稳，则动，否则止。",
            "若开，否则止。",
            "开，否则止。",
            "或开，或止。",
        )
        for sent in cases:
            with self.subTest(sentence=sent):
                res = compile_chinese_sentence(sent)
                self.assertIsNotNone(res.expr)
                expr = res.expr
                if expr is None:
                    self.fail("Expected compiled SemExpr")
                for bt in expr.taint.branch_taints:
                    self.assertIsInstance(bt.branch, str)
                    self.assertIsInstance(bt.label, str)
                serialized = json.dumps(expr.to_dict(), ensure_ascii=False)
                self.assertIsInstance(serialized, str)

    def test_negated_non_boolean_comparison_in_putative_coupling(self) -> None:
        """`彼以为其流非不高于二分之一` must negate `<= 1/2` rather than building `CARRIER('流非')`."""
        sent = "彼以为其流非不高于二分之一。"
        res = compile_chinese_sentence(sent)
        self.assertTrue(res.ok, res.diagnostics)
        self.assertIsNotNone(res.expr)
        expr = res.expr
        if expr is None:
            self.fail("Expected compiled SemExpr")
        view_node = dict(expr.roles).get("view")
        self.assertIsNotNone(view_node)
        if view_node is None:
            self.fail("Expected view role on PERSPECTIVE")
        self.assertIs(view_node.kind, OperatorKind.NOT)
        self.assertNotIn("流非", view_node.label)

        bind = SituationBinding(
            domain="putative_cmp_neg",
            entity_map=(("彼", "彼"), ("实", "实"), ("流", "flow")),
            attr_map=(("流", "flow"),),
            active_agent="彼",
            active_target="实",
            active_prop="实",
        )
        high_state = UnfoldingState(
            state_id="high_flow",
            loci=(("彼", Locus("彼")), ("实", Locus("实", attrs=(("flow", Fraction(1, 4)),)))),
            couplings=(Coupling("彼", "实", fiber_map=(("flow", Fraction(3, 4)),)),),
        )
        boundary_state = UnfoldingState(
            state_id="half_flow",
            loci=(("彼", Locus("彼")), ("实", Locus("实", attrs=(("flow", Fraction(3, 4)),)))),
            couplings=(Coupling("彼", "实", fiber_map=(("flow", Fraction(1, 2)),)),),
        )
        j_high = judge_sentence_in_situation(sent, high_state, bind)
        j_half = judge_sentence_in_situation(sent, boundary_state, bind)
        self.assertIs(j_high.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertIs(j_half.verdict, VerdictKind.REFUTED)

    def test_putative_perspective_missing_fiber_key_stays_undecided(self) -> None:
        """Putative `彼以为实稳` must return UNDECIDED when `stable` is absent from fiber_map."""
        u_state = UnfoldingState(
            state_id="partial_fiber",
            loci=(
                ("彼", Locus("彼")),
                ("实", Locus("实", attrs=(("truth", False), ("stable", True)))),
            ),
            couplings=(
                Coupling("彼", "实", fiber_map=(("truth", True),), disturbance=()),
            ),
        )
        bind = SituationBinding(
            domain="partial_fiber",
            entity_map=(("彼", "彼"), ("实", "实")),
            attr_map=(("真", "truth"), ("稳", "stable")),
            pred_map=(
                ("真", PredicateSpec("attr", subject="实", key_or_rel="truth", target_or_value=True)),
                ("稳", PredicateSpec("attr", subject="实", key_or_rel="stable", target_or_value=True)),
            ),
            active_agent="彼",
            active_target="实",
            active_prop="实",
        )
        judgment = judge_sentence_in_situation("彼以为实稳。", u_state, bind)
        self.assertIs(judgment.verdict, VerdictKind.UNDECIDED)

    def test_incomplete_ruo_fouze_conditional_does_not_bind_ruo_as_agent(self) -> None:
        """`若开，否则止。` must strip leading `若` instead of binding `若` as `agent` of `开`."""
        res = compile_chinese_sentence("若开，否则止。")
        self.assertIsNotNone(res.expr)
        expr = res.expr
        if expr is None:
            self.fail("Expected compiled SemExpr")
        self.assertNotIn("不若开", res.natural_zh)
        ante = expr.args[0]
        inner = ante.args[0] if ante.kind is OperatorKind.NOT and ante.args else ante
        agent_role = dict(inner.roles).get("agent")
        if agent_role is not None:
            self.assertNotEqual(agent_role.label, "若")


if __name__ == "__main__":
    unittest.main()
