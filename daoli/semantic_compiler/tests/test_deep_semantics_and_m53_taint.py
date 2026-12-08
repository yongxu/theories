"""M7a-3 tests: deep syntax, multi-layer negation, couplings, FW1/FW2, and M5.3 taint."""

from __future__ import annotations

import ast
import json
import shutil
import subprocess
import unittest
from fractions import Fraction
from pathlib import Path

from daoli.canonical_lexicon import (
    CHANG_THREE_WAY_SPLIT,
    CLASSICAL_REDUCTIONS_WALL3,
    F5_TEMPORAL_LEXICON,
    PositionalShiftMode,
)
from daoli.semantic_compiler.algebra import (
    BranchTaint,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    branch_taint,
    check_fw1_promotion,
    enforce_fw1_stratum,
    make_and,
    make_carrier,
    make_fw1_window,
    make_fw2_offer,
    make_implies,
    make_meta_quote,
    make_not,
    make_pred,
    meta_dict,
    polarity_check_fw2,
    role_dict,
)
from daoli.semantic_compiler.bridge_cgg import (
    check_cgg_fw2,
    expr_to_cgg_wire,
    verify_expr_via_cgg_wasm,
)
from daoli.semantic_compiler.evaluator import VerdictKind, judge_sentence_in_situation
from daoli.semantic_compiler.parser import compile_chinese_sentence
from daoli.semantic_compiler.situation import (
    Coupling,
    Locus,
    PredicateSpec,
    SituationBinding,
    UnfoldingState,
)


_TESTS_DIR = Path(__file__).resolve().parent
_SC_DIR = _TESTS_DIR.parent
_REPO_ROOT = _SC_DIR.parent.parent
_ELAB_WASM = (
    _REPO_ROOT
    / "daoli-wasm"
    / "target"
    / "wasm32-unknown-unknown"
    / "release"
    / "daoli_elab_wasm.wasm"
)


def _find_node() -> str | None:
    for cand in (
        shutil.which("node"),
        "/opt/homebrew/bin/node",
        "/opt/homebrew/Cellar/node/23.11.0/bin/node",
        "/usr/local/bin/node",
    ):
        if cand and Path(cand).is_file():
            return cand
    return None


def _invoke_elab_wasm(op: int, req: dict[str, object]) -> dict[str, object]:
    node = _find_node()
    if node is None:
        raise RuntimeError("node binary not available for daoli_elab_wasm test")
    script = (
        "const fs = require('fs');\n"
        "const [wasmPath, opStr, payload] = process.argv.slice(1);\n"
        "(async () => {\n"
        "  const bytes = fs.readFileSync(wasmPath);\n"
        "  const { instance } = await WebAssembly.instantiate(bytes, {});\n"
        "  const ex = instance.exports;\n"
        "  const data = Buffer.from(payload, 'utf8');\n"
        "  const ptr = ex.daoli_alloc(data.length);\n"
        "  new Uint8Array(ex.memory.buffer, ptr, data.length).set(data);\n"
        "  const packed = ex.daoli_invoke(Number(opStr), ptr, data.length);\n"
        "  const hi = Number((BigInt(packed) >> 32n) & 0xffffffffn);\n"
        "  const lo = Number(BigInt(packed) & 0xffffffffn);\n"
        "  const out = Buffer.from(ex.memory.buffer, hi, lo).toString('utf8');\n"
        "  process.stdout.write(out);\n"
        "})().catch((err) => { process.stderr.write(String(err)); process.exit(2); });\n"
    )
    proc = subprocess.run(
        [node, "-e", script, str(_ELAB_WASM), str(op), json.dumps(req, ensure_ascii=False)],
        capture_output=True,
        text=True,
        check=True,
        timeout=20,
    )
    return json.loads(proc.stdout)


def _unwrap_neg_chain(expr: SemExpr) -> tuple[tuple[str, ...], SemExpr]:
    labels: list[str] = []
    cur = expr
    while cur.kind is OperatorKind.NOT and cur.args:
        labels.append(cur.label)
        cur = cur.args[0]
    return tuple(labels), cur


def _default_binding() -> SituationBinding:
    return SituationBinding(
        domain="deep_syntax_test",
        entity_map=(("此", "ground"), ("彼", "彼"), ("开阀", "ground")),
        attr_map=(
            ("稳", "稳"),
            ("危", "危"),
            ("真", "真"),
            ("值", "值"),
            ("流", "流"),
            ("稳度", "稳度"),
            ("开阀", "开阀"),
        ),
        pred_map=(
            ("稳", PredicateSpec("attr", subject="ground", key_or_rel="稳", target_or_value=True, op="==")),
            ("危", PredicateSpec("attr", subject="ground", key_or_rel="危", target_or_value=True, op="==")),
            ("真", PredicateSpec("attr", subject="ground", key_or_rel="真", target_or_value=True, op="==")),
            ("开阀", PredicateSpec("attr", subject="ground", key_or_rel="开阀", target_or_value=True, op="==")),
        ),
        active_agent="彼",
        active_target="ground",
    )


def _make_perspective_state(
    *,
    peer_truth: bool,
    peer_val: Fraction,
    peer_flow: Fraction,
    disturbance: tuple[tuple[str, int | Fraction], ...] = (),
) -> tuple[UnfoldingState, SituationBinding]:
    loci = (
        (
            "ground",
            Locus(
                locus_id="ground",
                kind="state",
                attrs=(
                    ("稳", True),
                    ("危", False),
                    ("开阀", True),
                    ("稳度", Fraction(3, 4)),
                    ("值", Fraction(1, 3)),
                    ("真", True),
                ),
            ),
        ),
        (
            "彼",
            Locus(
                locus_id="彼",
                kind="observer",
                attrs=(("真", peer_truth), ("值", peer_val), ("流", peer_flow)),
            ),
        ),
    )
    couplings = (
        Coupling(
            observer_locus="彼",
            observed_locus="ground",
            fiber_map=(
                ("真", peer_truth),
                ("值", peer_val),
                ("流", peer_flow),
                ("稳度", Fraction(3, 4)),
            ),
            disturbance=disturbance,
        ),
    )
    unfolding = UnfoldingState(
        state_id="deep_syntax_s0",
        loci=loci,
        couplings=couplings,
    )
    return unfolding, _default_binding()


class TestMultiLayerNegationAndCouplings(unittest.TestCase):
    def test_putative_outer_and_inner_negation_nesting(self) -> None:
        r_dbl = compile_chinese_sentence("彼不以为不真。")
        self.assertTrue(r_dbl.ok)
        self.assertIsNotNone(r_dbl.expr)
        self.assertEqual(r_dbl.expr.kind, OperatorKind.NOT)
        self.assertEqual(r_dbl.expr.label, "不")
        persp = r_dbl.expr.args[0]
        self.assertEqual(persp.kind, OperatorKind.PERSPECTIVE)
        view_dbl = role_dict(persp)["view"]
        self.assertEqual(view_dbl.kind, OperatorKind.NOT)
        self.assertEqual(view_dbl.label, "不")
        self.assertEqual(view_dbl.args[0].kind, OperatorKind.PRED)
        self.assertEqual(view_dbl.args[0].label, "真")

        r_inner = compile_chinese_sentence("彼以为不真。")
        self.assertTrue(r_inner.ok)
        self.assertIsNotNone(r_inner.expr)
        self.assertEqual(r_inner.expr.kind, OperatorKind.PERSPECTIVE)
        view_inner = role_dict(r_inner.expr)["view"]
        self.assertEqual(view_inner.kind, OperatorKind.NOT)
        self.assertEqual(view_inner.args[0].label, "真")

        st_false, bind_false = _make_perspective_state(
            peer_truth=False,
            peer_val=Fraction(2, 3),
            peer_flow=Fraction(4, 1),
        )
        st_true, bind_true = _make_perspective_state(
            peer_truth=True,
            peer_val=Fraction(1, 4),
            peer_flow=Fraction(2, 1),
        )
        self.assertEqual(
            judge_sentence_in_situation("彼以为不真。", st_false, bind_false).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )
        self.assertEqual(
            judge_sentence_in_situation("彼不以为不真。", st_false, bind_false).verdict,
            VerdictKind.REFUTED,
        )
        self.assertEqual(
            judge_sentence_in_situation("彼以为不真。", st_true, bind_true).verdict,
            VerdictKind.REFUTED,
        )
        self.assertEqual(
            judge_sentence_in_situation("彼不以为不真。", st_true, bind_true).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )

    def test_arbitrary_depth_negation_chains_and_evaluation(self) -> None:
        cases = (
            ("非不稳。", ("非", "不"), VerdictKind.HOLD_WITHIN_WINDOW),
            ("不非不稳。", ("不", "非", "不"), VerdictKind.REFUTED),
            ("非不未稳。", ("非", "不", "未"), VerdictKind.REFUTED),
            ("不非不未稳。", ("不", "非", "不", "未"), VerdictKind.HOLD_WITHIN_WINDOW),
        )
        st, bind = _make_perspective_state(
            peer_truth=True,
            peer_val=Fraction(3, 4),
            peer_flow=Fraction(4, 1),
        )
        for sent, expected_labels, expected_verdict in cases:
            with self.subTest(sent=sent):
                res = compile_chinese_sentence(sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                labels, core = _unwrap_neg_chain(res.expr)
                self.assertEqual(labels, expected_labels)
                self.assertEqual(core.kind, OperatorKind.PRED)
                self.assertEqual(core.label, "稳")
                j = judge_sentence_in_situation(sent, st, bind)
                self.assertEqual(j.verdict, expected_verdict)

        r_deep_persp = compile_chinese_sentence("彼非不以为不真。")
        self.assertTrue(r_deep_persp.ok)
        outer_labels, inner_persp = _unwrap_neg_chain(r_deep_persp.expr)
        self.assertEqual(outer_labels, ("非", "不"))
        self.assertEqual(inner_persp.kind, OperatorKind.PERSPECTIVE)
        self.assertEqual(
            judge_sentence_in_situation("彼非不以为不真。", st, bind).verdict,
            VerdictKind.REFUTED,
        )

    def test_non_boolean_fraction_and_ordinal_coupling_comparisons(self) -> None:
        r_gt = compile_chinese_sentence("彼以为其值高于二分之一。")
        r_not_lt = compile_chinese_sentence("彼不以为其流小于三。")
        r_half = compile_chinese_sentence("稳度过半。")
        for res in (r_gt, r_not_lt, r_half):
            self.assertTrue(res.ok, res.diagnostics)

        cmp_gt = role_dict(r_gt.expr)["view"]
        self.assertEqual(cmp_gt.kind, OperatorKind.COMPARE)
        self.assertEqual(meta_dict(cmp_gt).get("op"), ">")
        self.assertEqual(meta_dict(cmp_gt.args[1]).get("value"), Fraction(1, 2))

        cmp_lt = role_dict(r_not_lt.expr.args[0])["view"]
        self.assertEqual(cmp_lt.kind, OperatorKind.COMPARE)
        self.assertEqual(meta_dict(cmp_lt).get("op"), "<")
        self.assertEqual(meta_dict(cmp_lt.args[1]).get("value"), 3)

        self.assertEqual(r_half.expr.kind, OperatorKind.COMPARE)
        self.assertEqual(meta_dict(r_half.expr.args[1]).get("value"), Fraction(1, 2))

        # Both zero-backaction (disturbance=()) and performative (disturbance != ())
        # evaluate exact Fraction coupling comparisons identically while tracking disturbance.
        for disturbance in ((), (("值_drift", Fraction(1, 8)),)):
            st_hi, bind_hi = _make_perspective_state(
                peer_truth=True,
                peer_val=Fraction(3, 4),
                peer_flow=Fraction(7, 2),
                disturbance=disturbance,
            )
            st_lo, bind_lo = _make_perspective_state(
                peer_truth=True,
                peer_val=Fraction(1, 3),
                peer_flow=Fraction(5, 2),
                disturbance=disturbance,
            )
            j_gt_hi = judge_sentence_in_situation("彼以为其值高于二分之一。", st_hi, bind_hi)
            self.assertEqual(j_gt_hi.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
            self.assertEqual(j_gt_hi.witness["classical_zero_backaction"], len(disturbance) == 0)

            self.assertEqual(
                judge_sentence_in_situation("彼以为其值高于二分之一。", st_lo, bind_lo).verdict,
                VerdictKind.REFUTED,
            )
            self.assertEqual(
                judge_sentence_in_situation("彼不以为其流小于三。", st_hi, bind_hi).verdict,
                VerdictKind.HOLD_WITHIN_WINDOW,
            )
            self.assertEqual(
                judge_sentence_in_situation("彼不以为其流小于三。", st_lo, bind_lo).verdict,
                VerdictKind.REFUTED,
            )
            self.assertEqual(
                judge_sentence_in_situation("稳度过半。", st_hi, bind_hi).verdict,
                VerdictKind.HOLD_WITHIN_WINDOW,
            )
            self.assertEqual(
                judge_sentence_in_situation("彼以为其值不低于二分之一。", st_hi, bind_hi).verdict,
                VerdictKind.HOLD_WITHIN_WINDOW,
            )
            self.assertEqual(
                judge_sentence_in_situation("彼以为其流不高于4。", st_hi, bind_hi).verdict,
                VerdictKind.HOLD_WITHIN_WINDOW,
            )
            self.assertEqual(
                judge_sentence_in_situation("彼以为其值等于四分之三。", st_hi, bind_hi).verdict,
                VerdictKind.HOLD_WITHIN_WINDOW,
            )
            self.assertEqual(
                judge_sentence_in_situation("彼以为其值不等于三分之一。", st_hi, bind_hi).verdict,
                VerdictKind.HOLD_WITHIN_WINDOW,
            )


class TestChangSplitF5TemporalWall1AndWall3(unittest.TestCase):
    def test_chang_three_way_split_and_all_28_f5_tokens_across_fw1(self) -> None:
        self.assertEqual(len(F5_TEMPORAL_LEXICON), 28)
        self.assertEqual(
            tuple(CHANG_THREE_WAY_SPLIT.keys()),
            ("常[恒]", "常[频]", "常[纲]"),
        )

        r_heng = compile_chinese_sentence("常@恒稳。")
        r_pin = compile_chinese_sentence("常@频稳。")
        r_gang = compile_chinese_sentence("常@纲正。")
        self.assertTrue(r_heng.ok, r_heng.diagnostics)
        self.assertTrue(r_pin.ok, r_pin.diagnostics)
        self.assertTrue(r_gang.ok, r_gang.diagnostics)
        self.assertEqual(r_heng.expr.taint.stratum, Stratum.S1)
        self.assertEqual(r_pin.expr.taint.stratum, Stratum.S2)
        self.assertEqual(r_gang.expr.taint.stratum, Stratum.S3)
        self.assertIn("fw2:常@gang", r_gang.expr.taint.offers)

        for tok, spec in F5_TEMPORAL_LEXICON.items():
            with self.subTest(f5_token=tok):
                sent = f"{tok}稳。"
                res = compile_chinese_sentence(sent)
                self.assertEqual(
                    res.unmapped_glyphs,
                    (),
                    f"Unexpected unmapped in {sent}: {res.unmapped_glyphs}",
                )
                expected_stratum = Stratum(spec["stratum"])
                self.assertEqual(res.expr.taint.stratum, expected_stratum)
                if expected_stratum is Stratum.S2:
                    self.assertTrue(check_fw1_promotion(res.expr)[0])
                    bad_prom = compile_chinese_sentence(f"若{tok}稳，则常@恒稳。")
                    self.assertFalse(bad_prom.ok)
                    self.assertIn("E-FW1-ETERNAL-PROMOTION", [d.code for d in bad_prom.diagnostics])
                    denial = compile_chinese_sentence(f"非若{tok}稳则常@恒稳。")
                    self.assertTrue(denial.ok, denial.diagnostics)

    def test_fw1_stratum_enforcement_helpers(self) -> None:
        forged_fw1 = SemExpr(
            OperatorKind.FW1_WINDOW,
            "有限可道",
            args=(make_pred("道"),),
            taint=Taint.clean_s1(),
        )
        with self.assertRaises(FirewallError) as cm:
            enforce_fw1_stratum(forged_fw1)
        self.assertEqual(cm.exception.code, "E-FW1-ETERNAL-PROMOTION")

        clean_fw1 = make_fw1_window(make_pred("道"), 8, label="有限可道")
        self.assertEqual(clean_fw1.taint.stratum, Stratum.S2)
        self.assertTrue(check_fw1_promotion(clean_fw1)[0])

        s2_to_s1 = make_implies(
            SemExpr(
                OperatorKind.PRED,
                "常@频稳",
                taint=Taint.s2(),
                meta=(("f5_role", "empirical_frequency"), ("f5_stratum", "S2")),
            ),
            SemExpr(
                OperatorKind.PRED,
                "常@恒稳",
                taint=Taint.clean_s1(),
                meta=(("f5_role", "eternal_invariant"), ("temporal_aspect", "常@恒")),
            ),
        )
        ok_fw1, errs_fw1 = check_fw1_promotion(s2_to_s1)
        self.assertFalse(ok_fw1)
        self.assertTrue(any("E-FW1-ETERNAL-PROMOTION" in e for e in errs_fw1))
        ok_neg, errs_neg = check_fw1_promotion(make_not(s2_to_s1, label="非"))
        self.assertTrue(ok_neg, errs_neg)

    def test_wall3_fouze_decomposition_and_existing_or(self) -> None:
        self.assertIn("否则", CLASSICAL_REDUCTIONS_WALL3)
        res = compile_chinese_sentence("若开阀则稳，否则危。")
        self.assertTrue(res.ok, res.diagnostics)
        expr = res.expr
        self.assertEqual(expr.kind, OperatorKind.AND)
        self.assertEqual(meta_dict(expr).get("wall3_reduction"), "不·然·则")
        self.assertEqual(len(expr.args), 2)
        pos_branch, else_branch = expr.args
        self.assertEqual(pos_branch.kind, OperatorKind.IMPLIES)
        self.assertEqual(else_branch.kind, OperatorKind.IMPLIES)
        self.assertEqual(else_branch.args[0].kind, OperatorKind.NOT)
        self.assertEqual(else_branch.args[0].label, "不然")

        st_open_safe, bind = _make_perspective_state(
            peer_truth=True, peer_val=Fraction(1, 2), peer_flow=Fraction(1, 1)
        )
        self.assertEqual(
            judge_sentence_in_situation("若开阀则稳，否则危。", st_open_safe, bind).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )

        st_closed_danger = UnfoldingState(
            state_id="closed_danger",
            loci=(
                (
                    "ground",
                    Locus(
                        locus_id="ground",
                        kind="state",
                        attrs=(("开阀", False), ("稳", False), ("危", True)),
                    ),
                ),
            ),
        )
        self.assertEqual(
            judge_sentence_in_situation("若开阀则稳，否则危。", st_closed_danger, bind).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )

        st_closed_safe = UnfoldingState(
            state_id="closed_safe",
            loci=(
                (
                    "ground",
                    Locus(
                        locus_id="ground",
                        kind="state",
                        attrs=(("开阀", False), ("稳", False), ("危", False)),
                    ),
                ),
            ),
        )
        self.assertEqual(
            judge_sentence_in_situation("若开阀则稳，否则危。", st_closed_safe, bind).verdict,
            VerdictKind.REFUTED,
        )

        # Disjunction `抑或` and `或…或…` map to existing `OperatorKind.OR`
        for dis_sent in ("开阀，抑或闭阀。", "或开阀，或闭阀。"):
            r_or = compile_chinese_sentence(dis_sent)
            self.assertTrue(r_or.ok, r_or.diagnostics)
            self.assertEqual(r_or.expr.kind, OperatorKind.OR)


class TestPositionalSpecializationsMingYiShiDong(unittest.TestCase):
    def test_ming_dong_yi_dong_shi_dong_specializations(self) -> None:
        r_ming_redup = compile_chinese_sentence("君君，臣臣。")
        r_ming_trans = compile_chinese_sentence("名之。")
        r_yi = compile_chinese_sentence("老吾老。")
        r_yi_put = compile_chinese_sentence("彼以为真。")
        r_shi = compile_chinese_sentence("使稳。")

        for res in (r_ming_redup, r_ming_trans, r_yi, r_yi_put, r_shi):
            self.assertTrue(res.ok, res.diagnostics)

        self.assertEqual(
            meta_dict(r_ming_redup.expr.args[0]).get("positional_shift"),
            PositionalShiftMode.MING_DONG.value,
        )
        self.assertEqual(
            meta_dict(r_ming_trans.expr).get("positional_shift"),
            PositionalShiftMode.MING_DONG.value,
        )
        self.assertEqual(meta_dict(r_ming_trans.expr).get("positional_shift_zh"), "名动")

        for expr_yi in (r_yi.expr, r_yi_put.expr):
            self.assertEqual(expr_yi.kind, OperatorKind.PERSPECTIVE)
            self.assertEqual(
                meta_dict(expr_yi).get("positional_shift"),
                PositionalShiftMode.YI_DONG.value,
            )
            self.assertEqual(meta_dict(expr_yi).get("positional_shift_zh"), "意动")

        self.assertEqual(r_shi.expr.kind, OperatorKind.DO_INTERVENE)
        self.assertEqual(
            meta_dict(r_shi.expr).get("positional_shift"),
            PositionalShiftMode.SHI_DONG.value,
        )
        self.assertEqual(meta_dict(r_shi.expr).get("positional_shift_zh"), "使动")
        self.assertTrue(meta_dict(r_shi.expr).get("causal_pass_through"))


class TestBranchTaintAndM53CrossModuleTaint(unittest.TestCase):
    def test_branch_taint_pinpoints_offending_branch_keeps_clean_sibling(self) -> None:
        clean_left = make_pred("稳", make_carrier("水"))
        s3_node = make_fw2_offer(
            "fw2:当@应",
            make_pred("守", make_carrier("律")),
            label="当@应",
        )
        bad_right = make_implies(make_pred("定"), s3_node, label="推")
        compound = make_and((clean_left, bad_right), label="与")

        ok_fw2, errs = polarity_check_fw2(compound)
        self.assertFalse(ok_fw2)
        self.assertTrue(any("E-FW2-SMUGGLE" in e and "root.args[1]" in e for e in errs))

        bt_report = branch_taint(compound)
        self.assertFalse(bt_report["ok"])
        records = {b["branch"]: b for b in bt_report["top_branches"]}
        self.assertIn("root.args[0]", records)
        self.assertIn("root.args[1]", records)
        self.assertTrue(records["root.args[0]"]["clean"])
        self.assertEqual(records["root.args[0]"]["errors"], [])
        self.assertFalse(records["root.args[1]"]["clean"])
        self.assertTrue(any("E-FW2-SMUGGLE" in e for e in records["root.args[1]"]["errors"]))
        self.assertIn("root.args[0]", bt_report["clean_branches"])

        # Reading [U] leakage into clean sibling compound pinpoints exact offending branch
        reading_u = SemExpr(
            OperatorKind.CARRIER,
            "读态",
            taint=Taint.reading_u(),
            meta=(("reading", True),),
        )
        forged_mix = SemExpr(
            OperatorKind.AND,
            "与",
            args=(clean_left, reading_u),
            taint=Taint.clean_s1(),
        )
        ok_u, errs_u = polarity_check_fw2(forged_mix)
        self.assertFalse(ok_u)
        self.assertTrue(any("E-READ-IMPORT" in e and "root.args[1]" in e for e in errs_u))
        u_recs = {b["branch"]: b for b in branch_taint(forged_mix)["top_branches"]}
        self.assertTrue(u_recs["root.args[0]"]["clean"])
        self.assertFalse(u_recs["root.args[1]"]["clean"])

        # Parent taint-drop over S3 offer child triggers E-FW2-TAINT-DROP
        dropped_parent = SemExpr(
            OperatorKind.AND,
            "伪净",
            args=(clean_left, s3_node),
            taint=Taint(
                stratum=Stratum.S1,
                branch_taints=(
                    BranchTaint(
                        branch="rhs",
                        label=s3_node.label,
                        kind=s3_node.kind.value,
                        stratum=Stratum.S3,
                        offers=s3_node.taint.offers,
                    ),
                ),
            ),
        )
        ok_drop, errs_drop = polarity_check_fw2(dropped_parent)
        self.assertFalse(ok_drop)
        self.assertTrue(any("E-FW2-TAINT-DROP" in e for e in errs_drop))

        # META_QUOTE cleanly seals [U]
        quoted = make_meta_quote("obs_trace")
        ok_q, errs_q = polarity_check_fw2(quoted)
        self.assertTrue(ok_q, errs_q)
        self.assertFalse(check_cgg_fw2(bad_right)["ok"])
        self.assertFalse(check_cgg_fw2(forged_mix)["ok"])
        wire = expr_to_cgg_wire(compound)
        self.assertEqual(wire["taint"]["stratum"], "S3")

    def test_chinese_adversarial_sentences_across_python_and_cgg_wasm_op12(self) -> None:
        # Clean S1, S2, S3-denial pass both Python parser and CGG WASM Op 12
        for clean_sent in ("止，以久也。", "道可道，非常道。", "律不推常@纲守之。"):
            res = compile_chinese_sentence(clean_sent)
            self.assertTrue(res.ok, (clean_sent, res.diagnostics))
            wasm_chk = verify_expr_via_cgg_wasm(res.expr)
            self.assertTrue(wasm_chk.get("ok"), (clean_sent, wasm_chk))

        # Positive S1 -> S3 smuggle rejected by both Python and CGG WASM Op 12
        smuggled = compile_chinese_sentence("稳推常@纲守之。")
        self.assertFalse(smuggled.ok)
        self.assertIn("E-FW2-SMUGGLE", [d.code for d in smuggled.diagnostics])
        self.assertFalse(verify_expr_via_cgg_wasm(smuggled.expr).get("ok"))

        # Compound sentence keeps clean S1 conjunct provenance clean while pinpointing smuggled conjunct
        mixed = compile_chinese_sentence("止，以久也。稳推常@纲守之。")
        self.assertFalse(mixed.ok)
        self.assertIn("E-FW2-SMUGGLE", [d.code for d in mixed.diagnostics])
        bt_mixed = branch_taint(mixed.expr)
        recs = {b["branch"]: b for b in bt_mixed["top_branches"]}
        self.assertTrue(recs["root.args[0]"]["clean"])
        self.assertFalse(recs["root.args[1]"]["clean"])
        self.assertEqual(recs["root.args[0]"]["stratum"], "S1")
        self.assertEqual(recs["root.args[1]"]["stratum"], "S3")

        # Reading [U] root/import constructed from parsed S1 dynamics fails E-READ-IMPORT in Python & WASM
        parsed_s1 = compile_chinese_sentence("止，以久也。").expr
        self.assertIsNotNone(parsed_s1)
        reading_leaf = SemExpr(
            OperatorKind.CARRIER,
            "读迹",
            taint=Taint.reading_u(),
            meta=(("reading", True),),
        )
        with self.assertRaises(FirewallError) as cm_u:
            make_and((parsed_s1, reading_leaf))
        self.assertEqual(cm_u.exception.code, "E-READ-IMPORT")

        u_leak = SemExpr(
            OperatorKind.AND,
            "与",
            args=(parsed_s1, reading_leaf),
            taint=Taint.clean_s1(),
        )
        self.assertFalse(polarity_check_fw2(u_leak)[0])
        wasm_u = verify_expr_via_cgg_wasm(u_leak)
        self.assertFalse(wasm_u.get("ok"))
        self.assertIn(wasm_u.get("status"), ("REJECTED_FW2", "REJECTED_READING_U"))
        self.assertEqual(wasm_u["errors"][0]["python_code"], "E-READ-IMPORT")

        # Anchored S3 violates FW2 both at Python SemExpr construction and in CGG WASM Op 12
        with self.assertRaises(FirewallError) as cm_anc:
            SemExpr(
                OperatorKind.FW2_OFFER,
                "常@纲",
                args=(parsed_s1,),
                taint=Taint.s3("fw2:常@纲"),
                lean_anchors=("Becoming.Kernel.Modal.box_idemp",),
            )
        self.assertEqual(cm_anc.exception.code, "E-FW2-SMUGGLE")

        s3_clean_offer = make_fw2_offer("fw2:常@gang", parsed_s1, label="常@纲")
        wire_s3_anc = expr_to_cgg_wire(s3_clean_offer)
        wire_s3_anc["ast"]["lean_anchors"] = ["Becoming.Kernel.Modal.box_idemp"]
        wasm_anc = verify_expr_via_cgg_wasm(wire_s3_anc)
        self.assertFalse(wasm_anc.get("ok"))

    def test_m53_elab_wasm_multi_module_yin_dag_taint(self) -> None:
        if not _ELAB_WASM.is_file() or _find_node() is None:
            self.skipTest("daoli_elab_wasm.wasm or node not available")

        # Mirror Python S1/S3/U modules in M5.3 multi-module `引` DAG (`daoli_elab_wasm.wasm` Op 1)
        mod_s1 = "prelude; def s1_inv : DBool := btrue;"
        mod_s3 = 'prelude; offer o (id := 7) : "normative_direction"; def s3_dir [S3@7] : DBool := btrue;'
        mod_u = 'prelude; reading obs (id := 9) : "empirical_trace"; def u_read : DBool := btrue;'

        # 1. Taint drop across `引`: Main claims [S1] while importing S3@7 module -> E-FW2-TAINT-DROP
        res_drop = _invoke_elab_wasm(
            1,
            {
                "entry": "Main",
                "modules": {
                    "S3Mod": mod_s3,
                    "Main": "引 S3Mod [S1]; theorem t : DEq DBool btrue btrue := by { rfl };",
                },
            },
        )
        self.assertFalse(res_drop.get("ok"))
        self.assertEqual(res_drop.get("code"), "E-FW2-TAINT-DROP")

        # 2. Reading [U] import into dynamics theorem -> E-READ-IMPORT
        res_read = _invoke_elab_wasm(
            1,
            {
                "entry": "Main",
                "modules": {
                    "UMod": mod_u,
                    "Main": "引 UMod; theorem t : DEq DBool btrue btrue := by { rfl };",
                },
            },
        )
        self.assertFalse(res_read.get("ok"))
        self.assertEqual(res_read.get("code"), "E-READ-IMPORT")

        # 3. Smuggling an S3 offer with a Lean anchor / S3 value into S1 theorem
        res_anchor = _invoke_elab_wasm(
            1,
            {
                "source": '引入序; 愿景 bad_offer (id := 3) [形式锚] : "smuggled"; 定理 dummy : DTrue := DTrue.intro;',
            },
        )
        self.assertFalse(res_anchor.get("ok"))
        self.assertEqual(res_anchor.get("code"), "E-FW2-OFFER-LEAN-ANCHOR")

        res_let_drop = _invoke_elab_wasm(
            1,
            {
                "source": "引入序; 定义 s3_val [S3@7] : DBool := btrue; 定理 smuggle [S1] : DEq DBool btrue btrue := 以证 { 确证 (设 _ := s3_val in DEq.refl btrue); };",
            },
        )
        self.assertFalse(res_let_drop.get("ok"))
        self.assertEqual(res_let_drop.get("code"), "E-FW2-TAINT-DROP")

        # 4. Honest multi-module diamond preserving S1 sibling cleanliness and S3@7 taint in Main
        res_honest = _invoke_elab_wasm(
            1,
            {
                "entry": "Main",
                "modules": {
                    "S1Mod": mod_s1,
                    "S3Mod": mod_s3,
                    "Main": "引 S1Mod [S1]; 引 S3Mod [S3@7]; theorem ok_s1 : DEq DBool s1_inv btrue := by { rfl };",
                },
            },
        )
        self.assertTrue(res_honest.get("ok"), res_honest)
        mod_map = {m["name"]: m for m in res_honest["modules"]}
        self.assertEqual(mod_map["S1Mod"]["taint"]["stratum"], "S1")
        self.assertEqual(mod_map["S3Mod"]["taint"]["stratum"], "S3")
        self.assertEqual(mod_map["Main"]["taint"]["stratum"], "S3")
        self.assertEqual(mod_map["Main"]["taint"]["offers"], [7])


class TestM7a3AstAndCodeHygiene(unittest.TestCase):
    def test_owned_files_zero_bare_assert_zero_float_and_no_pycache(self) -> None:
        owned = (
            _SC_DIR / "algebra.py",
            _SC_DIR / "parser.py",
            Path(__file__).resolve(),
        )
        for py_path in owned:
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node, ast.Assert, f"Bare assert forbidden in {py_path}"
                )
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(
                        node.value, float, f"Float literal {node.value!r} forbidden in {py_path}"
                    )

        tracked_res = subprocess.run(
            ["git", "ls-files", "-z", "daoli", "experiments"],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            check=False,
        )
        if tracked_res.returncode == 0:
            tracked_paths = [
                p for p in tracked_res.stdout.decode("utf-8", errors="replace").split("\0") if p
            ]
            tracked_caches = [
                p
                for p in tracked_paths
                if "__pycache__" in Path(p).parts or p.endswith((".pyc", ".pyo"))
            ]
            self.assertEqual(tracked_caches, [], f"Tracked __pycache__/bytecode files: {tracked_caches}")


if __name__ == "__main__":
    unittest.main()
