#!/usr/bin/env python3
"""-O-safe unit and tamper tests for tools/research/wisdom_ir.py and lean_anchors.py.

AI-written (28 November 2026). Verifies:
1. Firewall-2 schema lock rejects any Stratum-3 normative commitment carrying `lean_anchors`.
2. Level-2 Classical Chinese modal linter rejects green-light overclaims (`乃全`, `必安`, etc.),
   necessity modals (`必`) on `existential_witness`, and unscoped `必` without premise trigger
   or `rule2_empirical_caveat`.
3. `lean_anchors.resolve_anchors_with_signatures` auto-pulls exact Lean signatures and rejects
   fabricated declarations.
4. `WISDOM-KERNEL` is counted in tokens as information; no count fails, a long kernel card included (row NW).
"""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import lean_anchors as la, live_metrics, navigation, tests_page, wisdom_ir as wir  # noqa: E402


def _sample_valid_ir() -> dict:
    return {
        "schema_version": 3,
        "atoms": [
            {
                "id": "A1_modal_box",
                "register": "formal",
                "kernel_slot": "K1",
                "en_name": "Relational Closure & Indistinguishability",
                "zh_name": "关系闭性与不可辨界",
                "plain_en": "An invariant certificate cannot separate pairs that agree on its interface.",
                "plain_zh": "守界之证不能分辨其接口上不可分之二态。",
                "modality_class": "impossibility_under_premises",
                "rule2_empirical_caveat": "Applies only where the actual monitor factors through the declared interface.",
                "lean_anchors": ["Becoming.agree_refutes_factorizing_cert"],
                "test_ids": [],
                "crest": {"text": "界所不辨，若守其界，莫能分之。", "canonical": False},
            },
            {
                "id": "A2_capture_witness",
                "register": "formal",
                "kernel_slot": "K1",
                "en_name": "Closed Self-Refit Lock Witness",
                "zh_name": "闭环自固见证",
                "plain_en": "A monotone share-only rule can lock while draining unread substrates.",
                "plain_zh": "仅循所偏份额之单调规则可入自固而耗未读根基。",
                "modality_class": "existential_witness",
                "rule2_empirical_caveat": "Requires monotone share-only reading without external corrective channel.",
                "lean_anchors": ["Becoming.ClosedCapture.lock_outlives_loss"],
                "test_ids": [],
                "crest": {"text": "法唯循所偏，可自固而耗外。", "canonical": False},
            },
        ],
        "firewalls": [
            {
                "id": "FW1_rule2",
                "register": "formal",
                "en_name": "Rule 2 Empirical Match",
                "zh_name": "规则二经验匹配墙",
                "plain_en": "No proof certifies that an actual system meets its premises.",
                "plain_zh": "任何证明皆不保证现实系统满足定理前提。",
                "modality_class": "impossibility_under_premises",
                "rule2_empirical_caveat": "Always empirical.",
                "crest": {"text": "道可道，非常道；名所指非实全。", "canonical": False},
            },
            {
                "id": "FW2_not_entails",
                "register": "formal",
                "role": "negative_firewall",
                "en_name": "Evaluative Independence",
                "zh_name": "动力学不蕴含伦理墙",
                "plain_en": "No inhabited dynamics law entails unrestricted ethical concern.",
                "plain_zh": "任何非空动力学定律皆不蕴含无限制伦理关切。",
                "modality_class": "impossibility_under_premises",
                "rule2_empirical_caveat": "Holds for all dynamics independent of ethical valuation.",
                "lean_anchors": ["Becoming.EvaluativeIndependence.Independent.not_entails"],
                "crest": {"text": "凡理不涉价值者，莫能导出广切。", "canonical": False},
            },
        ],
        "normative_commitments": [
            {
                "id": "N1_shengsheng",
                "register": "normative",
                "lean_anchors": [],
                "en_name": "Open Ethics of Shengsheng",
                "zh_name": "生生规范承诺",
                "plain_en": "Count one-way losses and keep the future open across life and AI.",
                "plain_zh": "计不可逆之损，为生命与 AI 留未来可续之路。",
                "crest": {"text": "计单向之损，留生生之途。", "canonical": False},
            }
        ],
        "breakage_atlas": [
            {
                "quadrant": "Q1-Universal",
                "register": "formal",
                "en_title": "Contractive Tube Viability",
                "zh_title": "压缩管生存核",
                "l2_en": "Contractive metric tube certifies kernel.",
                "l2_zh": "压缩度量管认证生存核。",
                "l3_en": "Same tube over quantum trace distance.",
                "l3_zh": "量子迹距上同理成立。",
                "lean_anchors": ["Becoming.Viability.ScaleTube.certifies_kernel"],
            }
        ],
    }


class WisdomIRTests(unittest.TestCase):
    def test_valid_ir_verifies_and_renders(self) -> None:
        data = _sample_valid_ir()
        outputs, errors = wir.render_all(data, repo_root=ROOT)
        self.assertEqual(errors, [])
        self.assertEqual(len(outputs), 6)
        wk_en = outputs[wir.OUT_WISDOM_KERNEL_EN]
        self.assertGreater(wir.count_compact_tokens(wk_en), 0)
        self.assertFalse(hasattr(wir, "MAX_KERNEL_TOKENS"))

    def test_live_metrics_use_catalog_languages_statuses_and_thesis_scope(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def write(name, data):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(json.dumps(data), encoding="utf-8")

            statuses = ["recorded-checked", "reviewed-scoped", "open", "superseded", "withdrawn", "open"]
            for i, status in enumerate(statuses):
                write(f"{live_metrics.RECORDS}/{i}.json", {"status": status})
            write(live_metrics.PAPERS, {"papers": [
                {"language": "en", "status": "on_main", "manuscripts": ["a"]},
                {"language": "zh", "status": "draft", "manuscripts": ["b"]},
                {"language": "en+zh", "status": "on_main", "manuscripts": ["c", "d"]}]})
            write(tests_page.DATA, {"tests": [
                {"thesis": "A, B", "outcome": "passed"}, {"thesis": "A", "outcome": "refused"},
                {"thesis": "A", "outcome": "held"}, {"thesis": "  ", "outcome": "failed"}]})
            self.assertEqual(live_metrics.record_metrics(root), {
                "registered": "6", "completed": "2", "open": "2", "reviewed_scoped": "1",
                "checked": "1", "withdrawn": "1", "superseded": "1"})
            self.assertEqual(live_metrics.papers_metrics(root), {
                "total": "3", "on_main": "2", "en": "1", "zh": "1", "bilingual": "1", "manuscripts": "4"})
            counts = live_metrics.tests_metrics(root)
            self.assertEqual(counts.pop("all_rows"), "4")
            self.assertEqual(counts, {k: str(tests_page.screen_count(k, root)) for k in tests_page.SCREEN_COUNTS})
            self.assertEqual(navigation.fill_figures("{{records:completed}}/{{papers:total}}", [], "front", root), "2/3")

            ir = root / wir.IR_PATH.relative_to(ROOT)
            write(ir.relative_to(root), {"text": "literal"})
            self.assertNotIn(root / live_metrics.PAPERS, wir.inputs(root))
            ir.write_text(r'{"text": "\u007b\u007bpapers:total}}"}', encoding="utf-8")
            self.assertEqual(set(wir.inputs(root)), set(root.rglob("*.json")))
            self.assertEqual(live_metrics.fill_templates("{{papers:nope}} {{time:screen}}", root),
                             "{{papers:nope}} {{time:screen}}")

    def test_nested_live_templates_render_without_mutating_source(self):
        keys = {"lean": "receipt", "periphery": "total", "runtime": "checks", "atlas": "crosswalk",
                "records": "completed", "papers": "total", "tests": "registered-rule"}
        source = " / ".join("{{" + group + ":" + key + "}}" for group, key in keys.items())
        data = _sample_valid_ir()
        data["atoms"][0]["plain_en"] = source
        outputs, errors = wir.render_all(data)
        self.assertEqual(errors, [])
        expected = " / ".join(live_metrics.metric(group, key) for group, key in keys.items())
        self.assertIn(expected, outputs[wir.OUT_WISDOM_KERNEL_EN])
        self.assertIn(expected, outputs[wir.OUT_ROSETTA_EN])
        self.assertEqual(data["atoms"][0]["plain_en"], source)

    def test_verify_and_render_reject_invalid_metric_even_in_unrendered_field(self):
        for source in ("{{papers:unknown}}", "{{tests:ran}", "{{invented:total}}"):
            data = _sample_valid_ir()
            data["metadata"] = [{"note": source}]
            with self.subTest(source=source):
                errors, _ = wir.verify_ir(data)
                self.assertTrue(any("live metric" in error for error in errors))
                self.assertEqual(wir.render_all(data), ({}, errors))

    def test_a_long_kernel_card_renders(self) -> None:
        data = _sample_valid_ir()
        data["atoms"][0]["plain_en"] = "An invariant certificate cannot separate pairs that agree on its interface; " * 150
        data["atoms"][0]["plain_zh"] = "守界之证不能分辨其接口上不可分之二态；" * 100
        outputs, errors = wir.render_all(data, repo_root=ROOT)
        self.assertEqual(errors, [])
        self.assertGreater(wir.count_compact_tokens(outputs[wir.OUT_WISDOM_KERNEL_EN]), 1200)
        self.assertGreater(wir.count_compact_tokens(outputs[wir.OUT_WISDOM_KERNEL_ZH]), 1200)
        rosetta_en = outputs[wir.OUT_ROSETTA_EN]
        self.assertIn("theorem agree_refutes_factorizing_cert", rosetta_en)

    def test_register_exclusivity_rejects_mismatched_registers(self) -> None:
        bad_atom = _sample_valid_ir()
        bad_atom["atoms"][0]["register"] = "normative"
        errs, _ = wir.verify_ir(bad_atom, repo_root=ROOT)
        self.assertTrue(any("register='formal'" in e for e in errs), errs)

        bad_norm = _sample_valid_ir()
        bad_norm["normative_commitments"][0]["register"] = "formal"
        errs2, _ = wir.verify_ir(bad_norm, repo_root=ROOT)
        self.assertTrue(any("register='normative'" in e for e in errs2), errs2)

    def test_tamper_firewall2_rejects_lean_anchor_on_normative_commitment(self) -> None:
        data = _sample_valid_ir()
        data["normative_commitments"][0]["lean_anchors"] = ["Becoming.agree_refutes_factorizing_cert"]
        errors, _ = wir.verify_ir(data, repo_root=ROOT)
        self.assertTrue(any("FIREWALL_2_VIOLATION" in e for e in errors), errors)

    def test_tamper_modal_linter_rejects_greenlight_naiquan(self) -> None:
        errs = wir.lint_classical_crest(
            "T_naiquan",
            {"text": "据旧并行必溃，承后重读乃全。", "canonical": False},
            "conditional_universal",
            "Empirical caveat.",
        )
        self.assertTrue(any("乃全" in e for e in errs), errs)

    def test_tamper_modal_linter_rejects_necessity_on_existential_witness(self) -> None:
        errs = wir.lint_classical_crest(
            "T_exist",
            {"text": "法唯取材于所偏者，必自固。", "canonical": False},
            "existential_witness",
            "Empirical caveat.",
        )
        self.assertTrue(any("existential_witness" in e for e in errs), errs)

    def test_tamper_modal_linter_rejects_unscoped_necessity_without_trigger(self) -> None:
        errs = wir.lint_classical_crest(
            "T_unscoped",
            {"text": "总判必失。", "canonical": False},
            "conditional_universal",
            "Empirical caveat.",
        )
        self.assertTrue(any("premise trigger" in e for e in errs), errs)

    def test_tamper_fabricated_lean_anchor_rejected(self) -> None:
        data = _sample_valid_ir()
        data["atoms"][0]["lean_anchors"] = ["Becoming.NonExistent.FabricatedTheorem"]
        errors, _ = wir.verify_ir(data, repo_root=ROOT)
        self.assertTrue(any("Unverified Lean anchor" in e for e in errors), errors)

    def test_tamper_canonical_crest_flag_rejected(self) -> None:
        errs = wir.lint_classical_crest(
            "T_canon",
            {"text": "计单向之损，留生生之途。", "canonical": True},
            "normative_offer",
            "Offer.",
        )
        self.assertTrue(any("canonical must be false" in e for e in errs), errs)

    def test_lean_anchors_extracts_exact_signature(self) -> None:
        res, miss = la.resolve_anchors_with_signatures(["Becoming.agree_refutes_factorizing_cert"], repo_root=ROOT)
        self.assertEqual(miss, [])
        info = res["Becoming.agree_refutes_factorizing_cert"]
        self.assertEqual(info.axiom_badge(), "0 axioms (Init)")
        self.assertIn("agree_refutes_factorizing_cert", info.signature)

    def test_scale_irreducibility_inline_axioms_and_let_signature_extraction(self) -> None:
        targets = [
            "Becoming.ScaleIrreducibility.OperatorBoundary.l3_entangled_scale_lift_strict_separation",
            "ConstructiveSynthesis.ReflectiveCapture.active_self_blinding_rewrite_witness",
        ]
        res, miss = la.resolve_anchors_with_signatures(targets, repo_root=ROOT)
        self.assertEqual(miss, [])
        scale_info = res[targets[0]]
        self.assertEqual(scale_info.axiom_badge(), "Mathlib [Classical.choice, Quot.sound, propext]")
        self.assertFalse(scale_info.signature.rstrip().endswith("→"), scale_info.signature[-120:])
        blind_info = res[targets[1]]
        self.assertEqual(blind_info.axiom_badge(), "0 axioms (Init)")
        self.assertIn("RespectsObs", blind_info.signature)
        self.assertGreater(len(blind_info.signature), 120)

    def test_zh_failure_strips_preserve_real_outcomes_without_false_unrun(self) -> None:
        en_map, zh_map = wir.load_tests_index(ROOT)
        for tid in ("NASL-B1", "NASL-B2", "ER-8SLOT"):
            if tid in en_map:
                self.assertIn(tid, zh_map)
                self.assertEqual(zh_map[tid].get("outcome"), en_map[tid].get("outcome"))
                strip = wir.format_failure_strip([tid], zh_map, zh=True)
                self.assertNotIn("unrun", strip)


if __name__ == "__main__":
    unittest.main()
