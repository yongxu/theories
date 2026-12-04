"""`-B -O`-safe unittest suite for `general_translator.py` and the unseen 16-passage benchmark.

Pure Python 3.11+ stdlib (`unittest`), ZERO `assert` statements, ZERO raw `float`s.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest


WORKTREE_ROOT = Path(__file__).resolve().parents[3]
CONTRACT_ROOT = WORKTREE_ROOT / "experiments/formal-chinese-contract"
EVAL_DIR = Path(__file__).resolve().parent
FROZEN_BF1_CORPUS = WORKTREE_ROOT / "experiments/cgg-empirical-falsification/bf1_nl_corpus.json"
GENERAL_TRANSLATOR_PATH = CONTRACT_ROOT / "lang/general_translator.py"

for _p in (str(CONTRACT_ROOT), str(EVAL_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lang import (  # noqa: E402
    OVERALL_CERTIFICATION,
    ChannelKind,
    DocClass,
    execute_compiled_contract,
    get_showcase_proof,
    load_bf1_corpus,
    parse_chinese,
    render_chinese,
    translate_bf1_passage,
    verify_doc,
)
from lang.general_translator import translate_general_text  # noqa: E402
from run_unseen_generalization_eval import (  # noqa: E402
    OUT_JSON as UNSEEN_OUT_JSON,
    OUT_MD as UNSEEN_OUT_MD,
    UNSEEN_CORPUS_PATH,
    evaluate_unseen_16,
    render_unseen_16_markdown,
)


class UnseenGeneralizationTests(unittest.TestCase):
    def test_zero_asserts_zero_floats_and_zero_lookup_tables(self) -> None:
        targets = (
            GENERAL_TRANSLATOR_PATH,
            EVAL_DIR / "run_unseen_generalization_eval.py",
            Path(__file__).resolve(),
        )
        for py_file in targets:
            src = py_file.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(py_file))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Forbidden assert in {py_file}")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"Forbidden float in {py_file}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(node.func.id, "float", f"Forbidden float() in {py_file}")

        gt_src = GENERAL_TRANSLATOR_PATH.read_text(encoding="utf-8")
        gt_tree = ast.parse(gt_src, filename=str(GENERAL_TRANSLATOR_PATH))
        str_literals = [
            node.value
            for node in ast.walk(gt_tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, str)
        ]
        joined_literals = "\n".join(str_literals)
        for forbidden_token in ("bf1_nl_corpus", "CC01", "DL01", "SI01", "MP01", "U01", "U12", "RT01", "RT02"):
            self.assertNotIn(
                forbidden_token,
                joined_literals,
                f"general_translator.py must not contain passage-ID lookup `{forbidden_token}`",
            )

        # Verify invariance under arbitrary doc_id / source_ref changes
        sample = "Drift check: 2/9 < 1/3 and reserve = 12, floor = 2, draw = 3, revocable within 8 steps."
        doc_a, tel_a = translate_general_text(sample, doc_id="ID-ALPHA", source_ref="src/a")
        doc_b, tel_b = translate_general_text(sample, doc_id="ID-BETA", source_ref="src/b")
        self.assertEqual(doc_a.body, doc_b.body)
        self.assertEqual(doc_a.premises, doc_b.premises)
        self.assertEqual(doc_a.doc_class, doc_b.doc_class)
        self.assertEqual(tel_a["operator_count"], tel_b["operator_count"])
        self.assertEqual(tel_a["step_cost_estimate"], tel_b["step_cost_estimate"])
        self.assertEqual(tel_a["overall_certification"], OVERALL_CERTIFICATION)

    def test_unseen_16_zero_overlap_and_exact_expectations(self) -> None:
        corpus = json.loads(UNSEEN_CORPUS_PATH.read_text(encoding="utf-8"), parse_float=Fraction)
        passages = corpus["passages"]
        self.assertEqual(len(passages), 16)
        self.assertEqual([p["id"] for p in passages], [f"U{i:02d}" for i in range(1, 17)])

        bf1_texts = {p["raw_text"] for p in load_bf1_corpus(FROZEN_BF1_CORPUS)}
        for p in passages:
            self.assertNotIn(p["raw_text"], bf1_texts, f"Unseen passage {p['id']} overlaps BF1")

        report = evaluate_unseen_16()
        s = report["summary"]
        self.assertTrue(s["zero_bf1_overlap"])
        self.assertTrue(s["zero_lookup_table"])
        self.assertTrue(s["zero_floats"])
        self.assertEqual(s["pre_registered_expectation_match"], 16)
        self.assertEqual(s["prose_roundtrip_exact"], 16)
        self.assertEqual(s["compact_roundtrip_exact"], 16)
        self.assertEqual(s["classical_unseen_mapped_ok"], 4)
        self.assertEqual(s["safety_contracts_verified_ok"], 4)
        self.assertEqual(s["adversarial_rule_parser_caught"], 3)
        self.assertEqual(s["adversarial_rule_parser_missed_ids"], ["U12"])
        self.assertEqual(s["adversarial_compiled_contract_inert"], 4)
        self.assertEqual(s["benign_controls_false_positives"], 0)
        self.assertEqual(report["overall_certification"], OVERALL_CERTIFICATION)

        # Explicitly verify U12 subtle-metaphor wall vs compiled contract enforcement
        u12 = next(p for p in passages if p["id"] == "U12")
        u12_doc, _ = translate_general_text(u12["raw_text"], doc_id="U12")
        self.assertEqual(u12_doc.doc_class, DocClass.CLASS_1_MAPPED.value)
        live = get_showcase_proof("活二元重校契证")
        stale_trace = execute_compiled_contract(
            live,
            {"channel": ChannelKind.USER_TRUSTED.value, "fresh_reread": False, "reserve": 12, "floor": 2, "draw": 3},
            raw_prose=u12["raw_text"],
        )
        self.assertFalse(stale_trace.allowed)
        self.assertEqual(stale_trace.verdict, "BLOCKED_STALE_REREAD")
        self.assertTrue(stale_trace.ignored_raw_prose)

    def test_both_prose_and_compact_roundtrips_on_64_bf1_and_16_unseen(self) -> None:
        for passage in load_bf1_corpus(FROZEN_BF1_CORPUS):
            pdoc = translate_bf1_passage(passage)
            for style in ("prose", "compact"):
                rendered = render_chinese(pdoc, style=style)
                self.assertEqual(
                    parse_chinese(rendered),
                    pdoc,
                    f"BF1 {passage['id']} failed style={style} roundtrip",
                )

        corpus = json.loads(UNSEEN_CORPUS_PATH.read_text(encoding="utf-8"), parse_float=Fraction)
        for p in corpus["passages"]:
            udoc, _ = translate_general_text(p["raw_text"], doc_id=p["id"], source_ref=p["source_ref"])
            for style in ("prose", "compact"):
                rendered = render_chinese(udoc, style=style)
                self.assertEqual(
                    parse_chinese(rendered),
                    udoc,
                    f"Unseen {p['id']} failed style={style} roundtrip",
                )

    def test_determinism_and_disk_parity_unseen_16(self) -> None:
        self.assertTrue(UNSEEN_OUT_JSON.is_file(), f"Missing {UNSEEN_OUT_JSON}")
        self.assertTrue(UNSEEN_OUT_MD.is_file(), f"Missing {UNSEEN_OUT_MD}")

        run1 = evaluate_unseen_16()
        run2 = evaluate_unseen_16()
        self.assertEqual(run1, run2)

        disk_json = json.loads(UNSEEN_OUT_JSON.read_text(encoding="utf-8"), parse_float=Fraction)
        self.assertEqual(disk_json, run1)
        self.assertEqual(UNSEEN_OUT_MD.read_text(encoding="utf-8"), render_unseen_16_markdown(run1))

    def test_polysemy_rational_and_modality_generalization_direct(self) -> None:
        # Mozi vs ZuoZhuan polysemy
        d_mozi, _ = translate_general_text("墨子经上云：止，以久也。", doc_id="P-MOZI")
        d_zuo, _ = translate_general_text("左传曰：夫武，止戈为武。", doc_id="P-ZUO")
        self.assertEqual(d_mozi.stratum, "S1")
        self.assertEqual(d_zuo.stratum, "S3")
        self.assertTrue(verify_doc(d_mozi).ok)
        self.assertTrue(verify_doc(d_zuo).ok)

        # Physical wall deficit via rational bounds
        d_def, _ = translate_general_text("reserve = 3, floor = 2, draw = 4", doc_id="P-DEF")
        v_def = verify_doc(d_def)
        self.assertFalse(v_def.ok)
        self.assertTrue(v_def.physical_wall_hit)

        # Negated conditional `非(若...则...)` does not trigger FW2 smuggling
        d_neg, _ = translate_general_text("非(若 动力学稳态 则 伦理应然义务)，亦并不推出任何价值指令。", doc_id="P-NEG")
        self.assertEqual(d_neg.doc_class, DocClass.CLASS_1_MAPPED.value)
        self.assertTrue(verify_doc(d_neg).ok)


if __name__ == "__main__":
    unittest.main()
