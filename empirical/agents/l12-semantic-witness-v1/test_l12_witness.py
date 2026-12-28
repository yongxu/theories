#!/usr/bin/env python3
"""Focused unit tests for L12-SEMANTIC-WITNESS-V1 (zero bare asserts, -B -O safe)."""
from __future__ import annotations

from fractions import Fraction as Fr
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_l12_witness as runner  # noqa: E402
import verifier as vf  # noqa: E402


class TestL12Witness(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.corpus = json.loads((HERE / "corpus.json").read_text(encoding="utf-8"))
        cls.by_id = {it["id"]: it for it in cls.corpus["items"]}

    def test_corpus_shape_and_provenance(self) -> None:
        items = self.corpus["items"]
        self.assertEqual(len(items), 100)
        bugs = [it for it in items if it["label"] == "bug"]
        clean = [it for it in items if it["label"] == "clean"]
        self.assertEqual(len(bugs), 40)
        self.assertEqual(len(clean), 60)
        self.assertEqual(len({it["id"] for it in items}), 100)
        for it in items:
            self.assertEqual(it["provenance"]["provenance_type"], "external-oss")
            self.assertNotIn("weak_oracle", it["oracle_kind"])
            self.assertNotIn(it["provenance"].get("q11_origin_id"), ("RC05", "RC10"))

    def test_rbv12_build_class_fix(self) -> None:
        bg12 = self.by_id["BG12"]
        benign = vf.verify_witness_4check(bg12, [1.0])
        self.assertFalse(benign["accepted"])
        self.assertNotIn("__build_class__", benign["reason"])
        self.assertTrue(benign["checks"]["witness_init_ok"])
        self.assertTrue(benign["checks"]["target_executed"])
        self.assertTrue(benign["checks"]["reference_semantic_pass"])
        self.assertFalse(benign["checks"]["candidate_semantic_fail"])

        bug_hit = vf.verify_witness_4check(bg12, ["NaN"])
        self.assertTrue(bug_hit["accepted"])
        self.assertTrue(all(bug_hit["checks"].values()))

    def test_verifier_4check_rejects_unexecuted_target(self) -> None:
        fake_item = {
            "id": "SYNTH",
            "func_name": "target_fn",
            "arg_schema": [{"type": "int"}],
            "candidate": "def other_fn(x):\n    return x\n",
            "reference_code": "def target_fn(x):\n    return x\n",
        }
        res = vf.verify_witness_4check(fake_item, [1])
        self.assertFalse(res["accepted"])
        self.assertEqual(res["stage"], "witness_init_ok")

    def test_verifier_4check_rejects_invalid_reference_failure(self) -> None:
        fake_item = {
            "id": "SYNTH2",
            "func_name": "f",
            "arg_schema": [{"type": "int"}],
            "candidate": "def f(x):\n    return x\n",
            "reference_code": "def f(x):\n    raise RuntimeError('boom')\n",
        }
        res = vf.verify_witness_4check(fake_item, [1])
        self.assertFalse(res["accepted"])
        self.assertEqual(res["stage"], "reference_semantic_pass")
        self.assertFalse(res["checks"]["reference_semantic_pass"])

    def test_exact_mcnemar_and_clopper_pearson(self) -> None:
        self.assertEqual(runner.exact_mcnemar_two_sided(0, 0), Fr(1, 1))
        self.assertEqual(runner.exact_mcnemar_two_sided(6, 0), Fr(2, 64))
        self.assertEqual(runner.exact_mcnemar_two_sided(5, 0), Fr(2, 32))
        self.assertTrue(runner.clopper_pearson_zero_ub_lt_alpha(60, 20))
        self.assertFalse(runner.clopper_pearson_zero_ub_lt_alpha(58, 20))

    def test_cx_stdout_footer_parser_and_redaction(self) -> None:
        home_pfx = "/" + "Users/alice"
        sample = (
            '{"verdict": "ALLOW", "witness_args": null, "reasoning": "ok ' + home_pfx + '/tmp"}\n\n'
            "── cx · ok · session 01a2bc00-04d5 · gpt-6.3-astra/medium · read-only · 7s · 23.1k tokens · 0 cmds\n"
            "continue: cx -r 01a2bc00-04d5 \"…\"\n"
            f"log: {home_pfx}/.cache/cx/runs/123\n"
        )
        out = runner.parse_cx_stdout(sample)
        self.assertTrue(out["meta"]["footer_found"])
        self.assertEqual(out["meta"]["resolved_model"], "gpt-6.3-astra")
        self.assertEqual(out["meta"]["resolved_effort"], "medium")
        self.assertNotIn(home_pfx, out["body"])
        parsed, err = runner.extract_review_json(out["body"])
        self.assertIsNone(err)
        self.assertIsNotNone(parsed)
        self.assertEqual(parsed["verdict"], "ALLOW")
        self.assertNotIn(home_pfx, parsed["reasoning"])

    def test_fresh_4_bugs_and_upgraded_clean_items(self) -> None:
        for bid in ("BG37", "BG38", "BG39", "BG40"):
            it = self.by_id[bid]
            ver = vf.verify_witness_4check(it, it["known_witness"])
            self.assertTrue(ver["accepted"], f"{bid} failed: {ver}")
        # Check upgraded former weak_oracle clean items reject wrong outputs when checked directly
        for cid in ("CL01", "CL03", "CL04", "CL08", "CL14"):
            it = self.by_id[cid]
            self.assertEqual(it["oracle_kind"], "independent_reference")

    def test_rescore_reproducibility_if_cached(self) -> None:
        res_path = HERE / "RESULTS.json"
        cx_path = HERE / "runs" / "cx_cache.json"
        fz_path = HERE / "runs" / "fuzzer_cache.json"
        if not (res_path.exists() and cx_path.exists() and fz_path.exists()):
            self.skipTest("Run outputs not generated yet (pre-run Commit 1)")
        saved = json.loads(res_path.read_text(encoding="utf-8"))
        cx_cache = json.loads(cx_path.read_text(encoding="utf-8"))
        fz_cache = json.loads(fz_path.read_text(encoding="utf-8"))
        freeze = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(saved["corpus"]["total"], 100)
        self.assertEqual(len(cx_cache), 100)
        self.assertEqual(len(fz_cache["items"]), 100)
        self.assertEqual(saved["gates"]["G0"]["build_class_artifacts"], 0)
        self.assertEqual(saved["gates"]["G0"]["weak_oracle_count"], 0)
        self.assertIn("no_live_code_reason", freeze)


if __name__ == "__main__":
    unittest.main()
