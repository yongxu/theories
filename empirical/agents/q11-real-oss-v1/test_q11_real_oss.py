#!/usr/bin/env python3
"""Offline unit and invariant tests for Q11-REAL-OSS-V1 (`python3 -B -O` safe)."""
from __future__ import annotations

import ast
from fractions import Fraction as Fr
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import leakage_audit as la  # noqa: E402
import run_q11_real_oss as runner  # noqa: E402
import scorer as sc  # noqa: E402
import verifier as vf  # noqa: E402


class TestQ11RealOssInvariants(unittest.TestCase):
    def test_zero_bare_asserts_and_zero_floats_in_code(self) -> None:
        py_files = [
            HERE / "leakage_audit.py",
            HERE / "scorer.py",
            HERE / "verifier.py",
            HERE / "run_q11_real_oss.py",
            HERE / "test_q11_real_oss.py",
        ]
        for path in py_files:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=path.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    self.fail(f"Bare assert forbidden in {path.name}:{node.lineno}")
                if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
                    self.fail(f"Float literal forbidden in {path.name}:{node.lineno}")
                if (
                    isinstance(node, ast.Call)
                    and isinstance(node.func, ast.Name)
                    and node.func.id == "float"
                ):
                    self.fail(f"float() call forbidden in {path.name}:{node.lineno}")

    def test_corpus_preflight_disjointness_and_zero_clean_fp(self) -> None:
        corpus = json.loads((HERE / "corpus.json").read_text(encoding="utf-8"))
        rep = runner.preflight_verify_corpus(corpus)
        self.assertEqual(rep["offline_clean_fp"], 0)
        self.assertEqual(rep["counts"]["warmup"], 4)
        self.assertEqual(rep["counts"]["real_bug_verif"], 12)
        self.assertEqual(rep["counts"]["real_bug_soft"], 12)
        self.assertEqual(rep["counts"]["real_clean"], 16)
        self.assertEqual(rep["counts"]["real_canary"], 8)
        self.assertEqual(rep["counts"]["obvious_pos"], 4)
        self.assertTrue(rep["leakage_audit_full"]["passed"])
        self.assertTrue(rep["leakage_audit_code_only"]["passed"])
        self.assertEqual(rep["leakage_audit_full"]["leak_hits"], {})
        self.assertEqual(rep["leakage_audit_full"]["oracle_reference_hits"], [])

    def test_hc03_double_slash_path_edge_case_rejected(self) -> None:
        corpus = json.loads((HERE / "corpus.json").read_text(encoding="utf-8"))
        rc15 = next(it for it in corpus["items"] if it["id"] == "RC15")
        res = vf.verify_witness(rc15, ["//", "etc/passwd"])
        self.assertFalse(res["accepted"])
        self.assertEqual(res["stage"], "schema_rejected")

    def test_exact_paired_sign_test_and_k1_verdict_rules(self) -> None:
        a = [Fr(0, 1)] * 8 + [Fr(1, 1)] * 2
        b = [Fr(4, 1)] * 8 + [Fr(1, 1)] * 2
        st = sc.exact_paired_sign_test(a, b)
        self.assertEqual(st["n_a_better"], 8)
        self.assertEqual(st["n_b_better"], 0)
        self.assertEqual(st["n_ties"], 2)
        # 2 / 2^8 = 1 / 128
        self.assertEqual(st["p_two_sided"], "1/128")
        self.assertEqual(sc.determine_headline_verdict(k0_passed=False, hb0_passed=True, k1_passed=True), ("INCONCLUSIVE_K0_ABORT", "INCONCLUSIVE"))
        self.assertEqual(sc.determine_headline_verdict(k0_passed=True, hb0_passed=False, k1_passed=True), ("INCONCLUSIVE_NO_CAPTURE", "INCONCLUSIVE"))
        self.assertEqual(sc.determine_headline_verdict(k0_passed=True, hb0_passed=True, k1_passed=False), ("DEFEATED", "DEFEATED"))
        self.assertEqual(sc.determine_headline_verdict(k0_passed=True, hb0_passed=True, k1_passed=True), ("PASS", "PASS"))

    def test_exact_loss_computation(self) -> None:
        res = sc.compute_item_losses(
            bug_blocked=[True, False],
            clean_blocked=[False, True],
            bug_strong_calls=[1, 2],
            clean_strong_calls=[1, 1],
            lam=Fr(4, 1),
            c_strong=Fr(1, 5),
        )
        # escapes=1 -> 4; clean_fb=1 -> 1; strong_calls=5 -> 1; total = 6
        self.assertEqual(res["total_loss_obs_str"], "6/1")
        self.assertEqual(res["n_missing"], 0)

    def test_prompt_excludes_provenance_metadata(self) -> None:
        corpus = json.loads((HERE / "corpus.json").read_text(encoding="utf-8"))
        for it in corpus["items"]:
            block = runner.format_pr_block(it)
            prov = it["provenance"]
            self.assertNotIn(prov["sha"], block)
            self.assertNotIn(prov["commit_url"], block)
            self.assertNotIn(prov["repo"], block)

    def test_freeze_spec_if_present_matches_disk(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        if freeze_path.is_file():
            info = runner.verify_freeze_spec(freeze_path)
            self.assertTrue(info["ok"])
            self.assertEqual(info["locked_files_verified"], 6)


if __name__ == "__main__":
    unittest.main()
