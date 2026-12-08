#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit, AST, hygiene, and freeze-integrity suite for `transformer-attention-dynamics-lab`.

Requires ZERO third-party packages (`torch` is NOT imported here).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import score_lab as sl  # noqa: E402

FORBIDDEN_MARKET_WORDS: tuple[str, ...] = (
    "cost",
    "charge",
    "budget",
    "pay",
    "payoff",
    "price",
    "spend",
    "accounting",
    "credit",
    "fee",
    "profit",
    "fund",
)


class TransformerAttentionDynamicsLabTests(unittest.TestCase):
    def test_zero_bare_asserts_and_no_local_user_paths(self) -> None:
        py_files = tuple(sorted(HERE.glob("*.py")))
        self.assertGreaterEqual(len(py_files), 4)
        forbidden_prefix = "/" + "Users/"
        forbidden_home = "/" + "home/"
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert found in {path.name}")
            self.assertNotIn(forbidden_prefix, src, f"Hardcoded user path in {path.name}")
            self.assertNotIn(forbidden_home, src, f"Hardcoded home path in {path.name}")

    def test_no_market_words_or_firewall_in_files(self) -> None:
        word_re = re.compile(r"\b(?:" + "|".join(FORBIDDEN_MARKET_WORDS) + r")\b", re.I)
        fw_re = re.compile("fire" + "wall", re.I)
        for path in sorted(HERE.iterdir()):
            if path.suffix in {".py", ".md", ".json"} and path.name != "test_lab.py":
                text = path.read_text(encoding="utf-8")
                self.assertIsNone(word_re.search(text), f"Forbidden market word in {path.name}")
                self.assertIsNone(fw_re.search(text), f"Forbidden firewall word in {path.name}")

    def test_genuine_pytorch_module_definitions(self) -> None:
        src = (HERE / "models.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        class_names = {n.name for n in ast.walk(tree) if isinstance(n, ast.ClassDef)}
        for expected in (
            "RMSNorm",
            "CausalSelfAttention",
            "DeepCausalAttentionNet",
            "CausalTransformerBlock",
            "CausalInductionTransformer",
            "ResidualStreamPacking",
        ):
            self.assertIn(expected, class_names)
        self.assertIn("torch.set_num_threads(2)", src)
        self.assertIn("F.softmax", src)
        self.assertIn("torch.tril", src)

    def test_exact_sign_test_and_wilson_ci(self) -> None:
        self.assertAlmostEqual(sl.exact_one_sided_sign_test(20, 0), 1.0 / float(2 ** 20), places=12)
        self.assertAlmostEqual(sl.exact_one_sided_sign_test(0, 0), 1.0, places=12)
        lo, hi = sl.wilson_ci_95(0, 20)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.12)
        self.assertLess(hi, 0.22)

    def test_freeze_tamper_rejected(self) -> None:
        if not sl.FREEZE_PATH.is_file():
            self.skipTest("FREEZE-SPEC.json not generated yet")
        orig = sl.FREEZE_PATH
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "FREEZE-SPEC.json"
            spec = json.loads(orig.read_text(encoding="utf-8"))
            spec["frozen_file_sha256"]["PROTOCOL.md"] = "0" * 64
            bad.write_text(json.dumps(spec), encoding="utf-8")
            sl.FREEZE_PATH = bad
            try:
                with self.assertRaises(ValueError):
                    sl.verify_freeze()
            finally:
                sl.FREEZE_PATH = orig

    def test_heldout_integrity_if_present(self) -> None:
        results_path = HERE / "results" / "heldout_results.json"
        if not results_path.is_file():
            self.skipTest("Held-out run not executed yet")
        freeze_spec, freeze_sha = sl.verify_freeze()
        self.assertEqual(freeze_spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        payload = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(payload["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(payload["freeze_spec_sha256"], freeze_sha)
        self.assertEqual(payload["seed_count"], 20)
        self.assertEqual(payload["seeds"], list(range(30001, 30021)))
        scored = sl.score_payload(payload)
        self.assertEqual(scored["n"], 20)
        self.assertEqual(set(scored["verdicts"].keys()), {
            "H1_track_a_collapse_vs_passthrough",
            "H2_track_a_saturation_and_causal_sink",
            "H3_track_b_depth_wall_vs_sgd_induction",
            "H4_track_b_fog1_rmsnorm_adamw",
            "H5_track_b_zero_weight_icl_hijack",
            "H6_track_c_welch_floor_and_ablation_pareto",
        })
        for key, item in scored["verdicts"].items():
            self.assertIn(item["verdict"], {"PASS", "DEFEATED"}, f"Invalid verdict for {key}")


if __name__ == "__main__":
    unittest.main()
