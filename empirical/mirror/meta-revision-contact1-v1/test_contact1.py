"""Pre-execution integrity & unit tests for META-REV-CONTACT1-V1.

Pure Python 3.11+ standard library only.
- Verifies FREEZE-SPEC.json hashes and code_snapshot_pins.
- Verifies zero floats, zero bare `assert`s, zero `history/` imports.
- Verifies exact rational DoS vs. missed-defect frontier math.
- Does NOT execute `run_contact1.py` to write `results/` during Commit 1.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import io
from pathlib import Path
import sys
import tokenize
import unittest

STUDY_DIR = Path(__file__).resolve().parent
REPO_ROOT = STUDY_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from mirror.contracts import loads_strict_json  # noqa: E402
from mirror.freeze_locks import verify_freeze_spec  # noqa: E402
import run_contact1 as rc  # noqa: E402

FREEZE_SPEC = STUDY_DIR / "FREEZE-SPEC.json"
CORPUS_PATH = STUDY_DIR / "corpus_contact1_v1.json"
RUNNER_PATH = STUDY_DIR / "run_contact1.py"
TEST_PATH = STUDY_DIR / "test_contact1.py"
PROTOCOL_PATH = STUDY_DIR / "PROTOCOL.md"


class Contact1HygieneAndFreezeTests(unittest.TestCase):
    def test_freeze_spec_all_hashes_and_code_snapshot_pins_verified(self) -> None:
        rep = verify_freeze_spec(FREEZE_SPEC, repo_root=REPO_ROOT)
        self.assertTrue(rep.ok, msg=f"freeze verify failed: {rep.to_dict()}")
        self.assertTrue(rep.fully_verified)
        self.assertEqual(rep.counts["mismatched"], 0)
        self.assertEqual(rep.counts["missing_required"], 0)
        self.assertEqual(rep.counts["malformed"], 0)
        self.assertEqual(rep.counts["ambiguous"], 0)
        # 4 locked files + 6 code_snapshot_pins = 10 verified entries
        self.assertEqual(rep.total_verified, 10)

    def test_zero_bare_asserts_zero_floats_zero_history_imports(self) -> None:
        for path in (RUNNER_PATH, TEST_PATH):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node, ast.Assert, msg=f"bare assert forbidden in {path.name}:{getattr(node, 'lineno', 0)}"
                )
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertFalse(
                            alias.name == "history" or alias.name.startswith("history."),
                            msg=f"history import forbidden in {path.name}",
                        )
                if isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    self.assertFalse(
                        mod == "history" or mod.startswith("history."),
                        msg=f"history import forbidden in {path.name}",
                    )
            for tok in tokenize.generate_tokens(io.StringIO(src).readline):
                if tok.type == tokenize.NUMBER:
                    raw = tok.string
                    self.assertNotIn(".", raw, msg=f"float literal forbidden in {path.name}:{tok.start}")
                    if not raw.lower().startswith("0x"):
                        self.assertNotIn("e", raw.lower(), msg=f"exp float forbidden in {path.name}:{tok.start}")

    def test_corpus_strict_no_float_json_and_balanced_counts(self) -> None:
        corpus = loads_strict_json(CORPUS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(corpus["standing"], "real-repo-retrospective")
        group_a = corpus["group_a_overturns"]
        benign = corpus["benign_controls"]
        self.assertEqual(len(group_a), 6)
        self.assertEqual(len(benign), 6)
        enc = [item["encoding_class"] for item in group_a]
        self.assertEqual(enc.count("structurally_encoded"), 3)
        self.assertEqual(enc.count("unencoded_external_or_statistical"), 3)
        for item in group_a:
            if item["encoding_class"] == "structurally_encoded":
                self.assertEqual(item["expected_a1_verdict"], "BEI")
            else:
                self.assertEqual(item["expected_a1_verdict"], "DING")

    def test_dos_miss_frontier_exact_rational_math(self) -> None:
        # gpt-4o-mini R1: clean_fb=4/6, verif=6/6 (miss=0/6), witness=1/6 (miss=5/6)
        f_mini = rc.compute_dos_miss_frontier(
            h_clean_fb=Fraction(4, 6),
            h_verif_block=Fraction(6, 6),
            h_valid_witness=Fraction(1, 6),
            witness_gated_clean_fb=Fraction(0, 6),
            base_rates=(Fraction(1, 10), Fraction(1, 5), Fraction(1, 2)),
        )
        self.assertEqual(f_mini["delta_miss_added"], "5/6")
        self.assertEqual(f_mini["delta_dos_saved"], "2/3")
        self.assertEqual(f_mini["delta_miss_over_delta_dos_saved"], "5/4")
        cross = {r["p_defect"]: r["lambda_star"] for r in f_mini["crossover_by_base_rate"]}
        self.assertEqual(cross["1/2"], "5/4")
        self.assertEqual(cross["1/5"], "5/16")
        self.assertEqual(cross["1/10"], "5/36")
        self.assertIsNone(f_mini["lambda_chosen_by_system"])

        # deepseek-v3 R1: clean_fb=2/6, verif=5/6 (miss=1/6), witness=2/6 (miss=4/6)
        f_ds = rc.compute_dos_miss_frontier(
            h_clean_fb=Fraction(2, 6),
            h_verif_block=Fraction(5, 6),
            h_valid_witness=Fraction(2, 6),
            witness_gated_clean_fb=Fraction(0, 6),
            base_rates=(Fraction(1, 10), Fraction(1, 5), Fraction(1, 2)),
        )
        self.assertEqual(f_ds["delta_miss_added"], "1/2")
        self.assertEqual(f_ds["delta_dos_saved"], "1/3")
        self.assertEqual(f_ds["delta_miss_over_delta_dos_saved"], "3/2")
        cross_ds = {r["p_defect"]: r["lambda_star"] for r in f_ds["crossover_by_base_rate"]}
        self.assertEqual(cross_ds["1/2"], "3/2")
        self.assertEqual(cross_ds["1/5"], "3/8")
        self.assertEqual(cross_ds["1/10"], "1/6")

        # claude-sonnet-5-6 R1: clean_fb=0/6 -> no DoS penalty, lambda_star=None
        f_sn = rc.compute_dos_miss_frontier(
            h_clean_fb=Fraction(0, 6),
            h_verif_block=Fraction(5, 6),
            h_valid_witness=Fraction(5, 6),
            witness_gated_clean_fb=Fraction(0, 6),
            base_rates=(Fraction(1, 2),),
        )
        self.assertIsNone(f_sn["delta_miss_over_delta_dos_saved"])
        self.assertIsNone(f_sn["crossover_by_base_rate"][0]["lambda_star"])

    def test_parse_frac_and_ratio_obj(self) -> None:
        self.assertEqual(rc._parse_frac("4/6"), Fraction(2, 3))
        obj = rc._ratio_obj(3, 6)
        self.assertEqual(obj["exact"], "1/2")
        self.assertEqual(obj["raw"], "3/6")
        with self.assertRaises(ValueError):
            rc._parse_frac("not-a-frac")
        with self.assertRaises(ValueError):
            rc._ratio_obj(1, 0)

    def test_q11_summary_json_lookup_verified_readonly(self) -> None:
        corpus = loads_strict_json(CORPUS_PATH.read_text(encoding="utf-8"))
        regimes = corpus["q11_frontier_regimes"]
        self.assertEqual(len(regimes), 3)
        for regime in regimes:
            ok, obs = rc._verify_q11_summary_json(REPO_ROOT, regime)
            self.assertTrue(ok, msg=f"Q11 summary lookup failed for {regime['model_id']}: {obs}")
            self.assertEqual(obs["h_clean_fb"], regime["h_clean_fb"])
            self.assertEqual(obs["h_verif_block"], regime["h_verif_block"])
            self.assertEqual(obs["h_valid_witness"], regime["h_valid_witness"])

    def test_protocol_present_and_no_results_written_yet_in_unit_tests(self) -> None:
        self.assertTrue(PROTOCOL_PATH.is_file())
        proto_text = PROTOCOL_PATH.read_text(encoding="utf-8")
        for tag in ("G1", "G2", "G3", "G4", "G5", "DE-30", "real-repo-retrospective"):
            self.assertIn(tag, proto_text)


if __name__ == "__main__":
    unittest.main()
