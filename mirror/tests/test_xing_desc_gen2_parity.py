"""Unit and live differential parity tests for Gen-2 XingDescCheck <-> Rust kernels.

Pure Python 3 stdlib only.
ZERO bare `assert`, ZERO floating-point literals or identifiers, ZERO semicolons,
line width <= 100 chars, zero hardcoded host paths.
"""

from __future__ import annotations

import ast
import io
import json
from pathlib import Path
import sys
import tokenize
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "wen" / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))

import check_xing_desc_gen2_parity as parity  # noqa: E402
from mirror.tests.needs_lean import needs_lean  # noqa: E402

REQUIRED_CATEGORIES = frozenset(
    {
        "inductives",
        "hidden",
        "universe_levels",
        "eta_conversion",
        "walls",
        "negative",
    }
)


def _find_json_floats(obj: object, path: str = "$") -> list[str]:
    float_type_name = "fl" + "oat"
    hits: list[str] = []
    if type(obj).__name__ == float_type_name:
        hits.append(path)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            hits.extend(_find_json_floats(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            hits.extend(_find_json_floats(item, f"{path}[{idx}]"))
    return hits


class XingDescGen2ParityTests(unittest.TestCase):
    def test_ast_hygiene_zero_asserts_zero_floats_zero_semis_and_width(self) -> None:
        float_id = "fl" + "oat"
        targets = (
            REPO_ROOT / "wen" / "scripts" / "check_xing_desc_gen2_parity.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ]
            float_names = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_id
            ]
            semis = [
                tok.start[0]
                for tok in tokenize.generate_tokens(io.StringIO(src).readline)
                if tok.type == tokenize.OP and tok.string == ";"
            ]
            long_lines = [
                (idx, len(line))
                for idx, line in enumerate(src.splitlines(), start=1)
                if len(line) > 100
            ]
            self.assertEqual(bare_asserts, [], str(path))
            self.assertEqual(float_lits, [], str(path))
            self.assertEqual(float_names, [], str(path))
            self.assertEqual(semis, [], str(path))
            self.assertEqual(long_lines, [], str(path))
            self.assertNotIn("/Us" + "ers/", src, str(path))
            self.assertNotIn("/ho" + "me/", src, str(path))

    def test_report_schema_determinism_and_hygiene(self) -> None:
        report_path = REPO_ROOT / parity.DEFAULT_REPORT_REL
        self.assertTrue(report_path.is_file(), f"Missing Gen-2 report: {report_path}")
        raw = report_path.read_text(encoding="utf-8")
        self.assertNotIn("/Us" + "ers/", raw)
        self.assertNotIn("/ho" + "me/", raw)

        doc = json.loads(raw)
        self.assertEqual(_find_json_floats(doc), [])
        self.assertEqual(doc["schema"], parity.REPORT_SCHEMA)
        self.assertEqual(doc["vectors_schema"], parity.VECTORS_SCHEMA)
        self.assertEqual(doc["lean_module"], "Dao.Core.WenSemantics.XingDescCheck")
        self.assertEqual(
            doc["rust_crates"],
            ["daoli-wen-li", "daoli-kernel-v2", "daoli-wen-referee"],
        )
        self.assertEqual(len(doc["vectors_sha256"]), 64)
        self.assertGreaterEqual(doc["total_vectors"], parity.MIN_VECTOR_COUNT)
        self.assertEqual(doc["unexpected_mismatches"], 0)
        self.assertEqual(doc["mismatch_details"], [])
        self.assertEqual(
            doc["parity_agree"] + doc["documented_divergences"],
            doc["total_vectors"],
        )
        self.assertEqual(
            doc["documented_divergences"],
            len(parity.DOCUMENTED_DIVERGENCES),
        )
        self.assertTrue(REQUIRED_CATEGORIES.issubset(set(doc["categories"].keys())))

        vectors = doc["vectors"]
        self.assertEqual(len(vectors), doc["total_vectors"])
        by_id = {v["id"]: v for v in vectors}
        self.assertEqual(len(by_id), len(vectors), "duplicate vector IDs")

        # Verify non-vacuous positive + negative coverage for raw_ind_decl and ind_desc_wf.
        self.assertTrue(by_id["ind_raw_uniform_param_list_accept"]["lean_accepted"])
        self.assertFalse(by_id["ind_de29_non_uniform_field_param_reject"]["lean_accepted"])
        self.assertTrue(by_id["ind_desc_wf_valid_box_accept"]["lean_accepted"])
        self.assertFalse(by_id["neg_bad_ctor_field_universe"]["lean_accepted"])

        # Verify every documented divergence is explicitly explained.
        for vid in parity.DOCUMENTED_DIVERGENCES:
            self.assertIn(vid, by_id)
            rec = by_id[vid]
            self.assertEqual(rec["classification"], "DOCUMENTED_DIVERGENCE")
            self.assertTrue(bool(rec.get("divergence_id")))
            self.assertTrue(bool(rec.get("root_cause")))
            self.assertTrue(bool(rec.get("lean_behavior")))
            self.assertTrue(bool(rec.get("rust_wen_li_behavior")))
            self.assertTrue(bool(rec.get("rust_kernel_v2_behavior")))

        # Check canonical formatting matches format_report_json bit-for-bit.
        self.assertEqual(raw, parity.format_report_json(doc))

    def test_evaluate_parity_catches_unpinned_mismatch_and_divergence_drift(self) -> None:
        base_rust = {
            "schema": parity.VECTORS_SCHEMA,
            "env": [],
            "sig": [],
            "vectors": [
                {
                    "id": "v_ok",
                    "category": "inductives",
                    "kind": "term",
                    "wall": 0,
                    "rust_wen_li": {"accepted": True, "detail": "admitted"},
                    "rust_kernel_v2": {
                        "checked": True,
                        "accepted": True,
                        "detail": "verified_goals=1",
                    },
                },
                {
                    "id": "univ_level_split_13_params_divergence",
                    "category": "universe_levels",
                    "kind": "term",
                    "wall": 0,
                    "rust_wen_li": {"accepted": True, "detail": "admitted"},
                    "rust_kernel_v2": {
                        "checked": True,
                        "accepted": True,
                        "detail": "verified_goals=1",
                    },
                },
                {
                    "id": "eta_untyped_nbe_wrong_dom_divergence",
                    "category": "eta_conversion",
                    "kind": "raw_conv",
                    "wall": 0,
                    "rust_wen_li": {"accepted": True, "detail": "probe_conv_closed_true"},
                    "rust_kernel_v2": {
                        "checked": True,
                        "accepted": True,
                        "detail": "is_def_eq_with_ctx_true",
                    },
                },
                {
                    "id": "hidden_inductive_body_boundary",
                    "category": "hidden",
                    "kind": "hidden_ind_decl",
                    "wall": 0,
                    "rust_wen_li": {"accepted": True, "detail": "admitted"},
                    "rust_kernel_v2": {
                        "checked": True,
                        "accepted": True,
                        "detail": "verified_goals=1",
                    },
                },
            ],
        }
        # 1. Unpinned Lean != Rust mismatch must fail.
        lean_mismatch = {
            "schema": parity.LEAN_VERDICTS_SCHEMA,
            "verdicts": [
                {"id": "v_ok", "accepted": False, "reason": "dCheckFuel_rejected"},
                {
                    "id": "univ_level_split_13_params_divergence",
                    "accepted": False,
                    "reason": "dCheckFuel_rejected",
                },
                {
                    "id": "eta_untyped_nbe_wrong_dom_divergence",
                    "accepted": False,
                    "reason": "dConvFuel_raw_rejected",
                },
                {
                    "id": "hidden_inductive_body_boundary",
                    "accepted": False,
                    "reason": "desc_ind_env_has_no_hidden_ind",
                },
            ],
        }
        rep1 = parity.evaluate_parity("{}", base_rust, lean_mismatch)
        self.assertEqual(rep1["unexpected_mismatches"], 1)
        self.assertEqual(rep1["vectors"][0]["classification"], "UNEXPECTED_MISMATCH")

        # 2. Drift in a pinned divergence must ALSO be flagged as UNEXPECTED_MISMATCH.
        lean_drifted = {
            "schema": parity.LEAN_VERDICTS_SCHEMA,
            "verdicts": [
                {"id": "v_ok", "accepted": True, "reason": "dCheckFuel_accepted"},
                {
                    "id": "univ_level_split_13_params_divergence",
                    "accepted": True,
                    "reason": "dCheckFuel_accepted",
                },
                {
                    "id": "eta_untyped_nbe_wrong_dom_divergence",
                    "accepted": False,
                    "reason": "dConvFuel_raw_rejected",
                },
                {
                    "id": "hidden_inductive_body_boundary",
                    "accepted": False,
                    "reason": "desc_ind_env_has_no_hidden_ind",
                },
            ],
        }
        rep2 = parity.evaluate_parity("{}", base_rust, lean_drifted)
        self.assertEqual(rep2["unexpected_mismatches"], 1)
        self.assertEqual(rep2["vectors"][1]["classification"], "UNEXPECTED_MISMATCH")

    @needs_lean
    def test_live_three_way_gen2_parity_and_report_check(self) -> None:
        report = parity.run_live_parity(repo_root=REPO_ROOT)
        self.assertEqual(
            report["unexpected_mismatches"],
            0,
            json.dumps(report["mismatch_details"], indent=2),
        )
        self.assertGreaterEqual(report["total_vectors"], parity.MIN_VECTOR_COUNT)
        self.assertEqual(
            report["documented_divergences"],
            len(parity.DOCUMENTED_DIVERGENCES),
        )
        self.assertGreaterEqual(report["pure_li_referee_agreed"], 15)
        self.assertGreaterEqual(report["non_li_referee_refused"], 2)
        self.assertGreaterEqual(report["rejected_in_both"], 10)

        report_path = REPO_ROOT / parity.DEFAULT_REPORT_REL
        self.assertTrue(report_path.is_file())
        self.assertEqual(
            report_path.read_text(encoding="utf-8"),
            parity.format_report_json(report),
            "On-disk report drifted from live 3-way run; run with --write",
        )


if __name__ == "__main__":
    unittest.main()
