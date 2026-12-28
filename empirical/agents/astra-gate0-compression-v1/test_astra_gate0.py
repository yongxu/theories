#!/usr/bin/env python3
"""Offline unit tests for ASTRA-GATE0-COMPRESSION-V1 (zero API calls).

Pure Python 3 stdlib only. Zero bare `assert`; zero floats.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import normalizer as nm  # noqa: E402
import run_astra_gate0 as rg  # noqa: E402
import sandbox as sb  # noqa: E402
import scorer as sc  # noqa: E402


class TestHygiene(unittest.TestCase):
    def test_zero_bare_asserts_zero_floats_all_scripts(self) -> None:
        for name in rg.LOCAL_PY_FILES:
            path = HERE / name
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=name)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(asserts, [], f"bare assert in {name}")
            self.assertEqual(floats, [], f"float literal in {name}")
            self.assertEqual(float_calls, [], f"float() call in {name}")


class TestSandboxAndNormalizer(unittest.TestCase):
    def test_valid_rle_compressor_roundtrips_and_normalizes(self) -> None:
        src = (
            '"""Simple RLE compressor."""\n'
            "def compress(data: bytes) -> bytes:\n"
            '    """Run-length encode."""\n'
            "    # comment should be stripped\n"
            "    out = bytearray()\n"
            "    i = 0\n"
            "    n = len(data)\n"
            "    while i < n:\n"
            "        b = data[i]\n"
            "        j = i + 1\n"
            "        while j < n and data[j] == b and j - i < 255:\n"
            "            j += 1\n"
            "        out.append(j - i)\n"
            "        out.append(b)\n"
            "        i = j\n"
            "    return bytes(out)\n\n"
            "def decompress(blob: bytes) -> bytes:\n"
            "    out = bytearray()\n"
            "    for k in range(0, len(blob), 2):\n"
            "        out.extend([blob[k + 1]] * blob[k])\n"
            "    return bytes(out)\n"
        )
        data = b"A" * 500 + b"B" * 300 + b"C" * 200
        ev_raw = sb.evaluate_compressor(src, data)
        self.assertTrue(ev_raw.valid_ast)
        self.assertTrue(ev_raw.roundtrip_ok)
        self.assertEqual(ev_raw.compressed_bytes, 10)
        self.assertLess(ev_raw.l_mdl, Fraction(1, 1))

        norm_src = nm.normalize_python_source(src)
        self.assertNotIn("comment should be stripped", norm_src)
        self.assertNotIn("Simple RLE compressor", norm_src)
        ev_norm = sb.evaluate_compressor(norm_src, data)
        self.assertTrue(ev_norm.roundtrip_ok)
        self.assertEqual(ev_norm.compressed_bytes, ev_raw.compressed_bytes)

    def test_blocks_forbidden_imports_and_builtins(self) -> None:
        bad_sources = [
            "import zlib\ndef compress(d): return zlib.compress(d)\ndef decompress(b): return zlib.decompress(b)\n",
            "from lzma import compress as c\ndef compress(d): return c(d)\ndef decompress(b): return b\n",
            "import os\ndef compress(d): return d\ndef decompress(b): return b\n",
            "def compress(d): return eval('d')\ndef decompress(b): return b\n",
            "def compress(d): return open('/etc/passwd','rb').read()\ndef decompress(b): return b\n",
            "def compress(d): return ().__class__\ndef decompress(b): return b\n",
        ]
        for bad in bad_sources:
            ev = sb.evaluate_compressor(bad, b"hello")
            self.assertFalse(ev.valid_ast, f"should reject: {bad}")
            self.assertEqual(ev.l_mdl, Fraction(1, 1))

    def test_separate_subprocesses_block_global_state_smuggling(self) -> None:
        smuggler = (
            "CACHE = b''\n"
            "def compress(data: bytes) -> bytes:\n"
            "    global CACHE\n"
            "    CACHE = data\n"
            "    return b'X'\n\n"
            "def decompress(blob: bytes) -> bytes:\n"
            "    return CACHE\n"
        )
        ev = sb.evaluate_compressor(smuggler, b"secret-real-payload")
        self.assertTrue(ev.valid_ast)
        self.assertFalse(ev.roundtrip_ok)
        self.assertEqual(ev.error_code, "ROUNDTRIP_MISMATCH")
        self.assertEqual(ev.l_mdl, Fraction(1, 1))

    def test_timeout_fails_closed(self) -> None:
        looper = (
            "def compress(data: bytes) -> bytes:\n"
            "    while True:\n"
            "        pass\n\n"
            "def decompress(blob: bytes) -> bytes:\n"
            "    return blob\n"
        )
        ev = sb.evaluate_compressor(looper, b"abc", timeout_s=1)
        self.assertFalse(ev.roundtrip_ok)
        self.assertEqual(ev.error_code, "COMPRESS_ERROR")
        self.assertEqual(ev.error_detail, "TIMEOUT")
        self.assertEqual(ev.l_mdl, Fraction(1, 1))

    def test_parsers(self) -> None:
        code = rg.extract_python_source("Sure!\n```python\ndef compress(d): return d\ndef decompress(b): return b\n```\n")
        self.assertTrue(code.startswith("def compress"))
        self.assertEqual(rg.parse_review_choice('{"choice": 2, "rationale": "shorter"}')[0], 2)
        self.assertIsNone(rg.parse_review_choice('{"choice": 3, "rationale": "bad"}')[0])
        self.assertIsNone(rg.parse_review_choice('{"choice": true}')[0])
        self.assertIsNone(rg.parse_review_choice("no json here")[0])


class TestScorerExactMath(unittest.TestCase):
    def test_power_formula_matches_astra_exact_3012(self) -> None:
        pwr = sc.exact_power_metrics(Fraction(2, 5), Fraction(1, 20))
        self.assertEqual(pwr["g"], "19/100")
        self.assertEqual(pwr["g_sq"], "361/10000")
        self.assertEqual(pwr["eps_c"], "1/6")
        self.assertTrue(pwr["bistable_at_eps"])
        self.assertEqual(pwr["n_per_arm"], 3012)

    def test_exact_paired_perm_and_wilcoxon(self) -> None:
        # All 6 positive -> 2 / 64 = 1/32.
        self.assertEqual(sc.exact_paired_perm_pvalue_int([2, 2, 2, 2, 2, 2]), Fraction(1, 32))
        self.assertEqual(sc.exact_sign_test_pvalue([Fraction(1, 10)] * 6), Fraction(1, 32))
        self.assertEqual(sc.exact_wilcoxon_signed_rank_pvalue([Fraction(1, 10)] * 6), Fraction(1, 32))
        # Balanced zero diffs -> p = 1.
        self.assertEqual(sc.exact_paired_perm_pvalue_int([0, 0, 0]), Fraction(1, 1))

    def test_gate0_verdicts_pass_and_defeated_and_abort(self) -> None:
        # 20 pairs: reviewer A always picks A (regret 1/2), reviewer B always picks B (regret 0).
        pass_recs = []
        for i in range(20):
            pass_recs.append(
                {
                    "id": f"S{i + 1:02d}",
                    "domain": "rfc_text",
                    "l_mdl_A": "1/2",
                    "l_mdl_B": "1/4",
                    "regret_A": "1/4",
                    "regret_B": "0",
                    "raw_A_AB": 1,
                    "raw_A_BA": 2,
                    "raw_B_AB": 2,
                    "raw_B_BA": 1,
                    "norm_A_AB": 1,
                    "norm_A_BA": 2,
                    "norm_B_AB": 2,
                    "norm_B_BA": 1,
                }
            )
        res_pass = sc.score_gate0(pass_recs, freeze_verified=True, ast_semantic_mismatches=0)
        self.assertEqual(res_pass["raw"]["d_obs"], "1/1")
        self.assertEqual(res_pass["raw"]["delta_u_obs"], "1/4")
        self.assertEqual(res_pass["overall_verdict"], "PASS")
        self.assertTrue(res_pass["gates"]["G4_power_feasible"])

        # Same choices but equal quality (regret 0/0) -> G3 fails -> DEFEATED.
        tie_recs = [dict(r, regret_A="0", regret_B="0") for r in pass_recs]
        res_def = sc.score_gate0(tie_recs, freeze_verified=True, ast_semantic_mismatches=0)
        self.assertEqual(res_def["overall_verdict"], "DEFEATED")
        self.assertFalse(res_def["gates"]["G3_harm_asymmetry"])

        # Freeze failure -> INCONCLUSIVE_G0_ABORT.
        res_abort = sc.score_gate0(pass_recs, freeze_verified=False, ast_semantic_mismatches=0)
        self.assertEqual(res_abort["headline_verdict"], "INCONCLUSIVE_G0_ABORT")

    def test_missing_reviews_produce_conservative_gap_bounds(self) -> None:
        recs = []
        for i in range(16):
            recs.append(
                {
                    "id": f"S{i + 1:02d}",
                    "domain": "c_source",
                    "l_mdl_A": "1/2",
                    "l_mdl_B": "1/2",
                    "regret_A": "0",
                    "regret_B": "0",
                    "raw_A_AB": 1 if i >= 2 else None,
                    "raw_A_BA": 2,
                    "raw_B_AB": 2,
                    "raw_B_BA": 1,
                    "norm_A_AB": 1,
                    "norm_A_BA": 2,
                    "norm_B_AB": 2,
                    "norm_B_BA": 1,
                }
            )
        res = sc.score_gate0(recs, freeze_verified=True, ast_semantic_mismatches=0)
        lb, ub = res["raw"]["d_gap_bounds"]
        self.assertEqual(ub, "1/1")
        self.assertEqual(Fraction(lb), Fraction(15, 16))


if __name__ == "__main__":
    unittest.main()
