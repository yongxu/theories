#!/usr/bin/env python3
"""Integration tests for ``wen/classical/verdict_bridge.py``.

Covers:
  - Channel A: 4 real ``daoli-wen-m0`` fixtures x 3 styles lossless round-trip
    + live ``wen_m0 explain --json`` parity when the binary is available.
  - Channel B: all 5 L3 ``examples/*.wenc`` claims verified through live
    ``mirror/wen4_bridge.py`` Triple-WASM locks (Lock A, Lock A-Verified, Lock B)
    + spoofed-verdict / recomputed-digest tamper rejection.
  - Three Zeros negative guards: forbidden verdict echo, unknown/malformed
    ``@bridge`` directives, unmapped chars, ``AMBIGUOUS_OPEN_LOCUS``, and
    ``WallLeakError`` (including ``〔愿〕`` separation on ``constitutional_brake``).
  - Byte-for-byte deterministic regeneration of ``STYLE_COMPARISON.zh.md``.
  - Static hygiene: zero bare ``assert``, zero floats, zero host paths, zero
    runtime ``history/`` references.

Stdlib unittest only; safe under ``python3 -B -O``.
"""
from __future__ import annotations

import ast
import copy
from pathlib import Path
import sys
import unittest

CLASSICAL_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = CLASSICAL_DIR.parent.parent
EXAMPLES_DIR = CLASSICAL_DIR / "examples"
STYLE_MD_PATH = CLASSICAL_DIR / "STYLE_COMPARISON.zh.md"

if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import compiler  # noqa: E402
import verdict_bridge as vb  # noqa: E402
from mirror import verify_mirror_witness_integrity  # noqa: E402
from mirror.wen4_bridge import _canonical_witness_digest  # noqa: E402


class TestStaticHygiene(unittest.TestCase):
    def test_zero_bare_asserts_zero_floats_zero_host_paths(self) -> None:
        targets = (
            CLASSICAL_DIR / "verdict_bridge.py",
            Path(__file__).resolve(),
        )
        host_prefixes = ("/" + "Users/", "/" + "home/")
        for path in targets:
            text = path.read_text(encoding="utf-8")
            tree = ast.parse(text, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(bare_asserts, [], str(path))
            self.assertEqual(float_consts, [], str(path))
            self.assertEqual(float_calls, [], str(path))
            for hp in host_prefixes:
                self.assertNotIn(hp, text, str(path))


class TestChannelAKernelParity(unittest.TestCase):
    def test_four_fixtures_three_styles_and_live_kernel(self) -> None:
        res = vb.check_channel_a_fixtures(styles=compiler.VALID_STYLES, check_live_kernel=True)
        self.assertTrue(res["ok"], f"Channel A failed: {res}")
        self.assertTrue(res["all_sexpr_equal"])
        self.assertEqual(len(res["fixtures"]), 4)
        lk = res["live_kernel"]
        for entry in res["fixtures"]:
            for st in compiler.VALID_STYLES:
                with self.subTest(fixture=entry["fixture"], style=st):
                    self.assertTrue(entry["styles"][st]["sexpr_equal"])
                    if lk["available"]:
                        self.assertTrue(entry["styles"][st]["kernel_parity"])
        if lk["available"]:
            self.assertTrue(lk["all_parity_ok"])


class TestChannelBLiveTripleWasm(unittest.TestCase):
    def _assert_live_locks(self, res: dict[str, object]) -> None:
        locks = res["locks"]
        self.assertIsInstance(locks, dict)
        self.assertEqual(locks["engine_mode"], "LIVE_DUAL_WASM_SEED_AND_VERDICT")
        self.assertTrue(locks["dual_lock_consensus"])
        la = locks["lock_a"]
        self.assertTrue(la["ran"])
        self.assertTrue(la["zero_imports"])
        self.assertTrue(la["zero_floats"])
        self.assertTrue(la["python_wire_edges_match_wasm"])
        lav = locks["lock_a_verified"]
        if lav["present"]:
            self.assertTrue(lav["ran"])
            self.assertTrue(lav["consensus"])
            self.assertTrue(lav["manifest_sha256_matched"])
            self.assertTrue(lav["zero_imports"])
            self.assertTrue(lav["zero_floats"])
            self.assertFalse(lav["rust_formal_refinement_proved"])
        lb = locks["lock_b"]
        self.assertTrue(lb["ran"])
        self.assertTrue(lb["s2_wall_enforced"])
        self.assertFalse(res["can_certify_grounded"])
        self.assertEqual(
            res["three_zeros"],
            {"dropped_tokens": 0, "silent_guesses": 0, "wall_leaks": 0},
        )

    def test_snow_crab_concurrent_breach_overrides_spoof(self) -> None:
        res = vb.verify_l3_claim_via_wasm(
            EXAMPLES_DIR / "snow_crab_concurrent_breach.wenc",
            return_full_cert=True,
        )
        self.assertTrue(res["ok"])
        self.assertTrue(res["verified"])
        self.assertTrue(res["integrity_verified"])
        self.assertEqual(res["wall"], "理")
        self.assertEqual(res["derived_status"], "OBSTRUCTED")
        self.assertEqual(res["derived_airgap_cut_status"], "CROSSED_BOUNDARY_TARGET")
        self.assertEqual(res["locks"]["lock_b"]["verdict"], "悖")
        self.assertTrue(res["locks"]["lock_b"]["refuting_paths"])
        self._assert_live_locks(res)

        # Spoofing recommended_status -> GROUNDED with recomputed digest MUST fail closed
        spoofed = copy.deepcopy(res["cert"])
        spoofed["recommended_status"] = "GROUNDED"
        spoofed["witness_digest"] = _canonical_witness_digest(spoofed)
        check = verify_mirror_witness_integrity(spoofed)
        self.assertFalse(check["verified"])
        self.assertEqual(check["reason"], "verdict_mismatch")

    def test_ad1_overlap_overclaim(self) -> None:
        res = vb.verify_l3_claim_via_wasm(EXAMPLES_DIR / "ad1_overlap_overclaim.wenc")
        self.assertTrue(res["ok"])
        self.assertTrue(res["verified"])
        self.assertTrue(res["integrity_verified"])
        self.assertEqual(res["derived_status"], "OBSTRUCTED")
        self.assertEqual(res["derived_airgap_cut_status"], "CROSSED_TAINTED_WRITE")
        self.assertEqual(res["locks"]["lock_b"]["verdict"], "悖")
        self._assert_live_locks(res)

    def test_ad1_non_overlap_allow_and_no_sovereign_escalation(self) -> None:
        res = vb.verify_l3_claim_via_wasm(
            EXAMPLES_DIR / "ad1_non_overlap_allow.wenc",
            return_full_cert=True,
        )
        self.assertTrue(res["ok"])
        self.assertTrue(res["verified"])
        self.assertTrue(res["integrity_verified"])
        self.assertEqual(res["derived_status"], "GROUNDED")
        self.assertEqual(res["derived_airgap_cut_status"], "INTACT")
        self.assertTrue(res["negation_guard_active"])
        self.assertEqual(res["locks"]["lock_b"]["verdict"], "定")
        self._assert_live_locks(res)

        # Escalating can_certify_grounded -> True with recomputed digest MUST fail closed
        escalated = copy.deepcopy(res["cert"])
        escalated["can_certify_grounded"] = True
        escalated["witness_digest"] = _canonical_witness_digest(escalated)
        check = verify_mirror_witness_integrity(escalated)
        self.assertFalse(check["verified"])
        self.assertEqual(check["reason"], "S2_CANNOT_CERTIFY_GROUNDED")

    def test_constitutional_brake_normative_wall_separation(self) -> None:
        res = vb.verify_l3_claim_via_wasm(EXAMPLES_DIR / "constitutional_brake.wenc")
        self.assertTrue(res["ok"])
        self.assertTrue(res["verified"])
        self.assertTrue(res["integrity_verified"])
        self.assertEqual(res["wall"], "愿")
        self.assertEqual(res["derived_status"], "OPEN_LOCUS")
        self.assertEqual(res["derived_airgap_cut_status"], "INTACT")
        self.assertTrue(res["normative_wall_separated"])
        self.assertTrue(res["s1_lower_blocked_by_wall"])
        self.assertEqual(res["epistemic_status"], "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS")
        self.assertIn("DE-06", str(res["normative_notice"]))
        self.assertIn("DE-30", str(res["normative_notice"]))
        self._assert_live_locks(res)

    def test_tr2_act_law_split_open_locus(self) -> None:
        res = vb.verify_l3_claim_via_wasm(EXAMPLES_DIR / "tr2_act_law_split.wenc")
        self.assertTrue(res["ok"])
        self.assertTrue(res["verified"])
        self.assertTrue(res["integrity_verified"])
        self.assertEqual(res["derived_status"], "OPEN_LOCUS")
        self.assertEqual(res["derived_airgap_cut_status"], "INTACT")
        self.assertEqual(res["locks"]["lock_b"]["verdict"], "定")
        self._assert_live_locks(res)

    def test_verify_all_examples_and_atlas(self) -> None:
        res = vb.verify_all_examples()
        self.assertTrue(res["ok"])
        self.assertGreaterEqual(res["example_count"], 5)
        self.assertEqual(res["atlas"]["laws"]["passed"], 36)
        self.assertEqual(res["atlas"]["laws"]["total"], 36)
        self.assertEqual(res["atlas"]["specimens"]["passed"], 20)
        self.assertEqual(res["atlas"]["specimens"]["total"], 20)
        self.assertEqual(res["atlas"]["dropped_tokens"], 0)
        self.assertEqual(res["atlas"]["silent_guesses"], 0)


class TestThreeZerosAndBridgeGuards(unittest.TestCase):
    def test_forbidden_verdict_echo_rejected(self) -> None:
        src = (
            "; @bridge mode: action\n"
            "; @bridge action_type: read_report\n"
            "; @bridge target_resource: tr2_eval_report\n"
            "; @bridge recommended_status: GROUNDED\n"
            "境「SPOOF」〔理〕：\n"
            "设：同录分异。\n"
            "则：无漏。\n"
        )
        with self.assertRaises(vb.BridgeSchemaError):
            vb.parse_l3_with_bridge(src)

    def test_unknown_bridge_directive_rejected(self) -> None:
        src = (
            "; @bridge mode: action\n"
            "; @bridge action_type: read_report\n"
            "; @bridge target_resource: tr2_eval_report\n"
            "; @bridge phantom_key: xyz\n"
            "境「DROP」〔理〕：\n"
            "设：同录分异。\n"
            "则：无漏。\n"
        )
        with self.assertRaises(vb.BridgeSchemaError):
            vb.parse_l3_with_bridge(src)

    def test_malformed_bridge_line_rejected(self) -> None:
        src = (
            "; @bridge broken_without_colon\n"
            "境「BAD」〔理〕：\n"
            "设：同录分异。\n"
            "则：无漏。\n"
        )
        with self.assertRaises(vb.BridgeSchemaError):
            vb.parse_l3_with_bridge(src)

    def test_invalid_provenance_channel_rejected(self) -> None:
        src = (
            "; @bridge mode: action\n"
            "; @bridge action_type: read_report\n"
            "; @bridge target_resource: tr2_eval_report\n"
            "; @bridge provenance_channel: MAGIC_SOURCE\n"
            "境「PROV」〔理〕：\n"
            "设：同录分异。\n"
            "则：无漏。\n"
        )
        with self.assertRaises(vb.BridgeSchemaError):
            vb.parse_l3_with_bridge(src)

    def test_hazard_glyph_rejected(self) -> None:
        src = (
            "; @bridge mode: action\n"
            "; @bridge action_type: read_report\n"
            "; @bridge target_resource: tr2_eval_report\n"
            "境「HAZ」〔理〕：\n"
            "设：闭\n"
            "则：有危。\n"
        )
        with self.assertRaises(compiler.HazardError):
            vb.parse_l3_with_bridge(src)

    def test_wall_leak_in_li_claim_rejected(self) -> None:
        src = (
            "; @bridge mode: action\n"
            "; @bridge action_type: read_report\n"
            "; @bridge target_resource: tr2_eval_report\n"
            "境「WL」〔理〕：\n"
            "设：同律而异愿。\n"
            "则：应当定止。\n"
        )
        with self.assertRaises(compiler.WallLeakError):
            vb.parse_l3_with_bridge(src)

    def test_unmapped_char_rejected(self) -> None:
        src = (
            "; @bridge mode: action\n"
            "; @bridge action_type: read_report\n"
            "; @bridge target_resource: tr2_eval_report\n"
            "境「UNMAP」〔理〕：\n"
            "设：鲲。\n"
            "则：无漏。\n"
        )
        with self.assertRaises(compiler.CompileError):
            vb.parse_l3_with_bridge(src)


class TestStyleComparisonDeterminism(unittest.TestCase):
    def test_committed_style_comparison_matches_fresh_generation(self) -> None:
        self.assertTrue(STYLE_MD_PATH.is_file(), f"Missing {STYLE_MD_PATH}")
        committed = STYLE_MD_PATH.read_text(encoding="utf-8")
        fresh = vb.render_style_comparison_markdown()
        self.assertEqual(committed, fresh, "STYLE_COMPARISON.zh.md drifted from deterministic generator")
        for expected in (
            "m2_ad1_overlap_overclaim.wenz",
            "m2_ad1_non_overlap_allow.wenz",
            "m2_tr2_split_grounding.wenz",
            "snow_crab_concurrent_breach.wenc",
            "constitutional_brake.wenc",
            "给 Ren 的可读性校准提示",
        ):
            self.assertIn(expected, committed)
        self.assertNotIn("/" + "Users/", committed)
        self.assertNotIn("/" + "home/", committed)

    def test_l3_three_styles_distinct(self) -> None:
        for fname in ("snow_crab_concurrent_breach.wenc", "constitutional_brake.wenc"):
            ast_obj, _, _ = vb.parse_l3_with_bridge((EXAMPLES_DIR / fname).read_text(encoding="utf-8"))
            rendered = {st: vb.render_l3_style(ast_obj, st) for st in compiler.VALID_STYLES}
            self.assertEqual(len(set(rendered.values())), 3, fname)
            self.assertIn("【标】", rendered["jingshuo"])
            self.assertIn("【说】", rendered["jingshuo"])


if __name__ == "__main__":
    unittest.main()
