#!/usr/bin/env python3
"""Tests for the zero-sidecar M1 live WASM bridge (12-op compositional kernel).

Stdlib unittest only; zero floats, zero bare asserts (safe under python3 -B -O).
"""
from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

CLASSICAL_DIR = Path(__file__).resolve().parent.parent
DISCOURSE_DIR = CLASSICAL_DIR / "discourse"
if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))

from discourse.articulation import WallViolationError  # noqa: E402
from discourse.m1_live_bridge import (  # noqa: E402
    DEFAULT_REPORT_PATH,
    M1_CLAIMS,
    _build_codecs,
    elaborate_m1_to_mirror_input,
    render_report_zh,
    run_all_m1,
)

_SIDECAR_NEEDLE = "; " + "@bridge"
_ARCHIVE_NEEDLE = "hist" + "ory/"


class TestDiscourseM1LiveBridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = run_all_m1()

    def test_all_m1_claims_and_mutations_pass(self) -> None:
        self.assertEqual(self.report["schema"], "wen-m1-zero-sidecar-v1")
        self.assertIs(self.report["all_ok"], True)
        self.assertIs(self.report["rust_formal_refinement_proved"], False)
        self.assertEqual(self.report["char_overlap"], [])
        self.assertIs(self.report["sidecar_audit"]["ok"], True)
        self.assertEqual(self.report["sidecar_audit"]["hits"], [])
        self.assertEqual(len(self.report["claims"]), 4)
        self.assertEqual(len(self.report["mutations"]), 6)
        for c in self.report["claims"]:
            self.assertIs(c["ok"], True, c["id"])
            self.assertIs(c["parity_ok"], True, c["id"])
            self.assertIs(c["wasm"]["verified"], True, c["id"])
            self.assertIs(c["wasm"]["integrity_verified"], True, c["id"])
            self.assertIs(c["wasm"]["locks"]["lock_av_checked"], True, c["id"])
            self.assertIs(c["wasm"]["locks"]["lock_av_consensus"], True, c["id"])
            self.assertIs(c["wasm"]["locks"]["rust_formal_refinement_proved"], False, c["id"])
        for m in self.report["mutations"]:
            self.assertIs(m["ok"], True, m["id"])
            self.assertIs(m["zh_bin_same_ast"], True, m["id"])

    def test_expected_live_wasm_verdicts_and_wall_isolation(self) -> None:
        by_id = {c["id"]: c for c in self.report["claims"]}
        self.assertEqual(by_id["ad1_overlap_overclaim"]["derived_status"], "OBSTRUCTED")
        self.assertEqual(by_id["ad1_overlap_overclaim"]["airgap_status"], "CROSSED_TAINTED_WRITE")
        self.assertEqual(by_id["ad1_non_overlap_allow"]["derived_status"], "GROUNDED")
        self.assertEqual(by_id["ad1_non_overlap_allow"]["airgap_status"], "INTACT")
        self.assertEqual(by_id["snow_crab_concurrent_breach"]["derived_status"], "OBSTRUCTED")
        self.assertEqual(by_id["snow_crab_concurrent_breach"]["airgap_status"], "CROSSED_BOUNDARY_TARGET")
        self.assertEqual(by_id["constitutional_brake"]["derived_status"], "OPEN_LOCUS")
        self.assertEqual(by_id["constitutional_brake"]["wall"], "U_WEI")
        self.assertIs(by_id["constitutional_brake"]["has_normative"], True)
        self.assertIn("UNRESOLVED_DISTINCTION", by_id["constitutional_brake"]["gaps"])
        self.assertIs(by_id["constitutional_brake"]["s1_blocked"], True)
        self.assertEqual(by_id["constitutional_brake"]["s1_code"], "W2_YUAN_CANNOT_BE_LI")

    def test_strict_ast_derivation_and_zero_overlap(self) -> None:
        zh, alt, bn = _build_codecs()
        self.assertEqual(sorted(zh.all_chars() & alt.all_chars()), [])
        for cid, _title, _anchor, term in M1_CLAIMS:
            z, a, b = zh.encode(term), alt.encode(term), bn.encode(term)
            self.assertNotIn(_SIDECAR_NEEDLE, z)
            self.assertNotIn(_SIDECAR_NEEDLE, a)
            d_z = elaborate_m1_to_mirror_input(zh.decode(z))
            d_a = elaborate_m1_to_mirror_input(alt.decode(a))
            d_b = elaborate_m1_to_mirror_input(bn.decode(b))
            self.assertEqual(d_z, d_a, cid)
            self.assertEqual(d_a, d_b, cid)

    def test_report_byte_identical(self) -> None:
        self.assertTrue(DEFAULT_REPORT_PATH.exists())
        expected = render_report_zh(self.report).encode("utf-8")
        self.assertEqual(DEFAULT_REPORT_PATH.read_bytes(), expected)

    def test_new_modules_hygiene(self) -> None:
        for path in (
            DISCOURSE_DIR / "compositional.py",
            DISCOURSE_DIR / "codecs" / "comp_zh_codec.py",
            DISCOURSE_DIR / "m1_live_bridge.py",
        ):
            src = path.read_text(encoding="utf-8")
            self.assertNotIn(_SIDECAR_NEEDLE, src, str(path))
            self.assertNotIn(_ARCHIVE_NEEDLE, src, str(path))
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, str(path))
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, str(path))


if __name__ == "__main__":
    unittest.main()
