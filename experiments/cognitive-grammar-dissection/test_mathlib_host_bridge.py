#!/usr/bin/env python3
"""Unit and adversarial tamper tests for Dual-Mode Mathlib Host Bridge (`-B -O` safe, 0 asserts)."""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import mathlib_host_bridge as mhb


class DualModeHostBridgeTests(unittest.TestCase):
    def test_live_host_bridge_44_obligations(self) -> None:
        ok, receipt = mhb.run_host_bridge(write_receipt=False, skip_compile=True)
        self.assertTrue(ok, msg=f"Host bridge failed: {receipt.get('errors')}")
        self.assertEqual(receipt["status"], "PASS")
        self.assertEqual(receipt["host_axiom_violations"], [])
        self.assertEqual(receipt["live_lean_compiled_mathlib_count"], 4)
        self.assertEqual(receipt["sealed_receipt_verified_mathlib_count"], 35)
        self.assertEqual(receipt["mathlib_discharged_count"], 39)
        self.assertEqual(receipt["zero_axiom_verified_count"], 5)
        self.assertEqual(receipt["obligations_verified"], 44)
        self.assertEqual(receipt["firewall1_status"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_rejects_missing_constant_and_budget_violation_mode_a(self) -> None:
        ok, res = mhb.audit_mode_a_live(
            import_modules=["DaoliGrammarHostBridge"],
            obligations=[
                {
                    "global_index": 999,
                    "budget": "MATHLIB_STD3",
                    "family": "Tamper",
                    "constant": "HostBridge.nonexistent_theorem_xyz",
                    "bridge_witness": "HostBridge.discharge_finite_prob_krylov",
                },
                {
                    "global_index": 49,
                    "budget": "ZERO_AXIOM",
                    "family": "FiniteProbKrylov",
                    "constant": "FiniteProb.tvDist_pushforward_le",
                    "bridge_witness": "HostBridge.pushforward_satisfies_cgg_vdpi",
                },
            ],
            extra_lean_paths=[mhb.BECOMING_WS / ".lake/build/lib/lean"],
            audit_root_module=None,
        )
        self.assertFalse(ok)
        self.assertEqual(len(res["obligations"]), 2)
        self.assertEqual(res["obligations"][0]["status"], "REJECTED")
        self.assertEqual(res["obligations"][1]["status"], "REJECTED")

    def test_rejects_sorry_and_custom_axiom_mode_a(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            sorry_src = tdir / "TamperSorry.lean"
            sorry_src.write_text("theorem bad_sorry : False := sorry\n", encoding="utf-8")
            ok_s, errs_s = mhb.build_host_bridge_olean(sorry_src, tdir / "b1")
            self.assertFalse(ok_s)
            self.assertTrue(any("sorry" in e for e in errs_s))

            ax_src = tdir / "TamperAx.lean"
            ax_src.write_text("axiom badCustomAx : False\ntheorem bad_from_ax : False := badCustomAx\n", encoding="utf-8")
            lib_dir = tdir / "b2" / "lib" / "lean"
            lib_dir.mkdir(parents=True, exist_ok=True)
            env = os.environ.copy()
            env["LEAN_PATH"] = ":".join(str(p) for p in mhb.build_host_lean_path([lib_dir]))
            comp = subprocess.run(
                [mhb.LEAN_BIN, "-j1", "-o", str(lib_dir / "TamperAx.olean"), str(ax_src)],
                cwd=tdir,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(comp.returncode, 0)
            ok_a, res_a = mhb.audit_mode_a_live(
                import_modules=["TamperAx"],
                obligations=[{
                    "global_index": None,
                    "budget": "MATHLIB_STD3",
                    "family": "Tamper",
                    "constant": "bad_from_ax",
                    "bridge_witness": None,
                }],
                extra_lean_paths=[lib_dir],
                audit_root_module="TamperAx",
            )
            self.assertFalse(ok_a)
            self.assertEqual(res_a["obligations"][0]["status"], "REJECTED")
            self.assertIn("badCustomAx", res_a["obligations"][0]["axioms"])

    def test_rejects_mode_b_source_sha256_drift(self) -> None:
        ob = next(o for o in mhb.DEFAULT_OBLIGATIONS if o["global_index"] == 40)
        with tempfile.TemporaryDirectory() as td:
            mutated_src = Path(td) / "PauliCompatibility.lean"
            orig_src = mhb.BECOMING_WS / "layer-joins/LayerJoins/PauliCompatibility.lean"
            mutated_src.write_text(orig_src.read_text(encoding="utf-8") + "\n-- 1-byte tamper\n", encoding="utf-8")
            res = mhb.verify_mode_b_obligation(ob, {}, source_override=mutated_src)
            self.assertEqual(res["status"], "REJECTED")
            self.assertFalse(res["source_sha256_verified"])
            self.assertTrue(any("SHA-256 drift" in e for e in res["errors"]))


if __name__ == "__main__":
    unittest.main()
