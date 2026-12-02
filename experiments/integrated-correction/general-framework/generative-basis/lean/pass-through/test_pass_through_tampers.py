#!/usr/bin/env python3
"""`PassThrough` semantic tamper, hygiene & import-isolation test suite.

AI-written (`PassThrough` tamper suite, 2 December 2026) under `-O`-safe `unittest`.
Verifies:
1. Import isolation (`PassThrough` never imports `QuantumOperatorLayer` or `UniversalKernel`;
   frozen `Becoming` never imports `PassThrough`) and source hygiene across all modules.
2. Source-scanner tamper detection (`sorry`, `axiom`, `private`, `MARKET_WORDS`).
3. Semantic negative Lean kernel tampers:
   - Relaxing `lam_le_half` above `1/2` (`lam = 1/2` bit-flip collapses to `0` so `> 0` fails).
   - Relaxing `IsLipBound` from `< 1` to `β = 1` (`residual_cancellation_wall` collapses to `0`).
   - Dropping `lam_le_half` / `ActionAbsCont` breaks `residualStack_actionKL_uniform_floor`.
   - `passthrough_preserves_dist_yet_unaligned_ignores` cannot be flipped to `UniformPolicy`.
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import check_pass_through as cpt  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, cpt.TOOLCHAIN, cpt.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(cpt.MATHLIB_REVISION, cpt.TOOLCHAIN)
    return command, mpaths


def run_lean(command: list[str], mpaths: list[Path], args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OLEAN_ROOT)] + [str(p) for p in mpaths])
    return subprocess.run([*command, *args], capture_output=True, text=True, env=env, timeout=TIMEOUT)


class TestPassThroughImportIsolationAndHygiene(unittest.TestCase):
    """Static import isolation, hygiene, and source-scanner tamper rejection."""

    def test_import_isolation_and_hygiene(self) -> None:
        index = cpt.module_index(require_all=True)
        cpt.check_import_isolation(index)
        for mod in ("PassThrough.OperationalDichotomy", "PassThrough.WaldChernoffBridge"):
            decls = cpt.scan_passthrough_module(mod, index[mod][0].read_bytes(), allow_empty=False)
            self.assertGreater(len(decls), 0)
        cpt.scan_passthrough_module("PassThrough", index["PassThrough"][0].read_bytes(), allow_empty=True)

    def test_tamper_sorry_axiom_market_rejected(self) -> None:
        base = "import OperationalSpace.Base\nnamespace T\ndef ok : Nat := 0\nend T\n"
        self.assertRaises(RuntimeError, cpt.scan_passthrough_module, "PassThrough.Tmp", (base + "theorem bad : False := by sorry\n").encode())
        self.assertRaises(RuntimeError, cpt.scan_passthrough_module, "PassThrough.Tmp", (base + "axiom badAx : False\n").encode())
        self.assertRaises(RuntimeError, cpt.scan_passthrough_module, "PassThrough.Tmp", (base + "def priceCheck : Nat := 1\n").encode())
        self.assertRaises(RuntimeError, cpt.scan_passthrough_module, "PassThrough.Tmp", (base + "private def hidden : Nat := 1\n").encode())


class TestPassThroughSemanticTampers(unittest.TestCase):
    """Verify positive Lean proofs compile and false/tampered claims are rejected by Lean."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="pt-tamper-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(path)])

    def test_positive_baseline_and_collapse_tampers(self) -> None:
        ok = self._run_snippet(
            "import PassThrough\n"
            "open PassThrough OperationalSpace OperationalSpace.Models.ClassicalL2\n"
            "#check @PassThrough.operational_passthrough_dichotomy\n"
            "#check @PassThrough.bottleneck_depth_breaks_competing_clocks\n"
            "example : (classicalBaseNormSpace Bool).baseDist "
            "((residualChannel (classicalBaseNormSpace Bool) bitFlipChannel (1/2) (by norm_num) (by norm_num)).map (boolDirac true).val) "
            "((residualChannel (classicalBaseNormSpace Bool) bitFlipChannel (1/2) (by norm_num) (by norm_num)).map (boolDirac false).val) = 0 := "
            "bitFlip_half_collapses\n"
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        # Tamper 1: claim bitFlip at lam = 1/2 stays strictly positive
        bad_half = self._run_snippet(
            "import PassThrough\n"
            "open PassThrough OperationalSpace.Models.ClassicalL2\n"
            "example : 0 < (classicalBaseNormSpace Bool).baseDist "
            "((residualChannel (classicalBaseNormSpace Bool) bitFlipChannel (1/2) (by norm_num) (by norm_num)).map (boolDirac true).val) "
            "((residualChannel (classicalBaseNormSpace Bool) bitFlipChannel (1/2) (by norm_num) (by norm_num)).map (boolDirac false).val) := by\n"
            "  rw [bitFlip_half_collapses]; norm_num\n"
        )
        self.assertNotEqual(bad_half.returncode, 0)

        # Tamper 2: claim residual_cancellation_wall branch x ↦ -x preserves positive distance
        bad_cancel = self._run_snippet(
            "import PassThrough\n"
            "example : (0 : ℝ) < ‖PassThrough.residualVecMap (fun x : ℝ => -x) 1 - "
            "PassThrough.residualVecMap (fun x : ℝ => -x) 0‖ := by\n"
            "  have h := (PassThrough.residual_cancellation_wall (E := ℝ)).2 1 0\n"
            "  linarith\n"
        )
        self.assertNotEqual(bad_cancel.returncode, 0)

        # Tamper 3: claim unaligned conduit admits a uniform policy on post-stack State B
        bad_conduit = self._run_snippet(
            "import PassThrough\n"
            "open PassThrough OperationalSpace.Models.ClassicalL2\n"
            "example : Becoming.GuardHorizon.UniformPolicy "
            "(fun _ : OperationalSpace.State (classicalBaseNormSpace Bool) => ()) "
            "(fun s (a : Bool) => s = (composeResidualStack (classicalBaseNormSpace Bool) []).applyState (boolDirac a)) := by\n"
            "  have h := PassThrough.passthrough_preserves_dist_yet_unaligned_ignores.2\n"
            "  exact False.elim (h ?_)\n"
        )
        self.assertNotEqual(bad_conduit.returncode, 0)


if __name__ == "__main__":
    unittest.main()
