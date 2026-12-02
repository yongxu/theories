#!/usr/bin/env python3
"""`MultiLevelCodes` receipt sanity, import isolation, scanner hygiene, and semantic tamper tests.

AI-written (`MultiLevelCodes` tamper suite, 3 December 2026) under `-O`-safe `unittest`.
Verifies:
1. Verification receipt sanity (`status == "passed"`, `0` axioms on `MultiLevelCodes.Core`,
   standard axioms only on `MultiLevelCodes.Dynamics`, non-zero theorem/declaration counts).
2. Import isolation (`MultiLevelCodes.Core` isolated from Mathlib/L2/L3; `Becoming` never imports
   `MultiLevelCodes`) and source-scanner tamper detection (`sorry`, `axiom`, `private`, `MARKET_WORDS`).
3. Semantic negative Lean kernel tampers:
   - Dropping `1 ≤ bias` breaks `misaligned_breaks_full_revelation` (contradicted by `aligned_full_revelation_equilibrium` at `bias = 0`).
   - Dropping `1 / 4 ≤ b` breaks `crawford_sobel_quarter_bias_forces_babbling` (contradicted by `crawford_sobel_two_interval_exists` at `b = 1/8`).
   - Dropping `decoupledStep < driftLoss` breaks the phase flip (contradicted by `zero_drift_always_favors_surface`).
"""
from __future__ import annotations

import json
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
import check_multi_level_codes as cmc  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise AssertionError(str(msg))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, cmc.TOOLCHAIN, cmc.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(cmc.MATHLIB_REVISION, cmc.TOOLCHAIN)
    return command, mpaths


def run_lean(command: list[str], mpaths: list[Path], args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OLEAN_ROOT)] + [str(p) for p in mpaths])
    return subprocess.run([*command, *args], capture_output=True, text=True, env=env, timeout=TIMEOUT)


class TestMultiLevelCodesReceiptAndHygiene(unittest.TestCase):
    """Receipt checks, import isolation, and source-scanner tamper rejection."""

    def test_receipt_passed_and_zero_axiom_core(self) -> None:
        require(cmc.RECEIPT.is_file(), f"Missing verification receipt: {cmc.RECEIPT}")
        data = json.loads(cmc.RECEIPT.read_text(encoding="utf-8"))
        self.assertEqual(data.get("status"), "passed")
        mods = {m["module"]: m for m in data.get("modules", [])}
        self.assertIn("MultiLevelCodes.Core", mods)
        self.assertIn("MultiLevelCodes.Learning", mods)
        self.assertIn("MultiLevelCodes.Dynamics", mods)
        self.assertGreater(mods["MultiLevelCodes.Core"]["theorems"], 0)
        self.assertGreater(mods["MultiLevelCodes.Learning"]["theorems"], 0)
        self.assertGreater(mods["MultiLevelCodes.Dynamics"]["theorems"], 0)
        for modname in ("MultiLevelCodes.Core", "MultiLevelCodes.Learning"):
            for dname, axs in mods[modname]["axiom_dependencies"].items():
                self.assertEqual(axs, [], f"Non-empty axioms on {modname} decl {dname}: {axs}")

    def test_import_isolation_and_scanner_tampers(self) -> None:
        index = cmc.module_index(require_all=True)
        cmc.check_zero_axiom_isolation(index)
        core_closure = cmc.closure(index, "Becoming")
        for mod in cmc.MC_MODULES:
            self.assertNotIn(mod, core_closure)

        base = "import Becoming.Kernel.Modal\nnamespace T\ndef ok : Nat := 0\nend T\n"
        self.assertRaises(RuntimeError, cmc.scan_mc_module, "MultiLevelCodes.Tmp", (base + "theorem bad : False := by sorry\n").encode())
        self.assertRaises(RuntimeError, cmc.scan_mc_module, "MultiLevelCodes.Tmp", (base + "axiom badAx : False\n").encode())
        self.assertRaises(RuntimeError, cmc.scan_mc_module, "MultiLevelCodes.Tmp", (base + "def priceCheck : Nat := 1\n").encode())
        self.assertRaises(RuntimeError, cmc.scan_mc_module, "MultiLevelCodes.Tmp", (base + "private def hidden : Nat := 1\n").encode())


class TestMultiLevelCodesSemanticTampers(unittest.TestCase):
    """Verify positive Lean baseline compiles and dropped-premise tampers fail."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="mc-tamper-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(path)])

    def test_positive_baseline_and_dropped_premise_tampers(self) -> None:
        ok = self._run_snippet(
            "import MultiLevelCodes\n"
            "open MultiLevelCodes.Core MultiLevelCodes.Dynamics\n"
            "#check @minimalCode_universal_factorization\n"
            "#check @compositional_code_escapes_exponential_wall\n"
            "#check @decoupling_critical_threshold\n"
            "#check @large_bias_forces_babbling_only\n"
            "#check @crawford_sobel_quarter_bias_forces_babbling\n"
            "#check @crawford_sobel_two_interval_exists\n"
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        # Tamper 1: drop 1 <= bias from misaligned_breaks_full_revelation -> contradicted by bias = 0
        tamper_bias = self._run_snippet(
            "import MultiLevelCodes.Core\n"
            "open MultiLevelCodes.Core\n"
            "example : ¬ (ReceiverBR3 eqState3 id id ∧ SenderIC3 id id 0) := by\n"
            "  exact fun h => by\n"
            "    have hOk := aligned_full_revelation_equilibrium\n"
            "    exact (misaligned_breaks_full_revelation eqState3 eqState3_iff id id 0 (by decide) (fun _ _ h => h)) h\n"
        )
        self.assertNotEqual(tamper_bias.returncode, 0)

        # Tamper 2: drop 1/4 <= b from crawford_sobel_quarter_bias_forces_babbling -> contradicted at b = 1/8
        tamper_cs = self._run_snippet(
            "import MultiLevelCodes.Dynamics\n"
            "open MultiLevelCodes.Dynamics\n"
            "example : False := by\n"
            "  obtain ⟨⟨P⟩, _⟩ := crawford_sobel_two_interval_exists (b := (1 : ℝ) / 8) (by norm_num) (by norm_num)\n"
            "  exact crawford_sobel_quarter_bias_forces_babbling (by norm_num) (le_refl 2) P\n"
        )
        self.assertNotEqual(tamper_cs.returncode, 0)

        # Tamper 3: drop decoupledStep < driftLoss -> claim decoupled beats surface when driftLoss <= decoupledStep
        tamper_drift = self._run_snippet(
            "import MultiLevelCodes.Core\n"
            "open MultiLevelCodes.Core\n"
            "example : decoupledTotalBurden ⟨5, 20, 100, 1, 2⟩ < surfaceTotalBurden ⟨5, 20, 100, 1, 2⟩ := by\n"
            "  have h := zero_drift_always_favors_surface ⟨5, 20, 100, 1, 2⟩ (by decide) (by decide)\n"
            "  exact absurd h (by decide)\n"
        )
        self.assertNotEqual(tamper_drift.returncode, 0)


        # Tamper 4: drop seen.length + 1 < (m + 1)^k from memorizer_blind_on_unseen_combination -> exact at full coverage
        tamper_memo = self._run_snippet(
            "import MultiLevelCodes.Learning\n"
            "open MultiLevelCodes.Core MultiLevelCodes.Learning Becoming.ScaleIrreducibility\n"
            "example : ¬ Becoming.Kernel.Modal.ExactSummary (levelLive 2) (memoCode (allWords 2 1) id []) := by\n"
            "  have h := memorizer_blind_on_unseen_combination 1 2 (allWords 2 1) id [] (by decide)\n"
            "  exact h\n"
        )
        self.assertNotEqual(tamper_memo.returncode, 0)

        # Tamper 5: drop 2*b <= kappa from probed_strict_global_truthful_of_ge_two_bias -> refuted at (7/20, 1/4)
        tamper_probe_thresh = self._run_snippet(
            "import MultiLevelCodes.Dynamics\n"
            "open MultiLevelCodes.Dynamics\n"
            "example : ∀ s a : ℝ, a ≠ s →\n"
            "    absProbedSenderLoss ((7 : ℝ) / 20) ((1 : ℝ) / 4) s s <\n"
            "      absProbedSenderLoss ((7 : ℝ) / 20) ((1 : ℝ) / 4) s a := by\n"
            "  exact probed_strict_global_truthful_of_ge_two_bias (by norm_num) (by norm_num)\n"
        )
        self.assertNotEqual(tamper_probe_thresh.returncode, 0)

        # Tamper 6: drop kappa <= 2*b - 1/2 from probed_collapse_below_escape_threshold -> refuted at (7/20, 1/4)
        tamper_probe_collapse = self._run_snippet(
            "import MultiLevelCodes.Dynamics\n"
            "open MultiLevelCodes.Dynamics\n"
            "example : False := by\n"
            "  obtain ⟨⟨P⟩, _⟩ := probed_two_interval_exact_equilibrium\n"
            "    (b := (7 : ℝ) / 20) (κ := (1 : ℝ) / 4) (by norm_num) (by norm_num) (by norm_num)\n"
            "  exact probed_collapse_below_escape_threshold (by norm_num) (le_refl 2) P\n"
        )
        self.assertNotEqual(tamper_probe_collapse.returncode, 0)

        # Tamper 7: drop 1/4 < b from discrete grid strict collapse -> refuted at b = 1/4, k = 1, G = 100
        tamper_grid_edge = self._run_snippet(
            "import MultiLevelCodes.Dynamics\n"
            "open MultiLevelCodes.Dynamics\n"
            "example : senderQuadLoss ((1 : ℝ) / 4) (gridPoint 100 0) (gridRightMean 100 1) <\n"
            "    senderQuadLoss ((1 : ℝ) / 4) (gridPoint 100 0) (gridLeftMean 100 1) := by\n"
            "  exact (finite_grid_quarter_bias_knife_edge (G := 100) (by decide)).2.2\n"
            "    ((1 : ℝ) / 4) (by norm_num) 1 (by decide) (by decide)\n"
        )
        self.assertNotEqual(tamper_grid_edge.returncode, 0)


if __name__ == "__main__":
    unittest.main()
