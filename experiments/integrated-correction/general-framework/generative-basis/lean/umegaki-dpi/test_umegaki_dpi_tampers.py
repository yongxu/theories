#!/usr/bin/env python3
"""`UmegakiDPI` semantic tamper, hygiene & import-isolation test suite.

Run under `-O` (`python3 -B -O -m unittest umegaki-dpi/test_umegaki_dpi_tampers.py -v`).
Verifies:
1. Import isolation (`Becoming`, `OperationalSpace`, `QuantumOperatorLayer` never import
   `UmegakiDPI`; `UmegakiDPI` never imports `UniversalKernel`) and source hygiene.
2. Source-scanner tamper detection (`sorry`, `axiom`, `MARKET_WORDS`, `private`, upward import).
3. Positive baseline checks + 4 semantic Lean kernel negative tampers:
   - Dropping `SupportLe` on `(|0⟩⟨0|, |1⟩⟨1|)` under `amplitudeDampingHalf` reverses DPI.
   - Reversing `umegakiRelEnt_dpi_kraus` direction on `completeDepolarizingQubit` fails Lean.
   - Non-unital map `K = (1/2) I` fails `KrausChannel.tp` (would break Kadison–Schwarz).
   - Non-commuting `umegaki_noncommuting_qubit_pos` cannot have `umegakiRelEnt = 0`.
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
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import check_umegaki_dpi as cud  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, cud.TOOLCHAIN, cud.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(cud.MATHLIB_REVISION, cud.TOOLCHAIN)
    return command, mpaths


def run_lean(command: list[str], mpaths: list[Path], args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OLEAN_ROOT)] + [str(p) for p in mpaths])
    return subprocess.run([*command, *args], capture_output=True, text=True, env=env, timeout=TIMEOUT)


class TestUmegakiDPIImportIsolationAndHygiene(unittest.TestCase):
    """Static import isolation, hygiene, and source-scanner tamper rejection."""

    def test_import_isolation_and_hygiene(self) -> None:
        index = cud.module_index(require_all=True)
        cud.check_import_isolation(index)
        for mod in ("UmegakiDPI.Core", "UmegakiDPI.Corollaries"):
            decls = cud.scan_umegaki_module(mod, index[mod][0].read_bytes(), allow_empty=False)
            self.assertGreater(len(decls), 0)
        cud.scan_umegaki_module("UmegakiDPI", index["UmegakiDPI"][0].read_bytes(), allow_empty=True)

    def test_tamper_sorry_axiom_market_private_and_upward_import_rejected(self) -> None:
        base = "import OperationalSpace.Base\nnamespace T\ndef ok : Nat := 0\nend T\n"
        self.assertRaises(
            RuntimeError,
            cud.scan_umegaki_module,
            "UmegakiDPI.Tmp",
            (base + "theorem bad : False := by sorry\n").encode(),
        )
        self.assertRaises(
            RuntimeError,
            cud.scan_umegaki_module,
            "UmegakiDPI.Tmp",
            (base + "axiom badAx : False\n").encode(),
        )
        self.assertRaises(
            RuntimeError,
            cud.scan_umegaki_module,
            "UmegakiDPI.Tmp",
            (base + "def priceCheck : Nat := 1\n").encode(),
        )
        self.assertRaises(
            RuntimeError,
            cud.scan_umegaki_module,
            "UmegakiDPI.Tmp",
            (base + "private def hidden : Nat := 1\n").encode(),
        )
        with tempfile.TemporaryDirectory(prefix="uq1-iso-") as tmp:
            tpath = Path(tmp) / "BadUpstream.lean"
            tpath.write_text("import UmegakiDPI\n", encoding="utf-8")
            bad_index = cud.module_index(require_all=True)
            bad_index["QuantumOperatorLayer"] = [tpath]
            self.assertRaises(RuntimeError, cud.check_import_isolation, bad_index)


class TestUmegakiDPISemanticTampers(unittest.TestCase):
    """Verify positive Lean proofs compile and false/tampered claims are rejected by Lean."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="uq1-tamper-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(path)])

    def test_positive_baseline_and_semantic_tampers(self) -> None:
        ok = self._run_snippet(
            "import UmegakiDPI\n"
            "open UmegakiDPI QuantumOperatorLayer\n"
            "#check @UmegakiDPI.umegakiRelEnt_dpi_kraus\n"
            "#check @UmegakiDPI.umegakiRelEnt_dpi_kraus_of_posDef\n"
            "#check @UmegakiDPI.two_mul_traceDist_sq_le_umegakiRelEnt\n"
            "#check @UmegakiDPI.two_mul_baseDist_sq_le_umegakiRelEnt\n"
            "#check @UmegakiDPI.umegakiRelEnt_joint_convex\n"
            "#check @UmegakiDPI.umegakiRelEnt_eq_zero_iff\n"
            "example : umegakiRelEnt ket0Qubit ket1Qubit < "
            "umegakiRelEnt (amplitudeDampingHalf.applyDensity ket0Qubit) "
            "(amplitudeDampingHalf.applyDensity ket1Qubit) := "
            "supportLe_necessary_countermodel.2.2.2\n"
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        # Tamper 1: dropping SupportLe breaks bare matrix umegakiRelEnt DPI on (|0⟩⟨0|, |1⟩⟨1|)
        bad_drop_support = self._run_snippet(
            "import UmegakiDPI\n"
            "open UmegakiDPI\n"
            "example : umegakiRelEnt (amplitudeDampingHalf.applyDensity ket0Qubit) "
            "(amplitudeDampingHalf.applyDensity ket1Qubit) ≤ umegakiRelEnt ket0Qubit ket1Qubit := by\n"
            "  have h := supportLe_necessary_countermodel.2.2.2\n"
            "  linarith\n"
        )
        self.assertNotEqual(bad_drop_support.returncode, 0)

        # Tamper 2: reversing umegakiRelEnt_dpi_kraus direction on strict contraction witness fails
        bad_reverse_dpi = self._run_snippet(
            "import UmegakiDPI\n"
            "open UmegakiDPI QuantumOperatorLayer\n"
            "example : umegakiRelEnt ket0Qubit (DensityState.maxMixed (Fin 2)) ≤ "
            "umegakiRelEnt (completeDepolarizingQubit.applyDensity ket0Qubit) "
            "(completeDepolarizingQubit.applyDensity (DensityState.maxMixed (Fin 2))) := by\n"
            "  have h := umegaki_strict_contraction_witness.1\n"
            "  linarith\n"
        )
        self.assertNotEqual(bad_reverse_dpi.returncode, 0)

        # Tamper 3: non-unital Kraus map (1/2) I_2 fails trace-preserving KrausChannel.tp
        bad_non_tp = self._run_snippet(
            "import UmegakiDPI\n"
            "open QuantumOperatorLayer\n"
            "noncomputable def badHalfId : KrausChannel Unit (Fin 2) (Fin 2) where\n"
            "  kraus _ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)\n"
            "  tp := by simp\n"
        )
        self.assertNotEqual(bad_non_tp.returncode, 0)

        # Tamper 4: non-commuting witness plusState vs biasedQubitDiag(3/4) cannot have D = 0
        bad_zero_relent = self._run_snippet(
            "import UmegakiDPI\n"
            "open UmegakiDPI\n"
            "example : umegakiRelEnt QuantumOperatorLayer.plusState "
            "(biasedQubitDiag (3 / 4 : ℝ) (by norm_num) (by norm_num)) = 0 := by\n"
            "  have h := umegaki_noncommuting_qubit_pos.2.2\n"
            "  linarith\n"
        )
        self.assertNotEqual(bad_zero_relent.returncode, 0)


if __name__ == "__main__":
    unittest.main()
