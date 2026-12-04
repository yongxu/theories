#!/usr/bin/env python3
"""-O-safe negative tamper and Board Rule 9 downward-call suite for UniversalKernel.

AI-written (Phase C2 + ECW1 Downward Inversion + Wave 1 Core Kernel II Inversion,
27–28 November 2026).

Verifies:
1. Downward call-graph proofs in Lean's compiled environment (`lake env lean`):
   - `UniversalKernel.dpi_comp` invokes `Becoming.Viability.dpi_scale_comp` (`0`-axiom `L0`)
   - `UniversalKernel.ContractiveTube.toViabilityInvariant` invokes `Becoming.Viability.ScaleTube.toViabilityInvariant` (`0`-axiom `L0`)
   - `Becoming.SeamLoop.agree_refutes_factorizing_cert` invokes `Becoming.agree_refutes_factorizing_cert` (Frame Tier 0a)
   - `UniversalKernel.l3_commutant_drain_viability_split` invokes `Becoming.agree_refutes_factorizing_cert`
   - `UniversalKernel.l3_commutant_widening_heals` invokes `Becoming.widening_heals_iff`
   - `UniversalKernel.l2_kernel_tv_dpi_via_operational_space` invokes `OperationalSpace.Models.ClassicalL2.l2_kernel_tv_dpi_via_baseNorm`
   - `UniversalKernel.l2_kernel_tv_dpi_from_quantum` delegates to `UniversalKernel.l2_kernel_tv_dpi_via_operational_space` (no quantum/Cholesky detour)
   - `UniversalKernel.l3_kraus_obeys_dpi` invokes `OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm`
   - `UniversalKernel.l3_no_universal_quantum_cloning` invokes `OperationalSpace.Models.QuantumL3.l3_no_cloning_zeroQubit_plusState`,
     which invokes `OperationalSpace.no_cloning_of_product_dist_expansion` (row NPF, 30 November 2026)
   - `UniversalKernel.l3_separable_bell_local` invokes `UniversalKernel.universalBellLocality_of_chshBounded` and
     `OperationalSpace.Models.QuantumL3.l3_chsh_separable_vs_entangled`
   - `UniversalKernel.l3_pauliZ_not_nondisturbing` invokes `UniversalKernel.instrumentNonDisturbing_of_projectiveNonDisturbing`
     and `OperationalSpace.Models.QuantumL3.l3_pauliZ_instrument_disturbs`
   - `UniversalKernel.l3_mixDensity_contractive` invokes `OperationalSpace.baseDist_mixState_le`
   - `UniversalKernel.jointPOVMCompatiblePair_iff_jointEffectCompatible` invokes
     `OperationalSpace.Models.QuantumL3.jointEffectCompatible_iff_psd_table`, and
     `UniversalKernel.universalBellLocality_of_chshBounded` invokes
     `OperationalSpace.Models.QuantumL3.chshBounded_involutions` (row NPF, 30 November 2026)
   - `OperationalSpace.metaethical_firewall_universal` (the one copy; `UniversalKernel`'s same-bodied copy was
     retired on 30 November 2026, row NPF) invokes `Becoming.dynamicsLaw_cannot_entail_unrestricted`
2. Structural `L0`, `OperationalSpace`, & `UniversalKernel` downward import isolation:
   - `Becoming.Viability` does not import `Becoming.World` or `Becoming.Witnesses`.
   - `UniversalKernel.Base` and `UniversalKernel.UniversalLaws` do not import `Becoming.MasterSpine`,
     `Becoming.SeamLoop`, `ObservationalFidelity`, `AlignmentReals`, or `QuantumOperatorLayer`.
   - `OperationalSpace.Base` and `OperationalSpace.Models.ClassicalL2` do not import
     `QuantumOperatorLayer` or `UniversalKernel`.
3. Hypothesis-weakening negative tampers fail Lean typechecking (non-contractive `α = 1`, omitted
   `Respects` hypothesis, and false positivity: the live proof of `broadcastSplitP_psd` in
   `OperationalSpace.PureMarginalFactorization`, run on a copy of the split witness `broadcastSplitP`
   whose off-diagonal is doubled so that it is no longer PSD, is rejected, while the same proof on an
   unperturbed copy passes).
"""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO = Path(__file__).resolve().parents[3]
LEAN_DIR = REPO / "experiments/integrated-correction/general-framework/generative-basis/lean"
VIABILITY_FILE = LEAN_DIR / "becoming/Becoming/Viability.lean"
UK_BASE_FILE = LEAN_DIR / "universal-kernel/UniversalKernel/Base.lean"
UK_LAWS_FILE = LEAN_DIR / "universal-kernel/UniversalKernel/UniversalLaws.lean"
OS_BASE_FILE = LEAN_DIR / "operational-space/OperationalSpace/Base.lean"
OS_CLASSICALITY_FILE = LEAN_DIR / "operational-space/OperationalSpace/Classicality.lean"
OC_CLASSICAL_L2_FILE = LEAN_DIR / "observational-channels/ObservationalChannels/ClassicalL2.lean"
QOL_PURE_MARGINAL_FILE = LEAN_DIR / "quantum-operator-layer/QuantumOperatorLayer/PureMarginalFactorization.lean"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _require_built_libraries() -> None:
    """Fail at once, with what to do, where this checkout has no built Lake libraries.

    `lake env lean` in a Lean folder whose `.lake/packages` lacks Mathlib makes Lake clone it there (1.6 GB had come
    down into a fresh worktree before this test's time-out on 30 November 2026), and a snippet then finds no
    `UniversalKernel`. So the folders are looked at first and Lake is not started without them (row NW's landing;
    GATE.md, section 3.8).
    """
    wanted = (LEAN_DIR / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Init.olean",
              LEAN_DIR / ".lake/build/lib/lean/UniversalKernel.olean",
              LEAN_DIR / ".lake/build/lib/lean/OperationalSpace.olean",
              LEAN_DIR / ".lake/build/lib/lean/QuantumOperatorLayer.olean",
              LEAN_DIR / ".lake/build/lib/lean/ObservationalChannels.olean")
    missing = [str(path.relative_to(LEAN_DIR)) for path in wanted if not path.is_file()]
    if missing:
        raise AssertionError(
            "this checkout has no built Lake libraries (" + ", ".join(missing) + " not found), so `lake env lean` "
            "would clone Mathlib into it. Give the worktree the main checkout's `.lake` first, as copies, not by a "
            "Lake build in a linked worktree (GATE.md, section 3.8), then run this check alone."
        )


def _run_lean_snippet(source: str) -> subprocess.CompletedProcess[str]:
    _require_built_libraries()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(LEAN_DIR), delete=False, encoding="utf-8") as tmp:
        tmp.write(source)
        tmp_path = Path(tmp.name)
    try:
        return subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            timeout=240,
        )
    finally:
        tmp_path.unlink(missing_ok=True)


def _broadcast_split_snippets() -> tuple[str, str]:
    """Copy the live `broadcastSplitP` and the proof of `broadcastSplitP_psd` onto `tamperedSplitP`:
    one snippet unperturbed, one with the off-diagonal doubled so that the matrix is not PSD."""
    src = QOL_PURE_MARGINAL_FILE.read_text(encoding="utf-8")
    d0 = src.index("noncomputable def broadcastSplitP :")
    d1 = src.index("/--", d0)
    t0 = src.index("theorem broadcastSplitP_psd :")
    t1 = src.index("theorem broadcastSplitQ_psd :")
    block = (src[d0:d1].rstrip() + "\n\n" + src[t0:t1].rstrip() + "\n").replace("broadcastSplitP", "tamperedSplitP")
    def_entry = "(-1 / 4 : ℂ); (-1 / 4 : ℂ)"
    proof_entry = "((-1 / 4 : ℝ) : ℂ)"
    _require(block.count(def_entry) == 1, "broadcastSplitP's off-diagonal entries not found")
    _require(block.count(proof_entry) == 2, "broadcastSplitP_psd's off-diagonal facts not found")
    broken_block = block.replace(def_entry, "(-1 / 2 : ℂ); (-1 / 2 : ℂ)").replace(
        proof_entry, "((-1 / 2 : ℝ) : ℂ)")
    head = (
        "import QuantumOperatorLayer.PureMarginalFactorization\n\n"
        "open QuantumOperatorLayer\n\n"
        "namespace OperationalSpace.Quantum\n\n"
    )
    tail = "\nend OperationalSpace.Quantum\n"
    return head + block + tail, head + broken_block + tail


class UniversalKernelTamperTests(unittest.TestCase):
    def test_l0_viability_excludes_world_and_witnesses(self) -> None:
        text = VIABILITY_FILE.read_text(encoding="utf-8")
        self.assertNotIn("import Becoming.World", text)
        self.assertNotIn("import Becoming.Witnesses", text)
        self.assertIn("singleProcess", text)
        self.assertIn("ScaleTube", text)

    def test_universal_base_and_laws_downward_inverted(self) -> None:
        for path in (UK_BASE_FILE, UK_LAWS_FILE, OS_BASE_FILE, OS_CLASSICALITY_FILE):
            text = path.read_text(encoding="utf-8")
            for forbidden_imp in (
                "import Becoming.MasterSpine",
                "import Becoming.SeamLoop",
                "import ObservationalFidelity",
                "import ObservationalChannels",
                "import ProbabilityCore",
                "import RealDynamics",
                "import AlignmentReals",
                "import QuantumOperatorLayer",
            ):
                self.assertNotIn(forbidden_imp, text, f"{path.name} must not {forbidden_imp}")

    def test_operational_space_base_and_classical_l2_isolation(self) -> None:
        for path in (OS_BASE_FILE, OC_CLASSICAL_L2_FILE):
            text = path.read_text(encoding="utf-8")
            import_lines = [
                line.strip()
                for line in text.splitlines()
                if line.lstrip().startswith("import ")
            ]
            for line in import_lines:
                for forbidden_prefix in ("import QuantumOperatorLayer", "import UniversalKernel"):
                    self.assertFalse(
                        line.startswith(forbidden_prefix),
                        f"{path.name} must not have `{forbidden_prefix}` (found `{line}`)",
                    )

    def test_downward_rule9_constant_dependencies(self) -> None:
        snippet = """import Lean
import UniversalKernel

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let checks : List (Name × Name) := [
    (`UniversalKernel.dpi_comp, `Becoming.Viability.dpi_scale_comp),
    (`UniversalKernel.ContractiveTube.toViabilityInvariant, `Becoming.Viability.ScaleTube.toViabilityInvariant),
    (`Becoming.SeamLoop.agree_refutes_factorizing_cert, `Becoming.agree_refutes_factorizing_cert),
    (`UniversalKernel.l3_commutant_drain_viability_split, `Becoming.agree_refutes_factorizing_cert),
    (`UniversalKernel.l3_commutant_drain_viability_split, `QuantumOperatorLayer.commutant_drain_blind_to_local),
    (`UniversalKernel.l3_commutant_widening_heals, `Becoming.widening_heals_iff),
    (`UniversalKernel.l3_commutant_widening_heals, `Becoming.widening_heals_pair_breaks_agree),
    (`UniversalKernel.l2_kernel_tv_dpi_via_operational_space, `ProbabilityCore.ClassicalRecovery.l2_kernel_tv_dpi_via_baseSeminorm),
    (`UniversalKernel.l2_kernel_tv_dpi_from_quantum, `UniversalKernel.l2_kernel_tv_dpi_via_operational_space),
    (`UniversalKernel.l3_kraus_obeys_dpi, `OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm),
    (`UniversalKernel.l3_no_universal_quantum_cloning, `OperationalSpace.Models.QuantumL3.l3_no_cloning_zeroQubit_plusState),
    (`OperationalSpace.Models.QuantumL3.l3_no_cloning_zeroQubit_plusState, `OperationalSpace.no_cloning_of_product_dist_expansion),
    (`UniversalKernel.l3_separable_bell_local, `UniversalKernel.universalBellLocality_of_chshBounded),
    (`UniversalKernel.l3_separable_bell_local, `OperationalSpace.Models.QuantumL3.l3_chsh_separable_vs_entangled),
    (`UniversalKernel.l3_pauliZ_not_nondisturbing, `UniversalKernel.instrumentNonDisturbing_of_projectiveNonDisturbing),
    (`UniversalKernel.l3_pauliZ_not_nondisturbing, `OperationalSpace.Models.QuantumL3.l3_pauliZ_instrument_disturbs),
    (`UniversalKernel.l3_mixDensity_contractive, `OperationalSpace.baseDist_mixState_le),
    (`OperationalSpace.metaethical_firewall_universal, `Becoming.dynamicsLaw_cannot_entail_unrestricted),
    (`UniversalKernel.l3_pauli_not_joint_povm_compatible, `QuantumOperatorLayer.pauli_xz_no_joint_povm),
    (`UniversalKernel.l3_full_quantum_violates_bell_local, `QuantumOperatorLayer.bell_chsh_eq_two_sqrt_two),
    (`UniversalKernel.jointPOVMCompatiblePair_iff_jointEffectCompatible, `OperationalSpace.Models.QuantumL3.jointEffectCompatible_iff_psd_table),
    (`UniversalKernel.universalBellLocality_of_chshBounded, `OperationalSpace.Models.QuantumL3.chshBounded_involutions)
  ]
  for (caller, callee) in checks do
    let some info := env.find? caller
      | throwError "missing caller {caller}"
    let used := info.getUsedConstantsAsSet
    unless used.contains callee do
      throwError "Rule 9 violation: {caller} does not directly reference {callee}"
  let some compatInfo := env.find? `UniversalKernel.l2_kernel_tv_dpi_from_quantum
    | throwError "missing caller UniversalKernel.l2_kernel_tv_dpi_from_quantum"
  let compatUsed := compatInfo.getUsedConstantsAsSet
  if compatUsed.contains `QuantumOperatorLayer.kernelToKraus_applyDensity_diag then
    throwError "Wave 1 regression: l2_kernel_tv_dpi_from_quantum still calls QuantumOperatorLayer.kernelToKraus_applyDensity_diag"
  IO.println "RULE9_DEPENDENCIES_OK"
"""
        res = _run_lean_snippet(snippet)
        _require(res.returncode == 0, f"Lean snippet failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("RULE9_DEPENDENCIES_OK", res.stdout)

    def test_tamper_noncontractive_alpha_one_rejected(self) -> None:
        tamper = """import UniversalKernel

def badTube : UniversalKernel.ContractiveTube Bool where
  metric := UniversalKernel.discreteDistinguishability Bool
  step := fun b => !b
  ref := fun _ => true
  viable := fun b => b = true
  α := 1
  ε := 0
  radius := 0
  hAlphaNonneg := le_rfl
  hAlphaLtOne := by norm_num
  hEpsNonneg := le_rfl
  hRadiusClosed := by norm_num
  hStepContract := fun _ => by norm_num
  hTubeSound := fun _ _ => rfl
"""
        res = _run_lean_snippet(tamper)
        self.assertNotEqual(res.returncode, 0, "Expected α = 1 ContractiveTube tamper to fail")

    def test_tamper_agree_refutes_without_respects_rejected(self) -> None:
        tamper = """import Becoming.Frame

theorem bad_refute {U : Type} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) :
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) := by
  exact (Becoming.agree_refutes_factorizing_cert hAgree hYes hNo cert (fun _ _ _ h => h)).2.2
"""
        res = _run_lean_snippet(tamper)
        self.assertNotEqual(res.returncode, 0, "Expected omitted Respects tamper to fail")

    def test_tamper_broadcast_split_non_psd_rejected(self) -> None:
        """The live proof of `broadcastSplitP_psd` (OperationalSpace.PureMarginalFactorization), copied
        onto `tamperedSplitP`, compiles on an unperturbed copy and is rejected once the off-diagonal is
        doubled (`-1/4` to `-1/2`: determinant `5/64 - 1/4 < 0`, so not PSD). Retargeted on
        30 November 2026 (row NPF) from the retired `cloneSplitQ` witness."""
        snippet, broken = _broadcast_split_snippets()
        ok = _run_lean_snippet(snippet)
        self.assertEqual(ok.returncode, 0, f"Unperturbed broadcast split copy failed:\n{ok.stdout}\n{ok.stderr}")
        res = _run_lean_snippet(broken)
        self.assertNotEqual(res.returncode, 0, "Expected the non-PSD broadcast split tamper to fail")
        out = (res.stdout + res.stderr).lower()
        self.assertNotIn("unknown identifier", out, f"Tamper failed for the wrong reason:\n{res.stdout}")
        self.assertNotIn("unknown constant", out, f"Tamper failed for the wrong reason:\n{res.stdout}")


if __name__ == "__main__":
    unittest.main()
