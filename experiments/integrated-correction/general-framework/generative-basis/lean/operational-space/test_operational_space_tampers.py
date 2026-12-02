#!/usr/bin/env python3
"""Core Kernel II (`OperationalSpace`) semantic tamper, hygiene & Board Rule 9 test suite.

AI-written (Wave 1, Core Kernel II, 28 November 2026) under `-O`-safe `unittest` (zero bare
`assert` statements, zero hardcoded user home paths). Verifies:

1. **Import Isolation & Source Hygiene (`TestOperationalSpaceImportIsolationAndHygiene`):**
   - `OperationalSpace.Base` and `OperationalSpace.Classicality` (both direct imports and full
     transitive import closures) NEVER import `QuantumOperatorLayer` or `UniversalKernel`.
   - Zero hardcoded user home paths, `module_checker.strict_scan` compliance, zero forbidden
     tokens (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`,
     `debug.skipKernelTC`, `private`, `lemma`, `class`, `opaque`, unnamed `instance`), and zero
     `MARKET_WORDS` in declaration names across all present `OperationalSpace` modules.
2. **Semantic Negative Tampers (`TestOperationalSpaceNegativeTampers`):**
   Each check verifies a compiling positive baseline alongside Lean kernel rejection of the
   falsified statement / dropped hypothesis:
   - (1) Non-separated cone (`nonSeparatedCounterexample.IsSeparated` rejected; mutating
     `¬ B.IsSeparated` in `Base.lean` rejected).
   - (2) `α = 1` contractive tube (`ContractiveTube` rejected at both `(α = 1, ε = 1)` and
     `(α = 1, ε = 0)`, while `(α = 1/2, ε = 1, radius = 2)` certifies `Becoming.Viability.Kernel`).
   - (3) `γ₁ * γ₂ > 1` small-gain violation (`escapeComp₁, escapeComp₂` at `γ₁ = 2, γ₂ = 1`
     rejected by `quadratic_small_gain_certifies_kernel` and cannot inhabit `Viability.Kernel`;
     dropping `γ₁ * γ₂ ≤ 1` in `WillemsDissipative.lean` rejected).
   - (4) Non-positive channel DPI failure (unit-preserving non-positive map on `ℝ × ℝ` orthant
     strictly expands `baseDist` from `1` to `3`, cannot instantiate `OperationalChannel`, and
     dropping `maps_pos` in `Base.lean` breaks `OperationalChannel.baseNorm_dpi`).
   - (5) Off-Gibbs `q` strict Donsker–Varadhan gap (`q = π` on uniform `Bool` with indicator
     loss has strict gap `dvObjective < riskSensitiveValue`; claiming equality fails, and
     reversing `<` in `interpolation_strict_witness` in `DonskerVaradhan.lean` fails).
   - (6–9) Self-commutation cannot supply cross-commutation. Repeating one faithful mixture
     produces a broadcastable pair and defeats the two-mixture obstruction. Each faithful
     mixture has rank two. Mixed-state Barnum necessity (`commute_of_broadcastable`, checked in
     `test_mixed_state_barnum_necessity_requires_both_marginals`) requires all four marginal
     identities and fails if a left marginal of `σ` is dropped.
3. **Board Rule 9 `getUsedConstantsAsSet` Verification (`TestOperationalSpaceRule9Joins`):**
   - `l2_kernel_tv_dpi_via_baseNorm` calls `OperationalSpace.OperationalChannel.baseDist_dpi`.
   - `l3_kraus_traceDist_dpi_via_baseNorm` calls `OperationalSpace.OperationalChannel.baseDist_dpi`.
   - `l3_no_universal_broadcasting_via_operational_dpi` calls
     `OperationalSpace.no_broadcasting_of_dist_expansion`.
   - The Willems laws call the kernel's dissipative laws (`Becoming.Kernel.DissipativeOpen`):
     `RelDissipative.storage_step_le_of_nonpos_supply` calls `DiscreteDissipative.storage_step_le`,
     `RelDissipative.storage_nonincreasing_of_nonpos_supply` calls `neutral_pair_invariant`,
     `RelDissipative.storage_trace_le_of_nonpos_supply` calls `DiscreteDissipative.storage_trace_le`,
     `CyclicNetwork.totalStorage_step_dissipative` calls `Network.pooled_le`, and
     `CyclicNetwork.totalStorage_step_le` calls `RelDissipative.storage_step_le_of_nonpos_supply`.
"""
from __future__ import annotations

import os
from pathlib import Path
import re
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
import check_operational_space as cos  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"TAMPER CHECK FAILURE: {msg}")


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    """Resolve pinned Lean 4.30 binary and prebuilt Mathlib `.olean` directories."""
    command, _, _ = core.resolve_lean(HERE, cos.TOOLCHAIN, cos.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(cos.MATHLIB_REVISION, cos.TOOLCHAIN)
    return command, mpaths


def run_lean(
    command: list[str],
    mpaths: list[Path],
    args: list[str],
    extra_lean_paths: list[Path] | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run Lean with `LEAN_PATH` containing `extra_lean_paths`, workspace `.olean`s, and Mathlib."""
    env = os.environ.copy()
    paths = (
        [str(p) for p in (extra_lean_paths or [])]
        + [str(OLEAN_ROOT)]
        + [str(p) for p in mpaths]
    )
    env["LEAN_PATH"] = ":".join(paths)
    return subprocess.run(
        [*command, *args],
        capture_output=True,
        text=True,
        env=env,
        timeout=TIMEOUT,
    )


class TestOperationalSpaceImportIsolationAndHygiene(unittest.TestCase):
    """Static import isolation and declaration hygiene across `OperationalSpace` modules."""

    def test_base_and_classicality_never_import_quantum_or_universal_kernel(self) -> None:
        index = cos.module_index(require_all_operational=False)
        cos.check_foundation_isolation(index)

        for mod in ("OperationalSpace.Base", "OperationalSpace.Classicality"):
            self.assertIn(mod, index, f"Missing module {mod}")
            src_bytes = index[mod][0].read_bytes()
            direct = cos.imports_of_bytes(src_bytes)
            transitive = cos.closure(index, mod)
            for dep in set(direct) | set(transitive):
                self.assertFalse(
                    dep == "QuantumOperatorLayer" or dep.startswith("QuantumOperatorLayer."),
                    f"Foundation module {mod} must not import {dep}",
                )
                self.assertFalse(
                    dep == "UniversalKernel" or dep.startswith("UniversalKernel."),
                    f"Foundation module {mod} must not import {dep}",
                )

    def test_existing_modules_pass_strict_scan_and_hygiene(self) -> None:
        index = cos.module_index(require_all_operational=False)
        core_five = [
            "OperationalSpace.Base",
            "OperationalSpace.Classicality",
            "OperationalSpace.DonskerVaradhan",
            "OperationalSpace.WillemsDissipative",
            "OperationalSpace.PureMarginalFactorization",
        ]
        for mod in core_five:
            self.assertIn(mod, index, f"Missing core OperationalSpace module {mod}")
            decls = cos.scan_operational_module(mod, index[mod][0].read_bytes(), allow_empty=False)
            self.assertGreater(len(decls), 0, f"{mod} must declare public items")

        for mod in cos.OPERATIONAL_MODULES:
            if mod in index and index[mod][0].is_file():
                cos.scan_operational_module(
                    mod,
                    index[mod][0].read_bytes(),
                    allow_empty=(mod == cos.TARGET),
                )


class TestOperationalSpaceNegativeTampers(unittest.TestCase):
    """Positive controls and semantic tampers across the four operational laws."""

    command: list[str]
    mpaths: list[Path]

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()
        cls.base_path = HERE / "OperationalSpace" / "Base.lean"
        cls.dv_path = HERE / "OperationalSpace" / "DonskerVaradhan.lean"
        cls.willems_path = HERE / "OperationalSpace" / "WillemsDissipative.lean"
        cls.base_source = cls.base_path.read_text(encoding="utf-8")
        cls.dv_source = cls.dv_path.read_text(encoding="utf-8")
        cls.willems_source = cls.willems_path.read_text(encoding="utf-8")

    def _run_snippet(self, filename: str, source: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="opspace-tamper-") as td:
            fpath = Path(td) / filename
            fpath.write_text(source, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(fpath)], extra_lean_paths=[Path(td)])

    def _assert_compiles_cleanly(self, filename: str, source: str, label: str) -> None:
        res = self._run_snippet(filename, source)
        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"{label} positive baseline failed:\n{combined}")
        self.assertIsNone(
            re.search(r"\b(?:error|warning):", combined),
            f"{label} positive baseline emitted diagnostics:\n{combined}",
        )

    def _assert_rejected(self, filename: str, source: str, label: str) -> None:
        res = self._run_snippet(filename, source)
        combined = res.stdout + res.stderr
        self.assertNotEqual(res.returncode, 0, f"{label} negative tamper unexpectedly compiled")
        self.assertIn("error:", combined, f"{label} failed without Lean error:\n{combined}")

    def _check_broadcast_tamper(self, source: str, premise: str, replacement: str) -> None:
        """Require clean control and localize every negative diagnostic to the final application."""
        self._assert_compiles_cleanly("Broadcast.lean", source, premise)
        self.assertEqual(source.count(premise), 1)
        changed = source.replace(premise, replacement)
        application = len(changed.splitlines())
        res = self._run_snippet("Broadcast.lean", changed)
        log = res.stdout + res.stderr
        self.assertNotEqual(res.returncode, 0, log)
        diagnostics = re.findall(r"Broadcast\.lean:(\d+):\d+: (error|warning):", log)
        self.assertTrue(diagnostics, log)
        self.assertEqual(set(diagnostics), {(str(application), "error")}, log)

    def test_commuting_pair_needs_cross_commutation(self) -> None:
        source = """import OperationalSpace.CommutingBroadcast
open OperationalSpace.Quantum QuantumOperatorLayer
example {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : DensityState n)
    (h : Commute ρ.mat σ.mat) :
    ∃ Φ : KrausChannel (Fin (Fintype.card n)) n (n × n),
      (partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
       partialTraceLeftDensity (Φ.applyDensity ρ) = ρ) ∧
      (partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
       partialTraceLeftDensity (Φ.applyDensity σ) = σ) :=
  commuting_density_broadcastable ρ σ h
"""
        self._check_broadcast_tamper(source, "Commute ρ.mat σ.mat", "Commute ρ.mat ρ.mat")

    def test_mixed_state_barnum_necessity_requires_both_marginals(self) -> None:
        source = """import OperationalSpace.CommutingBroadcast
open OperationalSpace.Quantum QuantumOperatorLayer
example {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (Φ : KrausChannel ι n (n × n))
    (hρR : partialTraceRightDensity (Φ.applyDensity ρ) = ρ)
    (hρL : partialTraceLeftDensity (Φ.applyDensity ρ) = ρ)
    (hσR : partialTraceRightDensity (Φ.applyDensity σ) = σ)
    (hσL : partialTraceLeftDensity (Φ.applyDensity σ) = σ) :
    Commute ρ.mat σ.mat :=
  commute_of_broadcastable ρ σ Φ hρR hρL hσR hσL
"""
        self._check_broadcast_tamper(
            source,
            "(hσL : partialTraceLeftDensity (Φ.applyDensity σ) = σ)",
            "(hσL : partialTraceRightDensity (Φ.applyDensity σ) = σ)",
        )

    def test_repeated_faithful_mixture_is_broadcastable(self) -> None:
        source = """import OperationalSpace.CommutingBroadcast
open OperationalSpace.Quantum QuantumOperatorLayer
example {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    ∃ Φ : KrausChannel (Fin (Fintype.card n)) n (n × n),
      partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
      partialTraceLeftDensity (Φ.applyDensity ρ) = ρ := by
  obtain ⟨Φ, h, _⟩ := commuting_density_broadcastable ρ ρ (Commute.refl _)
  exact ⟨Φ, h⟩
example {ι : Type*} [Fintype ι] (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    let ρ := thirdMixture zeroQubit plusState
    let σ := thirdMixture plusState zeroQubit
    ¬ (partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
       partialTraceLeftDensity (Φ.applyDensity ρ) = ρ ∧
       partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
       partialTraceLeftDensity (Φ.applyDensity σ) = σ) :=
  l3_no_faithful_qubit_pair_broadcasting Φ
"""
        self._check_broadcast_tamper(
            source, "let σ := thirdMixture plusState zeroQubit",
            "let σ := thirdMixture zeroQubit plusState",
        )

    def test_faithful_mixtures_have_full_qubit_rank(self) -> None:
        source = """import OperationalSpace.PureMarginalFactorization
open OperationalSpace.Quantum QuantumOperatorLayer
example : ¬ Commute (thirdMixture zeroQubit plusState).mat
    (thirdMixture plusState zeroQubit).mat := thirdMixture_qubit_noncommuting
example : (thirdMixture zeroQubit plusState).mat.rank = 2 ∧
    (thirdMixture plusState zeroQubit).mat.rank = 2 :=
  thirdMixture_qubit_full_rank
"""
        self._check_broadcast_tamper(
            source, "(thirdMixture plusState zeroQubit).mat.rank = 2",
            "(thirdMixture plusState zeroQubit).mat.rank = 1",
        )

    def test_tamper_1_non_separated_cone_fails(self) -> None:
        pos_src = (
            "import OperationalSpace.Base\n"
            "theorem pos_non_sep :\n"
            "    ¬ OperationalSpace.nonSeparatedCounterexample.IsSeparated := by\n"
            "  intro hSep\n"
            "  have hnorm : OperationalSpace.nonSeparatedCounterexample.baseNorm (1, 0) = 0 := by\n"
            "    have h0 := OperationalSpace.nonSeparatedCounterexample.baseNorm_nonneg (1, 0)\n"
            "    by_contra hne\n"
            "    have hpos : 0 < OperationalSpace.nonSeparatedCounterexample.baseNorm (1, 0) :=\n"
            "      lt_of_le_of_ne h0 (Ne.symm hne)\n"
            "    let eps : ℝ := OperationalSpace.nonSeparatedCounterexample.baseNorm (1, 0) / 4\n"
            "    have heps : 0 < eps := by dsimp [eps]; linarith\n"
            "    have hle := OperationalSpace.nonSeparatedCounterexample.baseNorm_le_of_split\n"
            "      (x := ((1 : ℝ), (0 : ℝ))) (p := (1, eps)) (q := (0, eps))\n"
            "      (Or.inr heps) (Or.inr heps) (by ext <;> simp)\n"
            "    change OperationalSpace.nonSeparatedCounterexample.baseNorm (1, 0) ≤ eps + eps at hle\n"
            "    dsimp [eps] at hle\n"
            "    linarith\n"
            "  have hzero := hSep (1, 0) hnorm\n"
            "  have h10 : (1 : ℝ) = 0 := congrArg Prod.fst hzero\n"
            "  norm_num at h10\n"
        )
        self._assert_compiles_cleanly("PosNonSep.lean", pos_src, "Non-separated cone")

        neg_src = (
            "import OperationalSpace.Base\n"
            "theorem neg_claim_separated :\n"
            "    OperationalSpace.nonSeparatedCounterexample.IsSeparated := by\n"
            "  intro x hx\n"
            "  exact Prod.ext (by linarith [OperationalSpace.nonSeparatedCounterexample.abs_unit_le_baseNorm x])\n"
            "    (by linarith [OperationalSpace.nonSeparatedCounterexample.abs_unit_le_baseNorm x])\n"
        )
        self._assert_rejected("NegNonSep.lean", neg_src, "Claiming nonSeparatedCounterexample is separated")

        old = "(∀ v : ℝ × ℝ, B.Pos v → v ≠ 0 → 0 < B.unit v) ∧ ¬ B.IsSeparated := by"
        new = "(∀ v : ℝ × ℝ, B.Pos v → v ≠ 0 → 0 < B.unit v) ∧ B.IsSeparated := by"
        self.assertEqual(self.base_source.count(old), 1)
        self._assert_rejected(
            "BaseMutNonSep.lean",
            self.base_source.replace(old, new, 1),
            "Mutating ¬ B.IsSeparated -> B.IsSeparated in Base.lean",
        )

    def test_tamper_2_contractive_tube_alpha_eq_one_fails(self) -> None:
        tube_prefix = (
            "import OperationalSpace.Base\n"
            "noncomputable def absDist : OperationalSpace.Distinguishability ℝ where\n"
            "  dist x y := |x - y|\n"
            "  dist_nonneg _ _ := abs_nonneg _\n"
            "  dist_self x := by simp\n"
            "  dist_symm x y := abs_sub_comm x y\n"
            "  dist_triangle x y z := abs_sub_le x y z\n\n"
        )
        pos_src = tube_prefix + (
            "noncomputable def validTube : OperationalSpace.ContractiveTube ℝ where\n"
            "  metric := absDist\n"
            "  step x := (1 / 2 : ℝ) * x + 1\n"
            "  ref _ := 0\n"
            "  viable x := |x| ≤ 2\n"
            "  α := 1 / 2\n"
            "  ε := 1\n"
            "  radius := 2\n"
            "  hAlphaNonneg := by norm_num\n"
            "  hAlphaLtOne := by norm_num\n"
            "  hEpsNonneg := by norm_num\n"
            "  hRadiusClosed := by norm_num\n"
            "  hStepContract := fun x => by\n"
            "    simp only [absDist, sub_zero]\n"
            "    calc |(1 / 2 : ℝ) * x + 1| ≤ |(1 / 2 : ℝ) * x| + |1| := abs_add_le _ _\n"
            "      _ = (1 / 2 : ℝ) * |x| + 1 := by rw [abs_mul, abs_of_pos (by norm_num), abs_one]\n"
            "  hTubeSound := fun x hx => by simpa [absDist] using hx\n\n"
            "theorem validTube_kernel : Becoming.Viability.Kernel (OperationalSpace.detProcess validTube.step)\n"
            "    validTube.viable 0 :=\n"
            "  validTube.certifies_kernel (by simp [OperationalSpace.ContractiveTube.tubeSet, validTube, absDist])\n"
        )
        self._assert_compiles_cleanly("PosContractiveTube.lean", pos_src, "ContractiveTube α = 1/2")

        neg_alpha1_eps1 = tube_prefix + (
            "noncomputable def badTubeEps1 : OperationalSpace.ContractiveTube ℝ where\n"
            "  metric := absDist\n"
            "  step x := (1 : ℝ) * x + 1\n"
            "  ref _ := 0\n"
            "  viable x := |x| ≤ 2\n"
            "  α := 1\n"
            "  ε := 1\n"
            "  radius := 2\n"
            "  hAlphaNonneg := by norm_num\n"
            "  hAlphaLtOne := by norm_num\n"
            "  hEpsNonneg := by norm_num\n"
            "  hRadiusClosed := by norm_num\n"
            "  hStepContract := fun x => by\n"
            "    simp only [absDist, sub_zero, one_mul]\n"
            "    simpa using abs_add_le x 1\n"
            "  hTubeSound := fun x hx => by simpa [absDist] using hx\n"
        )
        self._assert_rejected(
            "NegContractiveTubeAlpha1Eps1.lean",
            neg_alpha1_eps1,
            "ContractiveTube with α = 1, ε = 1",
        )

        neg_alpha1_eps0 = tube_prefix + (
            "noncomputable def badTubeEps0 : OperationalSpace.ContractiveTube ℝ where\n"
            "  metric := absDist\n"
            "  step x := x\n"
            "  ref _ := 0\n"
            "  viable x := |x| ≤ 2\n"
            "  α := 1\n"
            "  ε := 0\n"
            "  radius := 2\n"
            "  hAlphaNonneg := by norm_num\n"
            "  hAlphaLtOne := by norm_num\n"
            "  hEpsNonneg := by norm_num\n"
            "  hRadiusClosed := by norm_num\n"
            "  hStepContract := fun x => by simp [absDist]\n"
            "  hTubeSound := fun x hx => by simpa [absDist] using hx\n"
        )
        self._assert_rejected(
            "NegContractiveTubeAlpha1Eps0.lean",
            neg_alpha1_eps0,
            "ContractiveTube with α = 1, ε = 0 (strict α < 1 wall)",
        )

    def test_tamper_3_small_gain_product_gt_one_fails(self) -> None:
        pos_src = (
            "import OperationalSpace.WillemsDissipative\n"
            "open OperationalSpace.Willems\n"
            "theorem pos_small_gain_stable :\n"
            "    Becoming.Viability.Kernel (crossFeedbackProcess stableComp₁ stableComp₂)\n"
            "      (fun x => smallGainStorage stableComp₁ stableComp₂ (1 / 2) 1 x ≤ 10) (1, 0) :=\n"
            "  quadratic_small_gain_certifies_kernel stableComp₁ stableComp₂ (1 / 2) 1 10\n"
            "    (by norm_num) (by norm_num) (by norm_num)\n"
            "    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ h => h)\n"
            "    (by change (1 : ℝ) ^ 2 + (1 + (1 / 2) ^ 2) / (1 + 1 ^ 2) * (0 : ℝ) ^ 2 ≤ 10; norm_num)\n"
        )
        self._assert_compiles_cleanly("PosSmallGain.lean", pos_src, "Small-gain γ₁ = 1/2, γ₂ = 1")

        neg_prod_gt_one = (
            "import OperationalSpace.WillemsDissipative\n"
            "open OperationalSpace.Willems\n"
            "theorem neg_small_gain_escape :\n"
            "    Becoming.Viability.Kernel (crossFeedbackProcess escapeComp₁ escapeComp₂)\n"
            "      (fun x => smallGainStorage escapeComp₁ escapeComp₂ 2 1 x ≤ 10) (1, 0) :=\n"
            "  quadratic_small_gain_certifies_kernel escapeComp₁ escapeComp₂ 2 1 10\n"
            "    (by norm_num) (by norm_num) (by norm_num)\n"
            "    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ h => h)\n"
            "    (by change (1 : ℝ) ^ 2 + (1 + (2 : ℝ) ^ 2) / (1 + 1 ^ 2) * (0 : ℝ) ^ 2 ≤ 10; norm_num)\n"
        )
        self._assert_rejected(
            "NegSmallGainGtOne.lean",
            neg_prod_gt_one,
            "Small-gain theorem applied to γ₁ = 2, γ₂ = 1 (γ₁*γ₂ = 2 > 1)",
        )

        old = "(hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1) :"
        new = "(hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (_hProd : True) :"
        self.assertEqual(self.willems_source.count(old), 1)
        self._assert_rejected(
            "WillemsMutDropProd.lean",
            self.willems_source.replace(old, new, 1),
            "Dropping γ₁ * γ₂ ≤ 1 from quadratic_small_gain_supply_le_zero",
        )

    def test_tamper_4_non_positive_channel_dpi_fails(self) -> None:
        orthant_prefix = (
            "import OperationalSpace.Base\n"
            "def orthantSpace : OperationalSpace.BaseNormSpace (ℝ × ℝ) where\n"
            "  Pos v := 0 ≤ v.1 ∧ 0 ≤ v.2\n"
            "  pos_zero := ⟨le_rfl, le_rfl⟩\n"
            "  pos_add hx hy := ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩\n"
            "  pos_smul hc hx := ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩\n"
            "  generating v :=\n"
            "    ⟨(max v.1 0, max v.2 0), (max (-v.1) 0, max (-v.2) 0),\n"
            "      ⟨le_max_right _ _, le_max_right _ _⟩,\n"
            "      ⟨le_max_right _ _, le_max_right _ _⟩,\n"
            "      by\n"
            "        ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub]\n"
            "        · rcases le_total 0 v.1 with h | h\n"
            "          · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]\n"
            "          · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]\n"
            "        · rcases le_total 0 v.2 with h | h\n"
            "          · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]\n"
            "          · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]⟩\n"
            "  unit := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ\n"
            "  unit_nonneg hx := add_nonneg hx.1 hx.2\n\n"
            "theorem orthant_baseNorm_eq (v : ℝ × ℝ) : orthantSpace.baseNorm v = |v.1| + |v.2| := by\n"
            "  apply le_antisymm\n"
            "  · have hp : orthantSpace.Pos (max v.1 0, max v.2 0) := ⟨le_max_right _ _, le_max_right _ _⟩\n"
            "    have hq : orthantSpace.Pos (max (-v.1) 0, max (-v.2) 0) := ⟨le_max_right _ _, le_max_right _ _⟩\n"
            "    have hEq : v = (max v.1 0, max v.2 0) - (max (-v.1) 0, max (-v.2) 0) := by\n"
            "      ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub]\n"
            "      · rcases le_total 0 v.1 with h | h\n"
            "        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]\n"
            "        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]\n"
            "      · rcases le_total 0 v.2 with h | h\n"
            "        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]\n"
            "        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]\n"
            "    have hle := orthantSpace.baseNorm_le_of_split hp hq hEq\n"
            "    have h1 : max v.1 0 + max (-v.1) 0 = |v.1| := by\n"
            "      rcases le_total 0 v.1 with h | h\n"
            "      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]\n"
            "      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]\n"
            "    have h2 : max v.2 0 + max (-v.2) 0 = |v.2| := by\n"
            "      rcases le_total 0 v.2 with h | h\n"
            "      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]\n"
            "      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]\n"
            "    change orthantSpace.baseNorm v ≤ (max v.1 0 + max v.2 0) + (max (-v.1) 0 + max (-v.2) 0) at hle\n"
            "    linarith\n"
            "  · refine orthantSpace.le_baseNorm fun p q hp hq hEq => ?_\n"
            "    have h1 : v.1 = p.1 - q.1 := congrArg Prod.fst hEq\n"
            "    have h2 : v.2 = p.2 - q.2 := congrArg Prod.snd hEq\n"
            "    have habs1 : |v.1| ≤ p.1 + q.1 := by\n"
            "      rw [h1]\n"
            "      exact (abs_sub p.1 q.1).trans (by rw [abs_of_nonneg hp.1, abs_of_nonneg hq.1])\n"
            "    have habs2 : |v.2| ≤ p.2 + q.2 := by\n"
            "      rw [h2]\n"
            "      exact (abs_sub p.2 q.2).trans (by rw [abs_of_nonneg hp.2, abs_of_nonneg hq.2])\n"
            "    change |v.1| + |v.2| ≤ (p.1 + p.2) + (q.1 + q.2)\n"
            "    linarith\n\n"
            "def nonPosUnitMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where\n"
            "  toFun v := (2 * v.1 - v.2, -v.1 + 2 * v.2)\n"
            "  map_add' x y := by ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring\n"
            "  map_smul' c x := by ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring\n\n"
        )
        pos_counterexample = orthant_prefix + (
            "theorem nonPosUnitMap_strictly_expands_baseDist :\n"
            "    (∀ v, orthantSpace.unit (nonPosUnitMap v) = orthantSpace.unit v) ∧\n"
            "    orthantSpace.baseDist (1, 0) (0, 1) <\n"
            "      orthantSpace.baseDist (nonPosUnitMap (1, 0)) (nonPosUnitMap (0, 1)) := by\n"
            "  refine ⟨fun v => by change (2 * v.1 - v.2) + (-v.1 + 2 * v.2) = v.1 + v.2; ring, ?_⟩\n"
            "  unfold OperationalSpace.BaseNormSpace.baseDist\n"
            "  rw [orthant_baseNorm_eq, orthant_baseNorm_eq]\n"
            "  norm_num [nonPosUnitMap]\n"
        )
        self._assert_compiles_cleanly(
            "PosNonPosDPIBreak.lean",
            pos_counterexample,
            "Unit-preserving non-positive map strictly expands baseDist (1 < 3)",
        )

        neg_dpi_claim = orthant_prefix + (
            "theorem neg_nonPos_dpi :\n"
            "    orthantSpace.baseDist (nonPosUnitMap (1, 0)) (nonPosUnitMap (0, 1)) ≤\n"
            "      orthantSpace.baseDist (1, 0) (0, 1) := by\n"
            "  unfold OperationalSpace.BaseNormSpace.baseDist\n"
            "  rw [orthant_baseNorm_eq, orthant_baseNorm_eq]\n"
            "  norm_num [nonPosUnitMap]\n"
        )
        self._assert_rejected(
            "NegNonPosDPI.lean",
            neg_dpi_claim,
            "Claiming DPI for unit-preserving non-positive map",
        )

        old = "  maps_pos : ∀ {x : V₁}, B₁.Pos x → B₂.Pos (map x)"
        new = "  maps_pos : True"
        self.assertEqual(self.base_source.count(old), 1)
        self._assert_rejected(
            "BaseMutDropMapsPos.lean",
            self.base_source.replace(old, new, 1),
            "Dropping maps_pos from OperationalChannel in Base.lean",
        )

    def test_tamper_5_off_gibbs_strict_dv_gap_fails(self) -> None:
        dv_prefix = (
            "import OperationalSpace.DonskerVaradhan\n"
            "open OperationalSpace.DonskerVaradhan\n"
            "def boolSet : Finset Bool := Finset.univ\n"
            "noncomputable def unifPrior : Bool → ℝ := fun _ => (1 / 2 : ℝ)\n"
            "noncomputable def indLoss : Bool → ℝ := fun b => if b then 1 else 0\n\n"
        )
        pos_src = dv_prefix + (
            "theorem pos_off_gibbs_strict_gap :\n"
            "    dvObjective boolSet unifPrior indLoss 1 unifPrior <\n"
            "      riskSensitiveValue boolSet unifPrior indLoss 1 :=\n"
            "  by\n"
            "    have hw := interpolation_strict_witness\n"
            "    have hdiv : Becoming.FreeEnergy.divergence boolSet unifPrior unifPrior = 0 := by\n"
            "      simp [Becoming.FreeEnergy.divergence]\n"
            "    have hobj : dvObjective boolSet unifPrior indLoss 1 unifPrior =\n"
            "        ∑ u ∈ boolSet, unifPrior u * indLoss u := by\n"
            "      simp [dvObjective, hdiv]\n"
            "    rw [hobj]\n"
            "    exact hw.2.2.2.1\n"
        )
        self._assert_compiles_cleanly("PosOffGibbsGap.lean", pos_src, "Off-Gibbs strict DV gap")

        neg_claim_zero_gap = dv_prefix + (
            "theorem neg_off_gibbs_zero_gap :\n"
            "    dvObjective boolSet unifPrior indLoss 1 unifPrior =\n"
            "      riskSensitiveValue boolSet unifPrior indLoss 1 := by\n"
            "  have hw := interpolation_strict_witness\n"
            "  have hdiv : Becoming.FreeEnergy.divergence boolSet unifPrior unifPrior = 0 := by\n"
            "    simp [Becoming.FreeEnergy.divergence]\n"
            "  have hobj : dvObjective boolSet unifPrior indLoss 1 unifPrior =\n"
            "      ∑ u ∈ boolSet, unifPrior u * indLoss u := by\n"
            "    simp [dvObjective, hdiv]\n"
            "  linarith [hw.2.2.2.1]\n"
        )
        self._assert_rejected(
            "NegOffGibbsZeroGap.lean",
            neg_claim_zero_gap,
            "Claiming off-Gibbs q = π achieves zero DV gap",
        )

        old = "(∑ u ∈ S, π u * ℓ u) < riskSensitiveValue S π ℓ 1 ∧"
        new = "riskSensitiveValue S π ℓ 1 ≤ (∑ u ∈ S, π u * ℓ u) ∧"
        self.assertEqual(self.dv_source.count(old), 1)
        self._assert_rejected(
            "DVMutReverseStrictGap.lean",
            self.dv_source.replace(old, new, 1),
            "Reversing strict off-Gibbs DV gap in DonskerVaradhan.lean",
        )


class TestOperationalSpaceRule9Joins(unittest.TestCase):
    """Board Rule 9 `getUsedConstantsAsSet` verification for L2 and L3 sister models."""

    command: list[str]
    mpaths: list[Path]

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_rule9_probe(
        self,
        imports: list[str],
        checks: list[tuple[str, str]],
        label: str,
    ) -> None:
        import_block = "\n".join(f"import {mod}" for mod in imports)
        check_entries = ",\n    ".join(f"(`{caller}, `{callee})" for caller, callee in checks)
        probe_src = (
            "import Lean\n"
            f"{import_block}\n\n"
            "open Lean in\n"
            "#eval show MetaM Unit from do\n"
            "  let env ← getEnv\n"
            f"  let checks : List (Name × Name) := [\n    {check_entries}\n  ]\n"
            "  for (caller, callee) in checks do\n"
            "    let some info := env.find? caller\n"
            "      | throwError s!\"Rule 9 missing caller {caller}\"\n"
            "    let used := info.getUsedConstantsAsSet\n"
            "    unless used.contains callee do\n"
            "      throwError s!\"Rule 9 violation: {caller} does not reference {callee}\"\n"
            "    IO.println s!\"RULE9_VERIFIED {caller} -> {callee}\"\n"
            "  IO.println \"OPERATIONAL_SPACE_RULE9_OK\"\n"
        )
        with tempfile.TemporaryDirectory(prefix="opspace-rule9-") as td:
            fpath = Path(td) / "Rule9Probe.lean"
            fpath.write_text(probe_src, encoding="utf-8")
            res = run_lean(self.command, self.mpaths, [str(fpath)], extra_lean_paths=[Path(td)])
        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"{label} Rule 9 probe failed:\n{combined}")
        self.assertIn("OPERATIONAL_SPACE_RULE9_OK", res.stdout, f"{label} missing OK marker:\n{combined}")

    def test_rule9_classical_l2_dpi_uses_baseDist_dpi(self) -> None:
        self._run_rule9_probe(
            imports=["OperationalSpace.Models.ClassicalL2"],
            checks=[
                ("OperationalSpace.Models.ClassicalL2.l2_kernel_tv_dpi_via_baseNorm", "OperationalSpace.OperationalChannel.baseDist_dpi"),
            ],
            label="ClassicalL2 baseDist_dpi",
        )

    def test_mixed_broadcast_uses_joint_eigenspaces_and_pure_endpoints(self) -> None:
        self._run_rule9_probe(
            imports=["OperationalSpace.CommutingBroadcast"],
            checks=[
                ("OperationalSpace.Quantum.commuting_density_joint_basis",
                 "LinearMap.IsSymmetric.directSum_isInternal_of_commute"),
                ("OperationalSpace.Quantum.commuting_density_broadcastable", "OperationalSpace.Quantum.commuting_density_joint_basis"),
                ("OperationalSpace.Quantum.commuting_density_broadcastable", "OperationalSpace.Quantum.basisBroadcast_marginals"),
                ("OperationalSpace.Quantum.commute_of_broadcastable", "OperationalSpace.Quantum.commute_of_support_triple"),
                ("OperationalSpace.Quantum.commute_of_support_triple", "OperationalSpace.Quantum.commute_of_spectralSplit_family"),
                ("OperationalSpace.Quantum.commute_of_support_triple", "OperationalSpace.Quantum.commute_of_fixed_heisenberg"),
                ("OperationalSpace.Quantum.quantum_broadcastable_iff_commute", "OperationalSpace.Quantum.commute_of_broadcastable"),
                ("OperationalSpace.Quantum.quantum_broadcastable_iff_commute", "OperationalSpace.Quantum.commuting_density_broadcastable"),
                ("OperationalSpace.Quantum.l3_no_faithful_qubit_pair_broadcasting", "OperationalSpace.Quantum.fixes_thirdMixtures_endpoints"),
                ("OperationalSpace.Quantum.l3_no_faithful_qubit_pair_broadcasting", "OperationalSpace.Quantum.l3_no_universal_quantum_broadcasting"),
            ],
            label="Simultaneous spectral decomposition and Barnum et al. (1996) necessity",
        )

    def test_rule9_quantum_l3_dpi_and_no_broadcasting_use_universal_laws(self) -> None:
        self._run_rule9_probe(
            imports=["OperationalSpace.Models.QuantumL3"],
            checks=[
                ("OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm", "OperationalSpace.OperationalChannel.baseDist_dpi"),
                (
                    "OperationalSpace.Models.QuantumL3.l3_no_universal_broadcasting_via_operational_dpi",
                    "OperationalSpace.no_broadcasting_of_dist_expansion",
                ),
            ],
            label="QuantumL3 baseDist_dpi & no_broadcasting_of_dist_expansion",
        )

    def test_rule9_willems_uses_kernel_dissipative_laws(self) -> None:
        kernel = "Becoming.Kernel.DissipativeOpen"
        self._run_rule9_probe(
            imports=["OperationalSpace.WillemsDissipative"],
            checks=[
                (
                    "OperationalSpace.Willems.RelDissipative.storage_step_le_of_nonpos_supply",
                    f"{kernel}.DiscreteDissipative.storage_step_le",
                ),
                (
                    "OperationalSpace.Willems.RelDissipative.storage_nonincreasing_of_nonpos_supply",
                    f"{kernel}.neutral_pair_invariant",
                ),
                (
                    "OperationalSpace.Willems.RelDissipative.storage_trace_le_of_nonpos_supply",
                    f"{kernel}.DiscreteDissipative.storage_trace_le",
                ),
                (
                    "OperationalSpace.Willems.CyclicNetwork.totalStorage_step_dissipative",
                    f"{kernel}.Network.pooled_le",
                ),
                (
                    "OperationalSpace.Willems.CyclicNetwork.totalStorage_step_le",
                    "OperationalSpace.Willems.RelDissipative.storage_step_le_of_nonpos_supply",
                ),
            ],
            label="WillemsDissipative kernel dissipative laws",
        )

    def test_willems_real_scale_is_the_one_real_ordered_scale(self) -> None:
        twin, canon = "OperationalSpace.Willems.realScale", "OperationalSpace.realOrderedScale"
        probe_src = (
            "import Lean\n"
            "import OperationalSpace.WillemsDissipative\n\n"
            "open Lean in\n"
            "#eval show MetaM Unit from do\n"
            "  let env ← getEnv\n"
            f"  let twin : Name := `{twin}\n"
            f"  let canon : Name := `{canon}\n"
            "  let some (.defnInfo d) := env.find? twin\n"
            "    | throwError s!\"Rule 9 twin is not a definition {twin}\"\n"
            "  match ← getReducibilityStatus twin with\n"
            "  | .reducible => pure ()\n"
            "  | _ => throwError s!\"Rule 9 twin is not reducible {twin}\"\n"
            "  let ok ← Meta.lambdaTelescope d.value fun xs body =>\n"
            "    pure (body.getAppFn.isConstOf canon && body.getAppArgs == xs)\n"
            "  unless ok do\n"
            "    throwError s!\"Rule 9 twin body is not {canon} applied to its binders: {twin}\"\n"
            "  IO.println s!\"RULE9_FOLDED {twin} -> {canon}\"\n"
        )
        with tempfile.TemporaryDirectory(prefix="opspace-rule9-fold-") as td:
            fpath = Path(td) / "Rule9FoldProbe.lean"
            fpath.write_text(probe_src, encoding="utf-8")
            res = run_lean(self.command, self.mpaths, [str(fpath)], extra_lean_paths=[Path(td)])
        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"Willems real scale fold probe failed:\n{combined}")
        self.assertIn(f"RULE9_FOLDED {twin} -> {canon}", res.stdout, f"missing fold marker:\n{combined}")
        self._run_rule9_probe(
            imports=["OperationalSpace.WillemsDissipative"],
            checks=[
                (
                    "OperationalSpace.Willems.realScale_rightCancellative",
                    "OperationalSpace.realOrderedScale_rightCancellative",
                ),
            ],
            label="Willems real scale right cancellation",
        )


if __name__ == "__main__":
    unittest.main()
