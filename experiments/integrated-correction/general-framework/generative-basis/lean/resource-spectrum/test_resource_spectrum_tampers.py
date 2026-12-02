#!/usr/bin/env python3
"""`ResourceSpectrum` semantic tamper, hygiene & Board Rule 9 test suite.

AI-written (`ResourceSpectrum` tamper suite, 2 December 2026) under `-O`-safe `unittest`
(zero bare `assert` statements, zero hardcoded user home paths). Verifies:

1. **Import Isolation & Source Hygiene (`TestResourceSpectrumImportIsolationAndHygiene`):**
   - `ResourceSpectrum.AsymptoticSpectrum`, `ResourceSpectrum.SharedObservationGeometry`, and
     `ResourceSpectrum` (both direct imports and full transitive closures) NEVER import
     `QuantumOperatorLayer` or `UniversalKernel`.
   - Frozen `Becoming` core never imports `ResourceSpectrum`.
   - Zero hardcoded user home paths, `module_checker.strict_scan` compliance, zero forbidden
     tokens (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`,
     `debug.skipKernelTC`, `private`, `lemma`, `class`, `opaque`, unnamed `instance`), and zero
     `MARKET_WORDS` in declaration names across all `ResourceSpectrum` modules.
2. **Semantic Negative Tampers (`TestResourceSpectrumNegativeTampers`):**
   Each check verifies a compiling positive baseline alongside Lean kernel rejection of the
   falsified statement / dropped hypothesis:
   - (1a) Collapsing `ResourceOrder` (`1 ≤ 0`) has empty `spectralSet` (`collapsing_spectrum_empty`)
     and cannot inhabit `SpectralPoint` or `NonCollapsing`.
   - (1b) Dropping strict spectral dominance breaks `strict_comparison_integer_multiple`
     (incomparable `![2, 1]` and `![1, 2]` in `finNatResourceOrder 2` admit no `k > 0`
     with `k • X ≤ k • Y`, and dropping `hStrict` from `strict_comparison_integer_multiple` fails).
   - (2) Dropping `ThreeAPFree` breaks `threeAP_triangle_local_bijection` (and `{0, 1, 2}` yields
     non-identical edge-sharing triples in `Finset.range 3 ×ˢ {0, 1, 2}`).
   - (3) `3/2 < √3` reversal (`√3 ≤ 3/2` / mutating `coded_vs_steiner_strict_separation`) fails.
   - (4) Steiner `< √3` at `eqTriFermat` fails.
   - (5) `euclidDiamLabelSystem` gap witness (`euclidDiamLabelSystem.sharedDraw {v₁,v₂,v₃} = 1 < 3/2`,
     so claiming `= 3/2` fails).
3. **Board Rule 9 `getUsedConstantsAsSet` Verification (`TestResourceSpectrumRule9Joins`):**
   - `strassen_fritz_strict_comparison` calls `strict_comparison_integer_multiple`.
   - `spectral_directSum_branch_bound` calls `spectral_sum_branch_bound`, which calls
     `OperationalSpace.DonskerVaradhan.riskSensitiveValue_le_sup` (and transitive closure checks).
   - `spectralReduction_sublevel_certifies_kernel` calls
     `OperationalSpace.Willems.RelDissipative.sublevel_certifies_kernel`.
   - `sharedDraw_triple_le_half_perimeter` calls `Behrend.roth_lower_bound`.
   - `SpectralLabelSystem.hasThreeAPTriangleBound_of_semiring` calls `spectral_diag_log_scaling`.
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
import check_resource_spectrum as crs  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"TAMPER CHECK FAILURE: {msg}")


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    """Resolve pinned Lean 4.30 binary and prebuilt Mathlib `.olean` directories."""
    command, _, _ = core.resolve_lean(HERE, crs.TOOLCHAIN, crs.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(crs.MATHLIB_REVISION, crs.TOOLCHAIN)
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


class TestResourceSpectrumImportIsolationAndHygiene(unittest.TestCase):
    """Static import isolation and declaration hygiene across `ResourceSpectrum` modules."""

    def test_never_imports_quantum_or_universal_kernel(self) -> None:
        index = crs.module_index(require_all=True)
        crs.check_import_isolation(index)

        for mod in crs.RESOURCE_MODULES:
            self.assertIn(mod, index, f"Missing module {mod}")
            src_bytes = index[mod][0].read_bytes()
            direct = crs.imports_of_bytes(src_bytes)
            transitive = crs.closure(index, mod)
            for dep in set(direct) | set(transitive):
                self.assertFalse(
                    dep == "QuantumOperatorLayer" or dep.startswith("QuantumOperatorLayer."),
                    f"Module {mod} must not import {dep}",
                )
                self.assertFalse(
                    dep == "UniversalKernel" or dep.startswith("UniversalKernel."),
                    f"Module {mod} must not import {dep}",
                )

    def test_existing_modules_pass_strict_scan_and_hygiene(self) -> None:
        index = crs.module_index(require_all=True)
        for mod in (
            "ResourceSpectrum.AsymptoticSpectrum",
            "ResourceSpectrum.SharedObservationGeometry",
        ):
            self.assertIn(mod, index, f"Missing ResourceSpectrum module {mod}")
            decls = crs.scan_resource_module(mod, index[mod][0].read_bytes(), allow_empty=False)
            self.assertGreater(len(decls), 0, f"{mod} must declare public items")

        crs.scan_resource_module(
            "ResourceSpectrum",
            index["ResourceSpectrum"][0].read_bytes(),
            allow_empty=True,
        )


class TestResourceSpectrumNegativeTampers(unittest.TestCase):
    """Positive controls and semantic tampers across `ResourceSpectrum`."""

    command: list[str]
    mpaths: list[Path]
    asymp_source: str
    geom_source: str

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()
        cls.asymp_path = HERE / "ResourceSpectrum" / "AsymptoticSpectrum.lean"
        cls.geom_path = HERE / "ResourceSpectrum" / "SharedObservationGeometry.lean"
        cls.asymp_source = cls.asymp_path.read_text(encoding="utf-8")
        cls.geom_source = cls.geom_path.read_text(encoding="utf-8")

    def _run_snippet(self, filename: str, source: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="resspec-tamper-") as td:
            fpath = Path(td) / filename
            fpath.write_text(source, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(fpath)], extra_lean_paths=[Path(td)])

    def _assert_compiles_cleanly(self, filename: str, source: str, label: str) -> None:
        res = self._run_snippet(filename, source)
        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"{label} positive baseline failed:\n{combined}")
        self.assertIsNone(
            re.search(r"\b(?:error|warning)(?:\([^)]*\))?:", combined),
            f"{label} positive baseline emitted diagnostics:\n{combined}",
        )

    def _assert_rejected(self, filename: str, source: str, label: str) -> None:
        res = self._run_snippet(filename, source)
        combined = res.stdout + res.stderr
        self.assertNotEqual(res.returncode, 0, f"{label} negative tamper unexpectedly compiled")
        self.assertIsNotNone(
            re.search(r"\berror(?:\([^)]*\))?:", combined),
            f"{label} failed without Lean error:\n{combined}",
        )

    def test_tamper_1a_collapsing_order_cannot_have_spectral_point(self) -> None:
        unit_order_def = (
            "import ResourceSpectrum.AsymptoticSpectrum\n"
            "open ResourceSpectrum.AsymptoticSpectrum\n"
            "def unitCollapsingOrder : ResourceOrder Unit where\n"
            "  zero := ()\n"
            "  one := ()\n"
            "  add _ _ := ()\n"
            "  mul _ _ := ()\n"
            "  le _ _ := True\n"
            "  add_assoc _ _ _ := rfl\n"
            "  zero_add _ := rfl\n"
            "  add_zero _ := rfl\n"
            "  add_comm _ _ := rfl\n"
            "  mul_assoc _ _ _ := rfl\n"
            "  one_mul _ := rfl\n"
            "  mul_one _ := rfl\n"
            "  mul_comm _ _ := rfl\n"
            "  zero_mul _ := rfl\n"
            "  mul_zero _ := rfl\n"
            "  left_distrib _ _ _ := rfl\n"
            "  right_distrib _ _ _ := rfl\n"
            "  le_refl _ := trivial\n"
            "  le_trans _ _ := trivial\n"
            "  zero_le _ := trivial\n"
            "  add_le_add _ _ := trivial\n"
            "  mul_le_mul _ _ := trivial\n"
            "  mul_diff_le _ _ := trivial\n"
            "  add_le_cancel _ := trivial\n"
            "  archimedean _ := ⟨0, trivial⟩\n\n"
        )
        pos_src = (
            unit_order_def
            + "theorem pos_collapsing_empty :\n"
            + "    ¬ unitCollapsingOrder.NonCollapsing ∧\n"
            + "      spectralSet unitCollapsingOrder = ∅ := by\n"
            + "  have hCol : ¬ unitCollapsingOrder.NonCollapsing := fun h => h trivial\n"
            + "  exact ⟨hCol, collapsing_spectrum_empty unitCollapsingOrder hCol⟩\n"
        )
        self._assert_compiles_cleanly(
            "PosCollapsingEmpty.lean",
            pos_src,
            "Collapsing unit order has empty spectralSet",
        )

        neg_spectral_point_src = (
            unit_order_def
            + "theorem neg_unit_spectral_point : Nonempty (SpectralPoint unitCollapsingOrder) := by\n"
            + "  obtain ⟨f, hf⟩ := (spectrum_nonempty_iff unitCollapsingOrder).mpr (fun h => h)\n"
            + "  exact ⟨SpectralPoint.ofMem hf⟩\n"
        )
        self._assert_rejected(
            "NegUnitSpectralPoint.lean",
            neg_spectral_point_src,
            "Inhabiting SpectralPoint on collapsing unit order",
        )

        neg_collapse_src = (
            unit_order_def
            + "theorem neg_trivial_noncollapsing : unitCollapsingOrder.NonCollapsing := by\n"
            + "  intro h\n"
            + "  exact h\n"
        )
        self._assert_rejected(
            "NegTrivialNonCollapsing.lean",
            neg_collapse_src,
            "Claiming collapsing order satisfies NonCollapsing",
        )

    def test_tamper_1b_dropping_strict_spectral_order_breaks_integer_multiple(self) -> None:
        pos_src = (
            "import ResourceSpectrum.AsymptoticSpectrum\n"
            "open ResourceSpectrum.AsymptoticSpectrum\n"
            "theorem pos_int_mult :\n"
            "    let R := finNatResourceOrder 2\n"
            "    let X : Fin 2 → ℕ := ![1, 2]\n"
            "    let Y : Fin 2 → ℕ := ![2, 3]\n"
            "    ∃ k : ℕ, 0 < k ∧ R.le (R.nsmul k X) (R.nsmul k Y) :=\n"
            "  strict_comparison_integer_multiple (finNatResourceOrder 2)\n"
            "    ![1, 2] ![2, 3] finNatResourceOrder_strict_witness.2.1\n\n"
            "theorem pos_incomparable_no_int_mult :\n"
            "    let R := finNatResourceOrder 2\n"
            "    let X : Fin 2 → ℕ := ![2, 1]\n"
            "    let Y : Fin 2 → ℕ := ![1, 2]\n"
            "    ¬ (∃ k : ℕ, 0 < k ∧ R.le (R.nsmul k X) (R.nsmul k Y)) := by\n"
            "  intro R X Y\n"
            "  rintro ⟨k, hkPos, hLe⟩\n"
            "  have hΦ := (finNatCoordSpectralPoint (n := 2) 0).mono hLe\n"
            "  rw [SpectralPoint.eval_nsmul, SpectralPoint.eval_nsmul] at hΦ\n"
            "  have hkReal : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkPos\n"
            "  have hX0 : (finNatCoordSpectralPoint (n := 2) 0).eval X = 2 := by\n"
            "    simp [finNatCoordSpectralPoint, X]\n"
            "  have hY0 : (finNatCoordSpectralPoint (n := 2) 0).eval Y = 1 := by\n"
            "    simp [finNatCoordSpectralPoint, Y]\n"
            "  rw [hX0, hY0] at hΦ\n"
            "  nlinarith\n"
        )
        self._assert_compiles_cleanly(
            "PosIntMult.lean",
            pos_src,
            "Integer multiple with strict dominance and counter-witness for ![2, 1] vs ![1, 2]",
        )

        neg_incomp_src = (
            "import ResourceSpectrum.AsymptoticSpectrum\n"
            "open ResourceSpectrum.AsymptoticSpectrum\n"
            "theorem neg_incomparable_int_mult :\n"
            "    let R := finNatResourceOrder 2\n"
            "    let X : Fin 2 → ℕ := ![2, 1]\n"
            "    let Y : Fin 2 → ℕ := ![1, 2]\n"
            "    ∃ k : ℕ, 0 < k ∧ R.le (R.nsmul k X) (R.nsmul k Y) := by\n"
            "  refine ⟨1, Nat.zero_lt_one, fun i => ?_⟩\n"
            "  fin_cases i <;> decide\n"
        )
        self._assert_rejected(
            "NegIncomparableIntMult.lean",
            neg_incomp_src,
            "Integer multiple on incomparable ![2, 1] and ![1, 2]",
        )

        old = "theorem strict_comparison_integer_multiple {α : Type u} (R : ResourceOrder α) (X Y : α)\n    (hStrict : ∀ f ∈ spectralSet R, f X < f Y) :"
        new = "theorem strict_comparison_integer_multiple {α : Type u} (R : ResourceOrder α) (X Y : α)\n    (_hStrict : True) :"
        self.assertEqual(self.asymp_source.count(old), 1)
        self._assert_rejected(
            "AsympMutDropStrict.lean",
            self.asymp_source.replace(old, new, 1),
            "Dropping hStrict from strict_comparison_integer_multiple",
        )

    def test_tamper_2_dropping_three_ap_free_breaks_triangle_bijection(self) -> None:
        pos_src = (
            "import ResourceSpectrum.SharedObservationGeometry\n"
            "open ResourceSpectrum.SharedObservationGeometry\n"
            "theorem pos_three_ap_bij :\n"
            "    ∀ p₁ p₂ p₃ : ℕ × ℕ,\n"
            "      p₁ ∈ Finset.range 3 ×ˢ ({0, 1} : Finset ℕ) →\n"
            "      p₂ ∈ Finset.range 3 ×ˢ ({0, 1} : Finset ℕ) →\n"
            "      p₃ ∈ Finset.range 3 ×ˢ ({0, 1} : Finset ℕ) →\n"
            "      (threeAPTriple p₁).1 = (threeAPTriple p₂).1 →\n"
            "      (threeAPTriple p₂).2.1 = (threeAPTriple p₃).2.1 →\n"
            "      (threeAPTriple p₁).2.2 = (threeAPTriple p₃).2.2 →\n"
            "      p₁ = p₂ ∧ p₂ = p₃ := by\n"
            "  have hFree : ThreeAPFree (({0, 1} : Finset ℕ) : Set ℕ) := by\n"
            "    intro a ha b hb c hc hEq\n"
            "    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,\n"
            "      Set.mem_singleton_iff] at ha hb hc\n"
            "    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>\n"
            "      omega\n"
            "  exact (threeAP_triangle_local_bijection 3 {0, 1} hFree).2.2.2\n"
        )
        self._assert_compiles_cleanly("PosThreeAPBij.lean", pos_src, "3-AP free triangle bijection on {0,1}")

        neg_3ap_src = (
            "import ResourceSpectrum.SharedObservationGeometry\n"
            "open ResourceSpectrum.SharedObservationGeometry\n"
            "theorem neg_three_ap_collapses :\n"
            "    ∀ p₁ p₂ p₃ : ℕ × ℕ,\n"
            "      p₁ ∈ Finset.range 3 ×ˢ ({0, 1, 2} : Finset ℕ) →\n"
            "      p₂ ∈ Finset.range 3 ×ˢ ({0, 1, 2} : Finset ℕ) →\n"
            "      p₃ ∈ Finset.range 3 ×ˢ ({0, 1, 2} : Finset ℕ) →\n"
            "      (threeAPTriple p₁).1 = (threeAPTriple p₂).1 →\n"
            "      (threeAPTriple p₂).2.1 = (threeAPTriple p₃).2.1 →\n"
            "      (threeAPTriple p₁).2.2 = (threeAPTriple p₃).2.2 →\n"
            "      p₁ = p₂ ∧ p₂ = p₃ := by\n"
            "  have h := this (2, 1) (2, 0) (0, 2) (by decide) (by decide) (by decide) rfl rfl rfl\n"
            "  have hNe : (2, 1) ≠ (2, 0) := by decide\n"
            "  exact False.elim (hNe h.1)\n"
        )
        self._assert_rejected(
            "NegThreeAPWithAP.lean",
            neg_3ap_src,
            "Triangle collapse on {0, 1, 2} which contains a 3-AP",
        )

        old = "theorem threeAP_triangle_local_bijection (M : ℕ) (S : Finset ℕ)\n    (hFree : ThreeAPFree (S : Set ℕ)) :"
        new = "theorem threeAP_triangle_local_bijection (M : ℕ) (S : Finset ℕ)\n    (_hFree : True) :"
        self.assertEqual(self.geom_source.count(old), 1)
        self._assert_rejected(
            "GeomMutDropThreeAPFree.lean",
            self.geom_source.replace(old, new, 1),
            "Dropping ThreeAPFree from threeAP_triangle_local_bijection",
        )

    def test_tamper_3_three_halves_lt_sqrt_three_reversal_fails(self) -> None:
        pos_src = (
            "import ResourceSpectrum.SharedObservationGeometry\n"
            "theorem pos_sep : (3 / 2 : ℝ) < Real.sqrt 3 := by\n"
            "  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]\n"
            "  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)\n"
        )
        self._assert_compiles_cleanly("PosThreeHalvesLtSqrt3.lean", pos_src, "3/2 < sqrt 3")

        neg_src = (
            "import ResourceSpectrum.SharedObservationGeometry\n"
            "theorem neg_sep : Real.sqrt 3 ≤ (3 / 2 : ℝ) := by\n"
            "  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]\n"
            "  exact Real.sqrt_le_sqrt (by norm_num)\n"
        )
        self._assert_rejected("NegSqrt3LeThreeHalves.lean", neg_src, "Reversing 3/2 < sqrt 3")

        old = "  have hSep1 : (3 / 2 : ℝ) < Real.sqrt 3 := by"
        new = "  have hSep1 : Real.sqrt 3 < (3 / 2 : ℝ) := by"
        self.assertEqual(self.geom_source.count(old), 1)
        self._assert_rejected(
            "GeomMutReverseSep.lean",
            self.geom_source.replace(old, new, 1),
            "Reversing 3/2 < sqrt 3 inside coded_vs_steiner_strict_separation",
        )

    def test_tamper_4_steiner_lt_sqrt_three_at_fermat_fails(self) -> None:
        pos_src = (
            "import ResourceSpectrum.SharedObservationGeometry\n"
            "open ResourceSpectrum.SharedObservationGeometry\n"
            "theorem pos_fermat :\n"
            "    euclidDist eqTriV₁ eqTriFermat + euclidDist eqTriV₂ eqTriFermat +\n"
            "      euclidDist eqTriV₃ eqTriFermat = Real.sqrt 3 :=\n"
            "  equilateral_steiner_attained\n"
        )
        self._assert_compiles_cleanly("PosFermatSqrt3.lean", pos_src, "Fermat Steiner attainment = sqrt 3")

        neg_src = (
            "import ResourceSpectrum.SharedObservationGeometry\n"
            "open ResourceSpectrum.SharedObservationGeometry\n"
            "theorem neg_fermat_lt :\n"
            "    euclidDist eqTriV₁ eqTriFermat + euclidDist eqTriV₂ eqTriFermat +\n"
            "      euclidDist eqTriV₃ eqTriFermat < Real.sqrt 3 := by\n"
            "  linarith [equilateral_steiner_ge_sqrt_three eqTriFermat]\n"
        )
        self._assert_rejected(
            "NegFermatLtSqrt3.lean",
            neg_src,
            "Claiming Steiner wire at eqTriFermat < sqrt 3",
        )

    def test_tamper_5_euclid_diam_gap_witness_cannot_equal_three_halves(self) -> None:
        pos_src = (
            "import ResourceSpectrum.SharedObservationGeometry\n"
            "open ResourceSpectrum.SharedObservationGeometry\n"
            "theorem pos_diam_gap :\n"
            "    euclidDiamLabelSystem.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} = 1 ∧\n"
            "      HasThreeAPTriangleBound euclidDiamLabelSystem eqTriV₁ eqTriV₂ eqTriV₃ :=\n"
            "  ⟨euclidDiam_eqTri_eq_one, euclidDiamLabelSystem_threeAPTriangleBound⟩\n"
        )
        self._assert_compiles_cleanly("PosEuclidDiamGap.lean", pos_src, "euclidDiam gap = 1")

        neg_src = (
            "import ResourceSpectrum.SharedObservationGeometry\n"
            "open ResourceSpectrum.SharedObservationGeometry\n"
            "theorem neg_diam_eq_three_halves :\n"
            "    euclidDiamLabelSystem.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} = (3 / 2 : ℝ) := by\n"
            "  rw [euclidDiam_eqTri_eq_one]\n"
            "  norm_num\n"
        )
        self._assert_rejected(
            "NegEuclidDiamThreeHalves.lean",
            neg_src,
            "Claiming euclidDiamLabelSystem equals 3/2 on unit equilateral triangle",
        )


class TestResourceSpectrumRule9Joins(unittest.TestCase):
    """Board Rule 9 `getUsedConstantsAsSet` verification across `ResourceSpectrum`."""

    command: list[str]
    mpaths: list[Path]

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_rule9_probe(
        self,
        imports: list[str],
        direct_checks: list[tuple[str, str]],
        transitive_checks: list[tuple[str, str]] = (),
        label: str = "",
    ) -> None:
        import_block = "\n".join(f"import {mod}" for mod in imports)
        direct_entries = ",\n    ".join(f"(`{caller}, `{callee})" for caller, callee in direct_checks)
        trans_entries = ",\n    ".join(f"(`{caller}, `{callee})" for caller, callee in transitive_checks)
        probe_src = (
            "import Lean\n"
            f"{import_block}\n\n"
            "open Lean in\n"
            "partial def reaches (env : Environment) (target : Name) : NameSet → List Name → Bool\n"
            "  | _, [] => false\n"
            "  | seen, c :: rest =>\n"
            "    if c == target then true\n"
            "    else if seen.contains c then reaches env target seen rest\n"
            "    else\n"
            "      let seen' := seen.insert c\n"
            "      let next : List Name := match env.find? c with\n"
            "        | some info => info.getUsedConstantsAsSet.toList\n"
            "        | none => []\n"
            "      reaches env target seen' (next ++ rest)\n\n"
            "open Lean in\n"
            "#eval show MetaM Unit from do\n"
            "  let env ← getEnv\n"
            f"  let directChecks : List (Name × Name) := [\n    {direct_entries}\n  ]\n"
            "  for (caller, callee) in directChecks do\n"
            "    let some info := env.find? caller\n"
            "      | throwError s!\"Rule 9 missing caller {caller}\"\n"
            "    let used := info.getUsedConstantsAsSet\n"
            "    unless used.contains callee do\n"
            "      throwError s!\"Rule 9 direct violation: {caller} does not reference {callee}\"\n"
            "    IO.println s!\"RULE9_DIRECT_VERIFIED {caller} -> {callee}\"\n"
            f"  let transChecks : List (Name × Name) := [\n    {trans_entries}\n  ]\n"
            "  for (caller, callee) in transChecks do\n"
            "    let some _ := env.find? caller\n"
            "      | throwError s!\"Rule 9 missing caller {caller}\"\n"
            "    unless reaches env callee {} [caller] do\n"
            "      throwError s!\"Rule 9 transitive violation: {caller} does not reach {callee}\"\n"
            "    IO.println s!\"RULE9_TRANSITIVE_VERIFIED {caller} ->* {callee}\"\n"
            "  IO.println \"RESOURCE_SPECTRUM_RULE9_OK\"\n"
        )
        with tempfile.TemporaryDirectory(prefix="resspec-rule9-") as td:
            fpath = Path(td) / "Rule9Probe.lean"
            fpath.write_text(probe_src, encoding="utf-8")
            res = run_lean(self.command, self.mpaths, [str(fpath)], extra_lean_paths=[Path(td)])
        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"{label} Rule 9 probe failed:\n{combined}")
        self.assertIn("RESOURCE_SPECTRUM_RULE9_OK", res.stdout, f"{label} missing OK marker:\n{combined}")

    def test_rule9_asymptotic_spectrum_joins(self) -> None:
        asymp = "ResourceSpectrum.AsymptoticSpectrum"
        self._run_rule9_probe(
            imports=[asymp],
            direct_checks=[
                (
                    f"{asymp}.strassen_fritz_strict_comparison",
                    f"{asymp}.strict_comparison_integer_multiple",
                ),
                (
                    f"{asymp}.spectral_directSum_branch_bound",
                    f"{asymp}.spectral_sum_branch_bound",
                ),
                (
                    f"{asymp}.spectral_sum_branch_bound",
                    "OperationalSpace.DonskerVaradhan.riskSensitiveValue_le_sup",
                ),
                (
                    f"{asymp}.spectralReduction_sublevel_certifies_kernel",
                    "OperationalSpace.Willems.RelDissipative.sublevel_certifies_kernel",
                ),
            ],
            transitive_checks=[
                (
                    f"{asymp}.spectral_directSum_branch_bound",
                    "OperationalSpace.DonskerVaradhan.riskSensitiveValue_le_sup",
                ),
            ],
            label="AsymptoticSpectrum Rule 9 joins",
        )

    def test_rule9_shared_observation_geometry_joins(self) -> None:
        geom = "ResourceSpectrum.SharedObservationGeometry"
        self._run_rule9_probe(
            imports=[geom],
            direct_checks=[
                (
                    f"{geom}.sharedDraw_triple_le_half_perimeter",
                    "Behrend.roth_lower_bound",
                ),
                (
                    f"{geom}.SpectralLabelSystem.hasThreeAPTriangleBound_of_semiring",
                    f"{geom}.spectral_diag_log_scaling",
                ),
            ],
            label="SharedObservationGeometry Rule 9 joins",
        )


if __name__ == "__main__":
    unittest.main()
