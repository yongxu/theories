import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Odd-Prime Heisenberg–Weyl Operators & Complete Visibility (`QuantumMultiBody.HeisenbergWeyl`)

3 December 2026 (Row `SB1`, harvested and distilled from May 2026 `HeisenbergWeylOperators.lean`).
Provides finite-dimensional Heisenberg–Weyl clock/shift matrices on `ZMod p` for prime `p`,
establishing unitarity, Weyl commutation, Fourier matrix-unit completeness, irreducibility,
and Schur's trivial commutant theorem (`heisenbergWeyl_trivial_commutant`).

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, contain zero disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace QuantumMultiBody

open scoped Matrix BigOperators

/-! ## Section 1: Additive Phase Characters on `ZMod p` -/

/-- A supplied additive phase character `χ : ZMod p → ℂ` for finite Heisenberg–Weyl operators. -/
structure AdditivePhase (p : ℕ) : Type where
  phase : ZMod p → ℂ
  map_zero : phase 0 = 1
  map_add : ∀ a b : ZMod p, phase (a + b) = phase a * phase b

namespace AdditivePhase

variable {p : ℕ} (χ : AdditivePhase p)

/-- Convert an `AddChar (ZMod p) ℂ` to `AdditivePhase p`. -/
def ofAddChar (ψ : AddChar (ZMod p) ℂ) : AdditivePhase p where
  phase := ψ
  map_zero := AddChar.map_zero_eq_one ψ
  map_add := AddChar.map_add_eq_mul ψ

/-- Convert an `AdditivePhase p` to `AddChar (ZMod p) ℂ`. -/
def toAddChar : AddChar (ZMod p) ℂ where
  toFun := χ.phase
  map_zero_eq_one' := χ.map_zero
  map_add_eq_mul' := χ.map_add

/-- Standard primitive complex `p`-th root-of-unity character `a ↦ exp(2πi a / p)`. -/
noncomputable def primitiveComplex (p : ℕ) [NeZero p] : AdditivePhase p :=
  ofAddChar
    (AddChar.zmodChar p
      (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one)

theorem primitiveComplex_isPrimitive (p : ℕ) [NeZero p] :
    (primitiveComplex p).toAddChar.IsPrimitive := by
  simpa [primitiveComplex, ofAddChar, toAddChar] using
    (AddChar.zmodChar_primitive_of_primitive_root p
      (Complex.isPrimitiveRoot_exp p (NeZero.ne p)))

theorem phase_injective_of_isPrimitive [NeZero p]
    (hχ : χ.toAddChar.IsPrimitive) : Function.Injective χ.phase := by
  intro a b h
  have hb_ne : χ.phase b ≠ 0 := (AddChar.val_isUnit χ.toAddChar b).ne_zero
  have hzero : χ.toAddChar (a - b) = 1 := by
    change χ.phase (a - b) = 1
    rw [sub_eq_add_neg]
    have hadd : χ.toAddChar (a + -b) = χ.toAddChar a * χ.toAddChar (-b) :=
      AddChar.map_add_eq_mul χ.toAddChar a (-b)
    have hneg : χ.toAddChar (-b) = (χ.toAddChar b)⁻¹ :=
      AddChar.map_neg_eq_inv χ.toAddChar b
    change χ.toAddChar (a + -b) = 1
    rw [hadd, hneg]
    change χ.phase a * (χ.phase b)⁻¹ = 1
    rw [h, mul_inv_cancel₀ hb_ne]
  exact sub_eq_zero.mp ((AddChar.IsPrimitive.zmod_char_eq_one_iff p hχ (a - b)).mp hzero)

theorem primitiveComplex_phase_injective (p : ℕ) [NeZero p] :
    Function.Injective (primitiveComplex p).phase :=
  phase_injective_of_isPrimitive (primitiveComplex p) (primitiveComplex_isPrimitive p)

theorem phase_star [NeZero p] (a : ZMod p) :
    star (χ.phase a) = χ.phase (-a) := by
  have hR : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne p)
  simpa [toAddChar] using
    (AddChar.starComp_apply (R := ZMod p) hR (φ := χ.toAddChar) a)

theorem phase_zero : χ.phase 0 = 1 :=
  χ.map_zero

theorem phase_add (a b : ZMod p) : χ.phase (a + b) = χ.phase a * χ.phase b :=
  χ.map_add a b

theorem phase_one_add (a : ZMod p) : χ.phase (a + 1) = χ.phase 1 * χ.phase a := by
  rw [χ.phase_add a 1, mul_comm]

theorem phase_star_mul_self [NeZero p] (a : ZMod p) :
    star (χ.phase a) * χ.phase a = 1 := by
  rw [χ.phase_star a, ← χ.phase_add (-a) a]
  simp [χ.phase_zero]

theorem phase_mul_star_self [NeZero p] (a : ZMod p) :
    χ.phase a * star (χ.phase a) = 1 := by
  rw [χ.phase_star a, ← χ.phase_add a (-a)]
  simp [χ.phase_zero]

theorem phase_neg_mul_self (a : ZMod p) :
    χ.phase (-a) * χ.phase a = 1 := by
  rw [← χ.phase_add (-a) a]
  simp [χ.phase_zero]

theorem phase_ne_zero (a : ZMod p) : χ.phase a ≠ 0 :=
  (AddChar.val_isUnit χ.toAddChar a).ne_zero

theorem phase_one_ne_one [Fact p.Prime] :
    (primitiveComplex p).phase 1 ≠ 1 := by
  intro h
  have hinj := primitiveComplex_phase_injective p
  have h01 : (1 : ZMod p) = 0 := hinj (by simpa [(primitiveComplex p).phase_zero] using h)
  have hOneNeZero : (1 : ZMod p) ≠ 0 := one_ne_zero
  exact hOneNeZero h01

end AdditivePhase

/-! ## Section 2: Clock, Shift, and Phase-Point Matrices on `ZMod p` -/

/-- Diagonal clock matrix `Z_χ` with `(i, i)` entry `χ.phase i`. -/
noncomputable def clockMat {p : ℕ} [DecidableEq (ZMod p)] (χ : AdditivePhase p) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal χ.phase

/-- Cyclic shift matrix `X_p` with entry `1` at `j = i + 1` and `0` elsewhere. -/
noncomputable def shiftMat (p : ℕ) [DecidableEq (ZMod p)] :
    Matrix (ZMod p) (ZMod p) ℂ :=
  fun i j => if j = i + 1 then 1 else 0

/-- Single-qudit Weyl phase-point operator `W(a, b)` shifting by `a` and phasing by `b`. -/
noncomputable def phasePointMat {p : ℕ} [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (a b : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun i j => if j = i + a then χ.phase (b * i) else 0

theorem clockMat_apply {p : ℕ} [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (i j : ZMod p) :
    clockMat χ i j = if i = j then χ.phase i else 0 := by
  simp [clockMat, Matrix.diagonal_apply]

theorem shiftMat_apply {p : ℕ} [DecidableEq (ZMod p)] (i j : ZMod p) :
    shiftMat p i j = if j = i + 1 then 1 else 0 :=
  rfl

theorem phasePointMat_apply {p : ℕ} [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (a b i j : ZMod p) :
    phasePointMat χ a b i j = if j = i + a then χ.phase (b * i) else 0 :=
  rfl

theorem phasePointMat_zero_zero {p : ℕ} [DecidableEq (ZMod p)] (χ : AdditivePhase p) :
    phasePointMat χ 0 0 = 1 := by
  ext i j
  by_cases h : j = i
  · subst j; simp [phasePointMat, χ.phase_zero]
  · have hji : i ≠ j := fun hij => h hij.symm
    simp [phasePointMat, h, hji]

theorem phasePointMat_clock {p : ℕ} [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (b : ZMod p) (i j : ZMod p) :
    phasePointMat χ 0 b i j = if j = i then χ.phase (b * i) else 0 := by
  simp [phasePointMat]

theorem phasePointMat_shift {p : ℕ} [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (a i j : ZMod p) :
    phasePointMat χ a 0 i j = if j = i + a then 1 else 0 := by
  by_cases h : j = i + a <;> simp [phasePointMat, h, χ.phase_zero]

/-- Weyl clock–shift commutation relation: `X * Z = χ(1) • (Z * X)`. -/
theorem clock_shift_commutation {p : ℕ} [NeZero p] [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) :
    shiftMat p * clockMat χ = χ.phase 1 • (clockMat χ * shiftMat p) := by
  ext i j
  change (shiftMat p * Matrix.diagonal χ.phase) i j =
    (χ.phase 1 • (Matrix.diagonal χ.phase * shiftMat p)) i j
  rw [Matrix.mul_diagonal]
  change shiftMat p i j * χ.phase j =
    χ.phase 1 * ((Matrix.diagonal χ.phase * shiftMat p) i j)
  rw [Matrix.diagonal_mul]
  by_cases h : j = i + 1
  · simp [shiftMat, h, χ.phase_one_add i]
  · simp [shiftMat, h]

/-- For every prime `p`, the primitive clock and shift operators do not commute. -/
theorem clock_shift_noncommuting (p : ℕ) [Fact p.Prime] :
    shiftMat p * clockMat (AdditivePhase.primitiveComplex p) ≠
      clockMat (AdditivePhase.primitiveComplex p) * shiftMat p := by
  intro hEq
  have hComm := clock_shift_commutation (AdditivePhase.primitiveComplex p)
  rw [hEq] at hComm
  have hEntry := congrFun (congrFun hComm 0) 1
  have hZX : (clockMat (AdditivePhase.primitiveComplex p) * shiftMat p) 0 1 = 1 := by
    rw [clockMat, Matrix.diagonal_mul]
    simp [shiftMat, (AdditivePhase.primitiveComplex p).phase_zero]
  simp only [Matrix.smul_apply, smul_eq_mul, hZX, mul_one] at hEntry
  exact (AdditivePhase.phase_one_ne_one (p := p)) hEntry.symm

/-! ## Section 3: Unitarity of Clock, Shift, and Phase-Point Operators -/

theorem clockMat_unitary {p : ℕ} [NeZero p] [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) :
    (clockMat χ)ᴴ * clockMat χ = 1 ∧ clockMat χ * (clockMat χ)ᴴ = 1 := by
  constructor
  · ext i j
    rw [clockMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
      simpa [Complex.star_def] using χ.phase_star_mul_self i
    · simp [hij]
  · ext i j
    rw [clockMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
      simpa [Complex.star_def] using χ.phase_mul_star_self i
    · simp [hij]

theorem shiftMat_unitary (p : ℕ) [NeZero p] [Fintype (ZMod p)] [DecidableEq (ZMod p)] :
    (shiftMat p)ᴴ * shiftMat p = 1 ∧ shiftMat p * (shiftMat p)ᴴ = 1 := by
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single (i - 1)]
    · by_cases hij : i = j
      · subst j
        simp [shiftMat, Matrix.conjTranspose_apply, sub_add_cancel]
      · simp [shiftMat, Matrix.conjTranspose_apply, sub_add_cancel, hij, Ne.symm hij]
    · intro k hk
      have hne : ¬ (i = k + 1) := fun h => hk (by rw [h]; ring)
      simp only [Matrix.conjTranspose_apply, shiftMat_apply, hne, ↓reduceIte, star_zero, zero_mul]
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single (i + 1)]
    · by_cases hij : i = j
      · subst j; simp [shiftMat, Matrix.conjTranspose_apply]
      · have hne : i + 1 ≠ j + 1 := by
          intro h; apply hij; exact add_right_cancel h
        simp [shiftMat, Matrix.conjTranspose_apply, hij, hne]
    · intro k hk
      simp [shiftMat, Matrix.conjTranspose_apply, hk]

theorem phasePointMat_unitary {p : ℕ} [NeZero p] [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (a b : ZMod p) :
    (phasePointMat χ a b)ᴴ * phasePointMat χ a b = 1 ∧
    phasePointMat χ a b * (phasePointMat χ a b)ᴴ = 1 := by
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single (i - a)]
    · by_cases hij : i = j
      · subst j
        simpa [phasePointMat, Matrix.conjTranspose_apply, sub_add_cancel] using
          χ.phase_star_mul_self (b * (i - a))
      · simp [phasePointMat, Matrix.conjTranspose_apply, sub_add_cancel, hij, Ne.symm hij]
    · intro k hk
      have hne : ¬ (i = k + a) := fun h => hk (by rw [h]; ring)
      simp only [Matrix.conjTranspose_apply, phasePointMat_apply, hne, ↓reduceIte, star_zero, zero_mul]
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single (i + a)]
    · by_cases hij : i = j
      · subst j
        simpa [phasePointMat, Matrix.conjTranspose_apply] using χ.phase_mul_star_self (b * i)
      · have hne : i + a ≠ j + a := by
          intro h; apply hij; exact add_right_cancel h
        simp [phasePointMat, Matrix.conjTranspose_apply, hij, hne]
    · intro k hk
      simp [phasePointMat, Matrix.conjTranspose_apply, hk]

/-! ## Section 4: Character Sums, Fourier Matrix-Unit Span, & Trivial Commutant -/

/-- Additive character `b ↦ χ(b * x)` on `ZMod p`. -/
def mulAddChar {p : ℕ} (χ : AdditivePhase p) (x : ZMod p) : AddChar (ZMod p) ℂ where
  toFun := fun b => χ.phase (b * x)
  map_zero_eq_one' := by simp [χ.phase_zero]
  map_add_eq_mul' := fun b c => by
    rw [add_mul, χ.phase_add]

theorem mulAddChar_ne_one_of_ne_zero {p : ℕ} (χ : AdditivePhase p)
    (hχ : Function.Injective χ.phase) {x : ZMod p} (hx : x ≠ 0) :
    mulAddChar χ x ≠ 1 := by
  intro htriv
  have h1 : (mulAddChar χ x) 1 = (1 : AddChar (ZMod p) ℂ) 1 := by rw [htriv]
  change χ.phase (1 * x) = 1 at h1
  rw [one_mul, ← χ.phase_zero] at h1
  exact hx (hχ h1)

theorem character_sum_mul_eq_zero_of_ne_zero {p : ℕ} [Fintype (ZMod p)]
    (χ : AdditivePhase p) (hχ : Function.Injective χ.phase) {x : ZMod p} (hx : x ≠ 0) :
    ∑ b : ZMod p, χ.phase (b * x) = 0 := by
  simpa [mulAddChar] using AddChar.sum_eq_zero_of_ne_one (mulAddChar_ne_one_of_ne_zero χ hχ hx)

/-- Unnormalized coordinate projector built by Fourier summing pure clock phase-point matrices. -/
noncomputable def coordinateProjectorSum {p : ℕ} [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (q : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  ∑ b : ZMod p, χ.phase (-(b * q)) • phasePointMat χ 0 b

theorem phasePoint_coordinate_projector_sum {p : ℕ} [NeZero p] [Fintype (ZMod p)]
    [DecidableEq (ZMod p)] (χ : AdditivePhase p) (hχ : Function.Injective χ.phase)
    (q : ZMod p) :
    coordinateProjectorSum χ q =
      (Fintype.card (ZMod p) : ℂ) • Matrix.single q q (1 : ℂ) := by
  ext i j
  rw [coordinateProjectorSum, Matrix.sum_apply, Matrix.smul_apply]
  by_cases hij : j = i
  · subst j
    by_cases hiq : i = q
    · subst i
      simp [phasePointMat_clock, χ.phase_neg_mul_self]
    · have hne : i - q ≠ 0 := sub_ne_zero.mpr hiq
      have hnot : ¬ (q = i ∧ q = i) := fun h => hiq h.1.symm
      have hsum :
          ∑ b : ZMod p, χ.phase (-(b * q)) * χ.phase (b * i) = 0 := by
        have hcomb :
            (fun b : ZMod p => χ.phase (-(b * q)) * χ.phase (b * i)) =
              fun b : ZMod p => χ.phase (b * (i - q)) := by
          funext b
          rw [← χ.phase_add]
          congr 1
          ring
        rw [hcomb]
        exact character_sum_mul_eq_zero_of_ne_zero χ hχ hne
      rw [Matrix.single_apply, if_neg hnot, smul_zero]
      simp only [Matrix.smul_apply, smul_eq_mul, phasePointMat_clock, ↓reduceIte]
      exact hsum
  · have hnot : ¬ (q = i ∧ q = j) := by
      rintro ⟨rfl, rfl⟩; exact hij rfl
    rw [Matrix.single_apply, if_neg hnot, smul_zero]
    apply Finset.sum_eq_zero
    intro b _
    simp [phasePointMat_clock, hij]

/-- Fourier sum recovering the matrix unit `E_{rq}` up to scalar `|ZMod p|`. -/
noncomputable def matrixUnitFourierSum {p : ℕ} [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (r q : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  ∑ b : ZMod p, χ.phase (-(b * r)) • phasePointMat χ (q - r) b

theorem phasePoint_matrixUnit_sum {p : ℕ} [NeZero p] [Fintype (ZMod p)]
    [DecidableEq (ZMod p)] (χ : AdditivePhase p) (hχ : Function.Injective χ.phase)
    (r q : ZMod p) :
    matrixUnitFourierSum χ r q =
      (Fintype.card (ZMod p) : ℂ) • Matrix.single r q (1 : ℂ) := by
  ext i j
  rw [matrixUnitFourierSum, Matrix.sum_apply, Matrix.smul_apply]
  by_cases hshift : j = i + (q - r)
  · by_cases hir : i = r
    · subst i
      have hjq : j = q := by simpa using hshift
      subst j
      simp [phasePointMat, χ.phase_neg_mul_self]
    · have hne : i - r ≠ 0 := sub_ne_zero.mpr hir
      have hnot : ¬ (r = i ∧ q = j) := fun h => hir h.1.symm
      have hsum :
          ∑ b : ZMod p, χ.phase (-(b * r)) * χ.phase (b * i) = 0 := by
        have hcomb :
            (fun b : ZMod p => χ.phase (-(b * r)) * χ.phase (b * i)) =
              fun b : ZMod p => χ.phase (b * (i - r)) := by
          funext b
          rw [← χ.phase_add]
          congr 1
          ring
        rw [hcomb]
        exact character_sum_mul_eq_zero_of_ne_zero χ hχ hne
      rw [Matrix.single_apply, if_neg hnot, smul_zero]
      simp only [Matrix.smul_apply, smul_eq_mul, phasePointMat, hshift, ↓reduceIte]
      exact hsum
  · have hnot : ¬ (r = i ∧ q = j) := by
      rintro ⟨rfl, rfl⟩
      exact hshift (by ring)
    rw [Matrix.single_apply, if_neg hnot, smul_zero]
    apply Finset.sum_eq_zero
    intro b _
    simp [phasePointMat, hshift]

theorem matrix_single_mem_span_phasePoint {p : ℕ} [NeZero p] [Fintype (ZMod p)]
    [DecidableEq (ZMod p)] (χ : AdditivePhase p) (hχ : Function.Injective χ.phase)
    (r q : ZMod p) :
    Matrix.single r q (1 : ℂ) ∈
      Submodule.span ℂ (Set.range (fun pt : ZMod p × ZMod p => phasePointMat χ pt.1 pt.2)) := by
  let S : Submodule ℂ (Matrix (ZMod p) (ZMod p) ℂ) :=
    Submodule.span ℂ (Set.range (fun pt : ZMod p × ZMod p => phasePointMat χ pt.1 pt.2))
  have hsum : matrixUnitFourierSum χ r q ∈ S := by
    rw [matrixUnitFourierSum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q - r, b), rfl⟩)
  have heq := phasePoint_matrixUnit_sum χ hχ r q
  have hcard : (Fintype.card (ZMod p) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hscaled : ((Fintype.card (ZMod p) : ℂ)⁻¹) • matrixUnitFourierSum χ r q ∈ S :=
    Submodule.smul_mem S _ hsum
  rw [heq, smul_smul, inv_mul_cancel₀ hcard, one_smul] at hscaled
  exact hscaled

/-- Phase-point operators span the entire matrix algebra `Mat_p(ℂ)`. -/
theorem phasePoint_span_top {p : ℕ} [NeZero p] [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (hχ : Function.Injective χ.phase) :
    Submodule.span ℂ (Set.range (fun pt : ZMod p × ZMod p => phasePointMat χ pt.1 pt.2)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun q _ => ?_
  simpa [Matrix.smul_single] using
    Submodule.smul_mem _ (M r q) (matrix_single_mem_span_phasePoint χ hχ r q)

theorem phasePoint_span_mulVec_mem {p : ℕ} [NeZero p] [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (χ : AdditivePhase p) (W : Submodule ℂ (ZMod p → ℂ))
    (hW : ∀ a b : ZMod p, ∀ v : ZMod p → ℂ, v ∈ W → phasePointMat χ a b *ᵥ v ∈ W)
    {A : Matrix (ZMod p) (ZMod p) ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range (fun pt : ZMod p × ZMod p => phasePointMat χ pt.1 pt.2)))
    {v : ZMod p → ℂ} (hv : v ∈ W) :
    A *ᵥ v ∈ W := by
  refine Submodule.span_induction ?mem ?zero ?add ?smul hA
  · rintro _ ⟨⟨a, b⟩, rfl⟩; exact hW a b v hv
  · simp [Matrix.zero_mulVec]
  · intro X Y _ _ hX hY; simpa [Matrix.add_mulVec] using W.add_mem hX hY
  · intro c X _ hX; simpa [Matrix.smul_mulVec] using W.smul_mem c hX

/-- Irreducibility of the finite Heisenberg–Weyl representation on `ℂ^p`. -/
theorem phasePoint_invariant_subspace_eq_top {p : ℕ} [NeZero p] [Fintype (ZMod p)]
    [DecidableEq (ZMod p)] (χ : AdditivePhase p) (hχ : Function.Injective χ.phase)
    (W : Submodule ℂ (ZMod p → ℂ))
    (hW : ∀ a b : ZMod p, ∀ v : ZMod p → ℂ, v ∈ W → phasePointMat χ a b *ᵥ v ∈ W)
    (hne : W ≠ ⊥) :
    W = ⊤ := by
  rcases (Submodule.ne_bot_iff W).mp hne with ⟨v, hvW, hv_ne⟩
  have hcoord : ∃ q : ZMod p, v q ≠ 0 := by
    by_contra h
    apply hv_ne
    funext q
    by_cases hvq : v q = 0
    · exact hvq
    · exact False.elim (h ⟨q, hvq⟩)
  rcases hcoord with ⟨q, hvq⟩
  have hbasis : ∀ r : ZMod p, Pi.single r (1 : ℂ) ∈ W := by
    intro r
    have hmat := matrix_single_mem_span_phasePoint χ hχ r q
    have hmv := phasePoint_span_mulVec_mem χ W hW hmat hvW
    have hsingle : Pi.single r (v q) ∈ W := by
      simpa [Matrix.single_mulVec, Pi.single, Function.update] using hmv
    have hscaled : (v q)⁻¹ • Pi.single r (v q) ∈ W := W.smul_mem _ hsingle
    have hEq : (v q)⁻¹ • Pi.single r (v q) = Pi.single r (1 : ℂ) := by
      ext i
      simp only [Pi.smul_apply]
      by_cases hi : i = r
      · subst i; simp [Pi.single_eq_same, inv_mul_cancel₀ hvq]
      · simp [Pi.single_eq_of_ne hi]
    simpa [hEq] using hscaled
  rw [eq_top_iff]
  intro w _
  have hdecomp : (∑ r : ZMod p, Pi.single r (w r)) = w := by ext i; simp
  rw [← hdecomp]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hsmul : w r • Pi.single r (1 : ℂ) ∈ W := W.smul_mem (w r) (hbasis r)
  have hEq : w r • Pi.single r (1 : ℂ) = Pi.single r (w r) := by
    ext i
    simp only [Pi.smul_apply]
    by_cases hi : i = r
    · subst i; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hi]
  simpa [hEq] using hsmul

/-- **Schur's Trivial Commutant (`heisenbergWeyl_trivial_commutant`):**
Any operator commuting with all primitive Heisenberg–Weyl phase-point operators in prime
dimension `p` is a scalar multiple of the identity (`∃ c : ℂ, A = c • 1`). -/
theorem heisenbergWeyl_trivial_commutant (p : ℕ) [Fact p.Prime]
    (A : Matrix (ZMod p) (ZMod p) ℂ)
    (hComm : ∀ a b : ZMod p,
      A * phasePointMat (AdditivePhase.primitiveComplex p) a b =
        phasePointMat (AdditivePhase.primitiveComplex p) a b * A) :
    ∃ c : ℂ, A = c • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
  let χ := AdditivePhase.primitiveComplex p
  have hCommSpan : ∀ B : Matrix (ZMod p) (ZMod p) ℂ,
      B ∈ Submodule.span ℂ (Set.range (fun pt : ZMod p × ZMod p => phasePointMat χ pt.1 pt.2)) →
      A * B = B * A := by
    intro B hB
    refine Submodule.span_induction ?mem ?zero ?add ?smul hB
    · rintro _ ⟨⟨a, b⟩, rfl⟩; exact hComm a b
    · simp
    · intro X Y _ _ hX hY; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
    · intro c X _ hX; rw [Matrix.mul_smul, Matrix.smul_mul, hX]
  have hCommSingle : ∀ r q : ZMod p,
      A * Matrix.single r q (1 : ℂ) = Matrix.single r q (1 : ℂ) * A := by
    intro r q
    exact hCommSpan _ (matrix_single_mem_span_phasePoint χ
      (AdditivePhase.primitiveComplex_phase_injective p) r q)
  refine ⟨A 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    have h0 := congrFun (congrFun (hCommSingle 0 i) 0) i
    rw [Matrix.mul_apply, Matrix.mul_apply] at h0
    have hl : (∑ k : ZMod p, A 0 k * Matrix.single (0 : ZMod p) i (1 : ℂ) k i) = A 0 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h0'; exact absurd (Finset.mem_univ 0) h0'
    have hr : (∑ k : ZMod p, Matrix.single (0 : ZMod p) i (1 : ℂ) 0 k * A k i) = A i i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hl, hr] at h0
    simp [← h0]
  · have h0 := congrFun (congrFun (hCommSingle j j) i) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at h0
    have hl : (∑ k : ZMod p, A i k * Matrix.single j j (1 : ℂ) k j) = A i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hr : (∑ k : ZMod p, Matrix.single j j (1 : ℂ) i k * A k j) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [Ne.symm hij]
    rw [hl, hr] at h0
    simp [hij, h0]

end QuantumMultiBody
