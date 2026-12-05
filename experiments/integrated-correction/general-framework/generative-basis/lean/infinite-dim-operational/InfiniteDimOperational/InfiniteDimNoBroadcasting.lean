import InfiniteDimOperational.MeasureAndCStarBase
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# Infinite-Dimensional Quantum No-Broadcasting & Orthogonal Broadcasting Endpoint

Pillar C of `InfiniteDimOperational` (Row `WF0` / Frontier H1). Establishes the sharp
infinite-dimensional no-broadcasting theorem on arbitrary complex Hilbert spaces `H`
(explicitly instantiated on `ℓ²(ℕ, ℂ)` with its spatial composite `K := lp (fun _ : ℕ => ℓ²(ℕ, ℂ)) 2`),
paired with the exact positive orthogonal broadcasting endpoint:

1. **Vector States & Rank-One Projections (`pureState`, `rankOneProj`):**
   Pure vector states `a ↦ ⟪ψ, a ψ⟫` and rank-1 projections `P_ψ := InnerProductSpace.rankOne ℂ ψ ψ`
   with `star P_ψ = P_ψ = P_ψ * P_ψ` and `P_ψ * a * P_ψ = ⟪ψ, a ψ⟫ • P_ψ`.
2. **Unified 4-Term Algebraic Star-Projection Lower Bound (`two_proj_baseDist_lower_bound`):**
   Given two star-projections `P, Q` in ANY unital `C*`-algebra satisfying `P Q P = t • P` and
   `Q P Q = t • Q` (`0 ≤ t < 1`), the algebraic star-projection
   `E := (1 / (2 * h^2)) • (D^2 + h • D)` (`D = P - Q`, `h = √(1 - t)`) satisfies `0 ≤ E ≤ 1`
   and separates any state `ω` (`ω P = 1`) from any state `η` (`η Q = 1`) by `h = √(1 - t)`,
   yielding `√(1 - t) ≤ baseDist ω η` via `cstar_effect_diff_le_baseDist`.
3. **Coordinate-Free Pure-State Base Distance (`pureState_baseDist_eq`):**
   Proves the exact identity `baseDist (pureState ψ) (pureState φ) = √(1 - ‖⟪ψ, φ⟫‖^2)` on any
   complex Hilbert space `H` (lower bound from `two_proj_baseDist_lower_bound`, upper bound from
   the explicit 2-vector spectral split on `span {ψ, φ}`).
4. **6-Line Pure-Marginal Factorization (`pure_marginal_factorization`):**
   For ANY unital commuting `⋆`-homomorphisms `ιL : B(H) →⋆ₐ[ℂ] A₁₂`, `ιR : B →⋆ₐ[ℂ] A₁₂` and
   any positive functional `ρ` whose left marginal equals `pureState ψ`, proves
   `ρ (ιL a * ιR b) = (pureState ψ a) * ρ (ιR b)` via `p = ιL P_ψ` and Cauchy–Schwarz compression.
5. **Infinite-Dimensional No-Broadcasting (`infinite_dim_no_broadcasting`):**
   For any unit vectors `ψ, φ ∈ H` with `0 < ‖⟪ψ, φ⟫‖ < 1` and ANY unital commuting
   `(A₁₂, ιL, ιR)`, NO `PositiveContractiveMap` broadcasts both `pureState ψ` and `pureState φ`
   (`√(1 - r^4) ≤ baseDist (Φ ω_ψ) (Φ ω_φ) ≤ baseDist ω_ψ ω_φ = √(1 - r^2)`, contradicting `r^4 < r^2`).
6. **Orthogonal Broadcasting Endpoint & Concrete `ℓ²(ℕ, ℂ)` Composite:**
   - Abstract `orthogonal_broadcasting_of_product_states` via `σ ↦ (σ P_ψ).re • ρ_ψ + (σ (1 - P_ψ)).re • ρ_φ`.
   - Concrete infinite-dimensional spatial composite `L2Composite := lp (fun _ : ℕ => L2Nat) 2`
     with left action `actLeft`, swap unitary `swapU`, right action `actRight := swapU * actLeft · * swapU`,
     product states `prodState`, genuine infinite dimensionality `l2Nat_infinite_dim`, and explicit
     instantiations of BOTH `l2Nat_no_broadcasting_witness` (`e0`, `(e0 + e1) / √2`) AND
     `l2Nat_orthogonal_broadcasting_witness` (`e0`, `e1`).

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace InfiniteDimOperational

open scoped BigOperators ENNReal NNReal
open OperationalSpace OperationalSpace.InfiniteDim

universe u v w

/-! ## Section 1: Pure Vector States & Rank-One Projections -/

section HilbertOperators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded complex-linear vector functional `a ↦ ⟪x, a x⟫` on `B(H)`. -/
noncomputable def vectorFunctionalCLM (x : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => inner ℂ x (a x)
      map_add' := fun a b => by
        simp only [ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := fun c a => by
        simp only [ContinuousLinearMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    (‖x‖ ^ 2)
    (fun a => by
      change ‖inner ℂ x (a x)‖ ≤ ‖x‖ ^ 2 * ‖a‖
      calc ‖inner ℂ x (a x)‖ ≤ ‖x‖ * ‖a x‖ := norm_inner_le_norm x (a x)
        _ ≤ ‖x‖ * (‖a‖ * ‖x‖) := mul_le_mul_of_nonneg_left (a.le_opNorm x) (norm_nonneg x)
        _ = ‖x‖ ^ 2 * ‖a‖ := by ring)

omit [CompleteSpace H] in
theorem vectorFunctionalCLM_apply (x : H) (a : H →L[ℂ] H) :
    vectorFunctionalCLM x a = inner ℂ x (a x) :=
  rfl

theorem vectorFunctionalCLM_isPositive (x : H) :
    IsPositiveFunctional (vectorFunctionalCLM x) := by
  intro a ha
  obtain ⟨b, rfl⟩ := (isCStarNonneg_iff_exists_star_mul_self a).mp ha
  have hval : vectorFunctionalCLM x (star b * b) = ((‖b x‖ ^ 2 : ℝ) : ℂ) := by
    rw [vectorFunctionalCLM_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

/-- Vector functional embedded in `CStarHermSpan (H →L[ℂ] H)`. -/
noncomputable def vectorFunctional (x : H) : CStarHermSpan (H →L[ℂ] H) :=
  CStarHermSpan.ofPositive (vectorFunctionalCLM x) (vectorFunctionalCLM_isPositive x)

theorem vectorFunctional_apply (x : H) (a : H →L[ℂ] H) :
    (vectorFunctional x).1 a = inner ℂ x (a x) :=
  rfl

theorem vectorFunctional_trace (x : H) :
    (cstarBaseNormSpace (H →L[ℂ] H)).trace (vectorFunctional x) = ‖x‖ ^ 2 := by
  change (inner ℂ x ((1 : H →L[ℂ] H) x)).re = ‖x‖ ^ 2
  rw [ContinuousLinearMap.one_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- Pure vector state `a ↦ ⟪ψ, a ψ⟫` for a unit vector `‖ψ‖ = 1`, as a normalized `State`. -/
noncomputable def pureState (ψ : H) (hψ : ‖ψ‖ = 1) :
    State (cstarBaseNormSpace (H →L[ℂ] H)) where
  val := vectorFunctional ψ
  pos := vectorFunctionalCLM_isPositive ψ
  unit_one := by
    rw [vectorFunctional_trace, hψ, one_pow]

/-- Rank-one projection `P_ψ := InnerProductSpace.rankOne ℂ ψ ψ` on `H`. -/
noncomputable def rankOneProj (ψ : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ ψ ψ

omit [CompleteSpace H] in
theorem rankOneProj_apply (ψ x : H) :
    rankOneProj ψ x = inner ℂ ψ x • ψ :=
  rfl

theorem star_rankOneProj (ψ : H) :
    star (rankOneProj ψ) = rankOneProj ψ := by
  rw [ContinuousLinearMap.star_eq_adjoint, rankOneProj, InnerProductSpace.adjoint_rankOne]

omit [CompleteSpace H] in
theorem rankOneProj_mul_self {ψ : H} (hψ : ‖ψ‖ = 1) :
    rankOneProj ψ * rankOneProj ψ = rankOneProj ψ := by
  ext x
  rw [ContinuousLinearMap.mul_apply, rankOneProj_apply, rankOneProj_apply,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

omit [CompleteSpace H] in
theorem rankOneProj_sandwich (ψ : H) (a : H →L[ℂ] H) :
    rankOneProj ψ * a * rankOneProj ψ = inner ℂ ψ (a ψ) • rankOneProj ψ := by
  ext x
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply, rankOneProj_apply, rankOneProj_apply,
    map_smul, inner_smul_right, mul_comm, smul_smul]

theorem vectorFunctional_rankOneProj (ψ φ : H) :
    (vectorFunctional ψ).1 (rankOneProj φ) = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [vectorFunctional_apply, rankOneProj_apply, inner_smul_right, ← inner_conj_symm φ ψ,
    mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem vectorFunctional_rankOneProj_self {ψ : H} (hψ : ‖ψ‖ = 1) :
    (vectorFunctional ψ).1 (rankOneProj ψ) = 1 := by
  rw [vectorFunctional_apply, rankOneProj_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem rankOneProj_triple (ψ φ : H) :
    rankOneProj ψ * rankOneProj φ * rankOneProj ψ =
      ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) • rankOneProj ψ := by
  rw [rankOneProj_sandwich, ← vectorFunctional_apply, vectorFunctional_rankOneProj]

end HilbertOperators

/-! ## Section 2: Unified 4-Term Algebraic Star-Projection Separation Lemma -/

/-- **Algebraic Star-Projection Effect & Base-Distance Lower Bound (`two_proj_baseDist_lower_bound`):**
In ANY unital `C*`-algebra `A`, if star-projections `P, Q` satisfy `P * Q * P = t • P` and
`Q * P * Q = t • Q` for `0 ≤ t < 1`, then the 4-term algebraic star-projection
`E := (1 / (2 * h^2)) • (D^2 + h • D)` (`D = P - Q`, `h = √(1 - t)`) satisfies `0 ≤ E ≤ 1` and
separates any positive normalized functional `ω` (`ω P = 1`) from any positive normalized
functional `η` (`η Q = 1`) by `h = √(1 - t)`, proving `√(1 - t) ≤ baseDist ω η`. -/
theorem two_proj_baseDist_lower_bound {A : Type u} [CStarAlgebra A]
    {P Q : A} (hP_star : star P = P) (hP_idem : P * P = P)
    (hQ_star : star Q = Q) (hQ_idem : Q * Q = Q)
    {t : ℝ} (ht1 : t < 1)
    (hPQP : P * Q * P = (t : ℂ) • P) (hQPQ : Q * P * Q = (t : ℂ) • Q)
    {ω η : CStarHermSpan A}
    (hω_pos : IsPositiveFunctional ω.1) (hη_pos : IsPositiveFunctional η.1)
    (hω_tr : ω.1 1 = 1) (hη_tr : η.1 1 = 1)
    (hωP : ω.1 P = 1) (hηQ : η.1 Q = 1) :
    Real.sqrt (1 - t) ≤ (cstarBaseNormSpace A).baseDist ω η := by
  set D : A := P - Q
  set h : ℝ := Real.sqrt (1 - t)
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hh_pos : 0 < h := Real.sqrt_pos.mpr h1mt_pos
  have hh_sq : h ^ 2 = 1 - t := Real.sq_sqrt h1mt_pos.le
  have h2h2_ne : (2 * h ^ 2 : ℝ) ≠ 0 := by positivity
  have hD_star : star D = D := by
    dsimp only [D]
    rw [star_sub, hP_star, hQ_star]
  have hD2 : D * D = P + Q - P * Q - Q * P := by
    dsimp only [D]
    rw [sub_mul, mul_sub, mul_sub, hP_idem, hQ_idem]
    abel
  have hD3 : D * D * D = ((h ^ 2 : ℝ) : ℂ) • D := by
    rw [hD2]
    calc (P + Q - P * Q - Q * P) * (P - Q)
        = (P * P - P * Q) + (Q * P - Q * Q) - (P * Q * P - P * Q * Q) -
            (Q * P * P - Q * P * Q) := by
          simp only [sub_mul, add_mul, mul_sub]
          abel
      _ = (P - P * Q) + (Q * P - Q) - ((t : ℂ) • P - P * Q) - (Q * P - (t : ℂ) • Q) := by
          rw [hP_idem, hQ_idem, hPQP, hQPQ, mul_assoc P Q Q, hQ_idem, mul_assoc Q P P, hP_idem]
      _ = (P - (t : ℂ) • P) - (Q - (t : ℂ) • Q) := by abel
      _ = ((1 - t : ℝ) : ℂ) • (P - Q) := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
          abel
      _ = ((h ^ 2 : ℝ) : ℂ) • D := by rw [← hh_sq]
  have hD4 : (D * D) * (D * D) = ((h ^ 2 : ℝ) : ℂ) • (D * D) := by
    calc (D * D) * (D * D) = (D * D * D) * D := by rw [← mul_assoc]
      _ = (((h ^ 2 : ℝ) : ℂ) • D) * D := by rw [hD3]
      _ = ((h ^ 2 : ℝ) : ℂ) • (D * D) := smul_mul_assoc _ _ _
  set α : ℝ := 1 / (2 * h ^ 2)
  set E : A := (α : ℂ) • (D * D + (h : ℂ) • D)
  have hE_star : star E = E := by
    dsimp only [E]
    rw [star_smul, star_add, star_mul, star_smul, hD_star, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have hE_idem : E * E = E := by
    dsimp only [E]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hProd : (D * D + (h : ℂ) • D) * (D * D + (h : ℂ) • D) =
        ((2 * h ^ 2 : ℝ) : ℂ) • (D * D + (h : ℂ) • D) := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_smul, hD4, hD3, ← mul_assoc D D D, hD3, smul_smul]
      have h1 : (h : ℂ) * ((h ^ 2 : ℝ) : ℂ) = ((h ^ 3 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; ring
      have h2 : (h : ℂ) * (h : ℂ) = ((h ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, sq]
      rw [h1, h2]
      calc ((h ^ 2 : ℝ) : ℂ) • (D * D) + ((h ^ 3 : ℝ) : ℂ) • D +
            (((h ^ 3 : ℝ) : ℂ) • D + ((h ^ 2 : ℝ) : ℂ) • (D * D))
          = (((h ^ 2 : ℝ) : ℂ) + ((h ^ 2 : ℝ) : ℂ)) • (D * D) +
              (((h ^ 3 : ℝ) : ℂ) + ((h ^ 3 : ℝ) : ℂ)) • D := by
            rw [add_smul, add_smul]; abel
        _ = ((2 * h ^ 2 : ℝ) : ℂ) • (D * D) + (((2 * h ^ 2 : ℝ) : ℂ) * (h : ℂ)) • D := by
            congr 1
            · congr 1; push_cast; ring
            · congr 1; push_cast; ring
        _ = ((2 * h ^ 2 : ℝ) : ℂ) • (D * D + (h : ℂ) • D) := by
            rw [smul_add, smul_smul]
    rw [hProd, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    dsimp only [α]
    field_simp [h2h2_ne]
  have hE0 : IsCStarNonneg E := by
    have hEq : E = star E * E := by rw [hE_star, hE_idem]
    rw [hEq]
    exact isCStarNonneg_star_mul_self E
  have hE1 : IsCStarLE E 1 := by
    rw [isCStarLE_iff_sub_nonneg]
    have hEq : (1 : A) - E = star (1 - E) * (1 - E) := by
      simp only [star_sub, star_one, hE_star, sub_mul, mul_sub, one_mul, mul_one, hE_idem]
      abel
    rw [hEq]
    exact isCStarNonneg_star_mul_self (1 - E)
  have hPDP : P * D * P = ((h ^ 2 : ℝ) : ℂ) • P := by
    dsimp only [D]
    rw [mul_sub, sub_mul, hP_idem, hP_idem, hPQP]
    calc P - (t : ℂ) • P = (1 : ℂ) • P - (t : ℂ) • P := by rw [one_smul]
      _ = ((1 - t : ℝ) : ℂ) • P := by rw [← sub_smul, Complex.ofReal_sub, Complex.ofReal_one]
      _ = ((h ^ 2 : ℝ) : ℂ) • P := by rw [← hh_sq]
  have hPD2P : P * (D * D) * P = ((h ^ 2 : ℝ) : ℂ) • P := by
    rw [hD2]
    calc P * (P + Q - P * Q - Q * P) * P
        = P * P * P + P * Q * P - P * (P * Q) * P - P * (Q * P) * P := by
          simp only [mul_add, mul_sub, add_mul, sub_mul]
      _ = P + (t : ℂ) • P - (t : ℂ) • P - (t : ℂ) • P := by
          rw [hP_idem, hP_idem, hPQP, ← mul_assoc P P Q, hP_idem, hPQP,
            ← mul_assoc P Q P, hPQP, smul_mul_assoc, hP_idem]
      _ = P - (t : ℂ) • P := by abel
      _ = ((h ^ 2 : ℝ) : ℂ) • P := by
          rw [hh_sq, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hQDQ : Q * D * Q = (-((h ^ 2 : ℝ) : ℂ)) • Q := by
    dsimp only [D]
    rw [mul_sub, sub_mul, hQ_idem, hQ_idem, hQPQ]
    calc (t : ℂ) • Q - Q = (t : ℂ) • Q - (1 : ℂ) • Q := by rw [one_smul]
      _ = (-((1 - t : ℝ) : ℂ)) • Q := by
          rw [← sub_smul, Complex.ofReal_sub, Complex.ofReal_one, neg_sub]
      _ = (-((h ^ 2 : ℝ) : ℂ)) • Q := by rw [← hh_sq]
  have hQD2Q : Q * (D * D) * Q = ((h ^ 2 : ℝ) : ℂ) • Q := by
    rw [hD2]
    calc Q * (P + Q - P * Q - Q * P) * Q
        = Q * P * Q + Q * Q * Q - Q * (P * Q) * Q - Q * (Q * P) * Q := by
          simp only [mul_add, mul_sub, add_mul, sub_mul]
      _ = (t : ℂ) • Q + Q - (t : ℂ) • Q - (t : ℂ) • Q := by
          rw [hQ_idem, hQ_idem, hQPQ, ← mul_assoc Q P Q, hQPQ, smul_mul_assoc, hQ_idem,
            ← mul_assoc Q Q P, hQ_idem, hQPQ]
      _ = Q - (t : ℂ) • Q := by abel
      _ = ((h ^ 2 : ℝ) : ℂ) • Q := by
          rw [hh_sq, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hPEP : P * E * P = (((1 + h) / 2 : ℝ) : ℂ) • P := by
    dsimp only [E]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      hPD2P, hPDP, smul_smul, ← add_smul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    dsimp only [α]
    field_simp [h2h2_ne]
  have hQEQ : Q * E * Q = (((1 - h) / 2 : ℝ) : ℂ) • Q := by
    dsimp only [E]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      hQD2Q, hQDQ, smul_smul, ← add_smul, smul_smul]
    congr 1
    rw [mul_neg, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add,
      ← Complex.ofReal_mul]
    congr 1
    dsimp only [α]
    field_simp [h2h2_ne]
    ring
  have hω_1mP : (ω.1 (1 - P)).re = 0 := by
    rw [map_sub, hω_tr, hωP, sub_self, Complex.zero_re]
  have hη_1mQ : (η.1 (1 - Q)).re = 0 := by
    rw [map_sub, hη_tr, hηQ, sub_self, Complex.zero_re]
  have hωE : ω.1 E = (((1 + h) / 2 : ℝ) : ℂ) := by
    rw [positive_functional_compress_of_proj_eq_one hω_pos hP_star hP_idem hω_1mP E,
      hPEP, map_smul, hωP, smul_eq_mul, mul_one]
  have hηE : η.1 E = (((1 - h) / 2 : ℝ) : ℂ) := by
    rw [positive_functional_compress_of_proj_eq_one hη_pos hQ_star hQ_idem hη_1mQ E,
      hQEQ, map_smul, hηQ, smul_eq_mul, mul_one]
  have hTrEq : (cstarBaseNormSpace A).trace ω = (cstarBaseNormSpace A).trace η := by
    change (ω.1 1).re = (η.1 1).re
    rw [hω_tr, hη_tr]
  have hBound := (cstar_effect_diff_le_baseDist hE0 hE1 hTrEq).1
  rw [hωE, hηE, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hBound
  have hDiff : (1 + h) / 2 - (1 - h) / 2 = h := by ring
  rw [hDiff, abs_of_pos hh_pos] at hBound
  exact hBound

/-! ## Section 3: Coordinate-Free Pure-State Base Distance -/

/-- **Coordinate-Free Pure-State Base Distance (`pureState_baseDist_eq`):**
On ANY complex Hilbert space `H`, for any unit vectors `ψ, φ ∈ H`, the operational base distance
between `pureState ψ` and `pureState φ` equals `Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2)`. -/
theorem pureState_baseDist_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (cstarBaseNormSpace (H →L[ℂ] H)).baseDist (vectorFunctional ψ) (vectorFunctional φ) =
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  set c : ℂ := inner ℂ ψ φ
  set r : ℝ := ‖c‖
  have hr0 : 0 ≤ r := norm_nonneg c
  have hr1 : r ≤ 1 := by
    calc r = ‖inner ℂ ψ φ‖ := rfl
      _ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  rcases eq_or_lt_of_le hr1 with hr_eq1 | hr_lt1
  · -- Case `‖⟪ψ, φ⟫‖ = 1`: `φ = c • ψ`, so pure states coincide and distance is `0`
    have hdiff_sq : ‖φ - c • ψ‖ ^ 2 = 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hφ, hψ]
      have hφψ : inner ℂ φ ψ = starRingEnd ℂ c := (inner_conj_symm φ ψ).symm
      have hcc : starRingEnd ℂ c * c = ((r ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcc' : c * starRingEnd ℂ c = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hφψ, RCLike.ofReal_one, one_pow, mul_one, hcc', hcc, hr_eq1]
      simp
    have hφ_eq : φ = c • ψ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have hstate_eq : vectorFunctional ψ = vectorFunctional φ := by
      apply CStarHermSpan.ext
      ext a
      rw [vectorFunctional_apply, vectorFunctional_apply, hφ_eq, map_smul, inner_smul_left,
        inner_smul_right, ← mul_assoc]
      have hcc : starRingEnd ℂ c * c = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        change ((r ^ 2 : ℝ) : ℂ) = 1
        rw [hr_eq1]
        norm_num
      rw [hcc, one_mul]
    rw [hstate_eq, (cstarBaseNormSpace (H →L[ℂ] H)).baseDist_self, hr_eq1]
    simp
  · -- Case `‖⟪ψ, φ⟫‖ < 1`: combine `two_proj_baseDist_lower_bound` with 2-vector spectral split
    apply le_antisymm
    · -- Upper bound via explicit 2-vector spectral decomposition on `span {ψ, φ}`
      let u : ℂ := if c = 0 then 1 else star c / (r : ℂ)
      have hu_sq : star u * u = 1 := by
        by_cases hc : c = 0
        · simp [u, hc]
        · have hr_pos : 0 < r := norm_pos_iff.mpr hc
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          have hcc : c * star c = ((r ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          dsimp only [u]
          rw [if_neg hc, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
          calc (c / (r : ℂ)) * (star c / (r : ℂ))
              = (c * star c) / ((r : ℂ) * (r : ℂ)) := by ring
            _ = ((r : ℂ) * (r : ℂ)) / ((r : ℂ) * (r : ℂ)) := by rw [hcc, sq, Complex.ofReal_mul]
            _ = 1 := div_self (mul_ne_zero hr_ne hr_ne)
      let φ' : H := u • φ
      have hφ'_eq : vectorFunctional φ' = vectorFunctional φ := by
        apply CStarHermSpan.ext
        ext a
        rw [vectorFunctional_apply, vectorFunctional_apply]
        dsimp only [φ']
        rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
        have hu_sq' : starRingEnd ℂ u * u = 1 := hu_sq
        rw [hu_sq', one_mul]
      have hφ'_norm : ‖φ'‖ = 1 := by
        have hsq : ‖φ'‖ ^ 2 = 1 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
          dsimp only [φ']
          rw [inner_smul_left, inner_smul_right, ← mul_assoc]
          have hu_sq' : starRingEnd ℂ u * u = 1 := hu_sq
          rw [hu_sq', one_mul, inner_self_eq_norm_sq, hφ, one_pow]
        nlinarith [norm_nonneg φ']
      have hψφ' : inner ℂ ψ φ' = (r : ℂ) := by
        dsimp only [φ', u]
        rw [inner_smul_right]
        by_cases hc : c = 0
        · simp [c, r, hc]
        · have hr_pos : 0 < r := norm_pos_iff.mpr hc
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          have hcc : star c * c = ((r ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [if_neg hc]
          calc (star c / (r : ℂ)) * inner ℂ ψ φ
              = (star c * c) / (r : ℂ) := by simp only [c, div_mul_eq_mul_div]
            _ = ((r : ℂ) * (r : ℂ)) / (r : ℂ) := by rw [hcc, sq, Complex.ofReal_mul]
            _ = (r : ℂ) := mul_div_cancel_right₀ _ hr_ne
      have hφ'ψ : inner ℂ φ' ψ = (r : ℂ) := by
        rw [← inner_conj_symm, hψφ', Complex.conj_ofReal]
      set h : ℝ := Real.sqrt (1 - r ^ 2)
      have hh0 : 0 ≤ h := Real.sqrt_nonneg _
      set s₁ : ℝ := Real.sqrt (2 * (1 + r))
      set s₂ : ℝ := Real.sqrt (2 * (1 - r))
      have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by linarith)
      have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by linarith)
      have hs₁_sq : s₁ ^ 2 = 2 * (1 + r) := Real.sq_sqrt (by linarith)
      have hs₂_sq : s₂ ^ 2 = 2 * (1 - r) := Real.sq_sqrt (by linarith)
      have hs₁s₂ : s₁ * s₂ = 2 * h := by
        dsimp only [s₁, s₂, h]
        rw [← Real.sqrt_mul (by linarith : 0 ≤ 2 * (1 + r))]
        have halg : 2 * (1 + r) * (2 * (1 - r)) = 2 ^ 2 * (1 - r ^ 2) := by ring
        rw [halg, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      let ePlus : H := ((s₁⁻¹ : ℝ) : ℂ) • (ψ + φ')
      let eMinus : H := ((s₂⁻¹ : ℝ) : ℂ) • (ψ - φ')
      have hePlus_norm : inner ℂ ePlus ePlus = 1 := by
        dsimp only [ePlus]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_add_right,
          inner_add_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ, hφ'_norm,
          RCLike.ofReal_one, hψφ', hφ'ψ]
        have hsum : (1 : ℂ) ^ 2 + (r : ℂ) + ((r : ℂ) + (1 : ℂ) ^ 2) =
            ((2 * (1 + r) : ℝ) : ℂ) := by push_cast; ring
        rw [hsum, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hcalc : s₁⁻¹ * s₁⁻¹ * (2 * (1 + r)) = 1 := by
          rw [← hs₁_sq]
          field_simp [hs₁_pos.ne']
        rw [hcalc, Complex.ofReal_one]
      have heMinus_norm : inner ℂ eMinus eMinus = 1 := by
        dsimp only [eMinus]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left, inner_sub_right,
          inner_sub_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ, hφ'_norm,
          RCLike.ofReal_one, hψφ', hφ'ψ]
        have hsum : (1 : ℂ) ^ 2 - (r : ℂ) - ((r : ℂ) - (1 : ℂ) ^ 2) =
            ((2 * (1 - r) : ℝ) : ℂ) := by push_cast; ring
        rw [hsum, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hcalc : s₂⁻¹ * s₂⁻¹ * (2 * (1 - r)) = 1 := by
          rw [← hs₂_sq]
          field_simp [hs₂_pos.ne']
        rw [hcalc, Complex.ofReal_one]
      have he_orth : inner ℂ ePlus eMinus = 0 := by
        dsimp only [ePlus, eMinus]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_sub_right,
          inner_sub_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ, hφ'_norm,
          RCLike.ofReal_one, hψφ', hφ'ψ]
        ring
      have he_orth' : inner ℂ eMinus ePlus = 0 := by
        rw [← inner_conj_symm, he_orth, map_zero]
      have hψ_decomp : ψ = ((s₁ / 2 : ℝ) : ℂ) • ePlus + ((s₂ / 2 : ℝ) : ℂ) • eMinus := by
        dsimp only [ePlus, eMinus]
        rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have h1 : s₁ / 2 * s₁⁻¹ = 1 / 2 := by field_simp [hs₁_pos.ne']
        have h2 : s₂ / 2 * s₂⁻¹ = 1 / 2 := by field_simp [hs₂_pos.ne']
        rw [h1, h2, smul_add, smul_sub]
        have hhalf : (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; norm_num
        calc ψ = (1 : ℂ) • ψ := (one_smul ℂ ψ).symm
          _ = (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • ψ := by rw [hhalf]
          _ = ((1 / 2 : ℝ) : ℂ) • ψ + ((1 / 2 : ℝ) : ℂ) • φ' +
                (((1 / 2 : ℝ) : ℂ) • ψ - ((1 / 2 : ℝ) : ℂ) • φ') := by
              rw [add_smul]; abel
      have hφ'_decomp : φ' = ((s₁ / 2 : ℝ) : ℂ) • ePlus - ((s₂ / 2 : ℝ) : ℂ) • eMinus := by
        dsimp only [ePlus, eMinus]
        rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have h1 : s₁ / 2 * s₁⁻¹ = 1 / 2 := by field_simp [hs₁_pos.ne']
        have h2 : s₂ / 2 * s₂⁻¹ = 1 / 2 := by field_simp [hs₂_pos.ne']
        rw [h1, h2, smul_add, smul_sub]
        have hhalf : (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; norm_num
        calc φ' = (1 : ℂ) • φ' := (one_smul ℂ φ').symm
          _ = (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • φ' := by rw [hhalf]
          _ = ((1 / 2 : ℝ) : ℂ) • ψ + ((1 / 2 : ℝ) : ℂ) • φ' -
                (((1 / 2 : ℝ) : ℂ) • ψ - ((1 / 2 : ℝ) : ℂ) • φ') := by
              rw [add_smul]; abel
      let wPlus : H := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ePlus + eMinus)
      let wMinus : H := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ePlus - eMinus)
      have hwPlus_norm : ‖wPlus‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
        dsimp only [wPlus]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_add_right,
          inner_add_right, hePlus_norm, heMinus_norm, he_orth, he_orth']
        have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
          rw [← mul_inv, Real.mul_self_sqrt zero_le_two, inv_mul_cancel₀ two_ne_zero]
        have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + 0 + (0 + 1))) =
            (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hC, h2, Complex.ofReal_one, RCLike.one_re]
      have hwMinus_norm : ‖wMinus‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
        dsimp only [wMinus]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left, inner_sub_right,
          inner_sub_right, hePlus_norm, heMinus_norm, he_orth, he_orth']
        have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
          rw [← mul_inv, Real.mul_self_sqrt zero_le_two, inv_mul_cancel₀ two_ne_zero]
        have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - 0 - (0 - 1))) =
            (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hC, h2, Complex.ofReal_one, RCLike.one_re]
      have hSplit : vectorFunctional ψ - vectorFunctional φ =
          h • vectorFunctional wPlus - h • vectorFunctional wMinus := by
        rw [← hφ'_eq]
        apply CStarHermSpan.ext
        ext a
        change inner ℂ ψ (a ψ) - inner ℂ φ' (a φ') =
          (h : ℂ) * inner ℂ wPlus (a wPlus) - (h : ℂ) * inner ℂ wMinus (a wMinus)
        have hL : inner ℂ ψ (a ψ) - inner ℂ φ' (a φ') =
            (h : ℂ) * (inner ℂ ePlus (a eMinus) + inner ℂ eMinus (a ePlus)) := by
          conv_lhs => rw [hψ_decomp, hφ'_decomp]
          simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
            inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal]
          have hcoeff : ((s₁ / 2 : ℝ) : ℂ) * ((s₂ / 2 : ℝ) : ℂ) * 2 = (h : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
            congr 1
            linarith [hs₁s₂]
          calc _ = (((s₁ / 2 : ℝ) : ℂ) * ((s₂ / 2 : ℝ) : ℂ) * 2) *
                (inner ℂ ePlus (a eMinus) + inner ℂ eMinus (a ePlus)) := by ring
            _ = (h : ℂ) * (inner ℂ ePlus (a eMinus) + inner ℂ eMinus (a ePlus)) := by rw [hcoeff]
        have hR : inner ℂ wPlus (a wPlus) - inner ℂ wMinus (a wMinus) =
            inner ℂ ePlus (a eMinus) + inner ℂ eMinus (a ePlus) := by
          dsimp only [wPlus, wMinus]
          simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
            inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal]
          have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
            have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
              rw [← mul_inv, Real.mul_self_sqrt zero_le_two, inv_mul_cancel₀ two_ne_zero]
            rw [hreal, Complex.ofReal_one]
          calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) *
                (inner ℂ ePlus (a eMinus) + inner ℂ eMinus (a ePlus)) := by ring
            _ = inner ℂ ePlus (a eMinus) + inner ℂ eMinus (a ePlus) := by rw [h2, one_mul]
        rw [hL, ← mul_sub, hR]
      unfold BaseNormSpace.baseDist
      have hpCone : (cstarBaseNormSpace (H →L[ℂ] H)).cone (h • vectorFunctional wPlus) :=
        isPositiveFunctional_smul_real hh0 (vectorFunctionalCLM_isPositive wPlus)
      have hqCone : (cstarBaseNormSpace (H →L[ℂ] H)).cone (h • vectorFunctional wMinus) :=
        isPositiveFunctional_smul_real hh0 (vectorFunctionalCLM_isPositive wMinus)
      have hle := (cstarBaseNormSpace (H →L[ℂ] H)).baseSeminorm_le_of_split hpCone hqCone hSplit
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        vectorFunctional_trace, vectorFunctional_trace, hwPlus_norm, hwMinus_norm] at hle
      linarith
    · -- Lower bound via `two_proj_baseDist_lower_bound` on `P_ψ, P_φ`
      have ht1 : r ^ 2 < 1 := by nlinarith
      exact two_proj_baseDist_lower_bound
        (star_rankOneProj ψ) (rankOneProj_mul_self hψ)
        (star_rankOneProj φ) (rankOneProj_mul_self hφ)
        ht1
        (rankOneProj_triple ψ φ)
        (by
          have hsymm : ‖inner ℂ φ ψ‖ = r := by
            rw [← inner_conj_symm, RCLike.norm_conj]
          simpa only [hsymm] using rankOneProj_triple φ ψ)
        (vectorFunctionalCLM_isPositive ψ) (vectorFunctionalCLM_isPositive φ)
        (by rw [vectorFunctional_apply, ContinuousLinearMap.one_apply,
          inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow])
        (by rw [vectorFunctional_apply, ContinuousLinearMap.one_apply,
          inner_self_eq_norm_sq_to_K, hφ, RCLike.ofReal_one, one_pow])
        (vectorFunctional_rankOneProj_self hψ) (vectorFunctional_rankOneProj_self hφ)

/-! ## Section 4: 6-Line Pure-Marginal Factorization & Infinite-Dimensional No-Broadcasting -/

/-- **6-Line Pure-Marginal Factorization (`pure_marginal_factorization`):**
For ANY complex Hilbert space `H`, unit vector `ψ ∈ H`, unital `C*`-algebras `B` and `A₁₂`,
commuting unital `⋆`-homomorphisms `ιL : B(H) →⋆ₐ[ℂ] A₁₂` and `ιR : B →⋆ₐ[ℂ] A₁₂`, and ANY
positive functional `ρ` on `A₁₂` whose left marginal coincides with `vectorFunctional ψ`,
every product observable factorizes: `ρ (ιL a * ιR b) = (vectorFunctional ψ a) * ρ (ιR b)`. -/
theorem pure_marginal_factorization {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : Type w} {A₁₂ : Type v} [CStarAlgebra B] [CStarAlgebra A₁₂]
    {ψ : H} (hψ : ‖ψ‖ = 1)
    (ιL : (H →L[ℂ] H) →⋆ₐ[ℂ] A₁₂) (ιR : B →⋆ₐ[ℂ] A₁₂)
    (hComm : ∀ (a : H →L[ℂ] H) (b : B), ιL a * ιR b = ιR b * ιL a)
    {ρ : CStarHermSpan A₁₂} (hρ_pos : IsPositiveFunctional ρ.1)
    (hMargL : ∀ a : H →L[ℂ] H, ρ.1 (ιL a) = (vectorFunctional ψ).1 a)
    (a : H →L[ℂ] H) (b : B) :
    ρ.1 (ιL a * ιR b) = (vectorFunctional ψ).1 a * ρ.1 (ιR b) := by
  let p : A₁₂ := ιL (rankOneProj ψ)
  have hp_star : star p = p := by rw [← map_star, star_rankOneProj]
  have hp_idem : p * p = p := by rw [← map_mul, rankOneProj_mul_self hψ]
  have h1mp : (ρ.1 (1 - p)).re = 0 := by
    have hEq : (1 : A₁₂) - p = ιL (1 - rankOneProj ψ) := by rw [map_sub, map_one]
    rw [hEq, hMargL, map_sub, vectorFunctional_rankOneProj_self hψ,
      vectorFunctional_apply, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hψ,
      RCLike.ofReal_one, one_pow, sub_self, Complex.zero_re]
  have hComp1 := positive_functional_compress_of_proj_eq_one hρ_pos hp_star hp_idem h1mp (ιL a * ιR b)
  have hComp2 := positive_functional_compress_of_proj_eq_one hρ_pos hp_star hp_idem h1mp (ιR b)
  have hMiddle : p * (ιL a * ιR b) * p = (vectorFunctional ψ).1 a • (p * ιR b * p) := by
    calc p * (ιL a * ιR b) * p
        = (p * ιL a) * (ιR b * p) := by simp only [mul_assoc]
      _ = (p * ιL a) * (p * ιR b) := by rw [← hComm (rankOneProj ψ) b]
      _ = (p * ιL a * p) * ιR b := by simp only [mul_assoc]
      _ = ιL (rankOneProj ψ * a * rankOneProj ψ) * ιR b := by simp only [p, map_mul]
      _ = ιL ((vectorFunctional ψ).1 a • rankOneProj ψ) * ιR b := by rw [rankOneProj_sandwich]; rfl
      _ = (vectorFunctional ψ).1 a • (p * ιR b) := by rw [map_smul, smul_mul_assoc]
      _ = (vectorFunctional ψ).1 a • (p * p * ιR b) := by rw [hp_idem]
      _ = (vectorFunctional ψ).1 a • (p * ιR b * p) := by
          conv_lhs => rw [mul_assoc, hComm (rankOneProj ψ) b, ← mul_assoc]
  rw [hComp1, hMiddle, map_smul, smul_eq_mul, ← hComp2]

/-- **Infinite-Dimensional Quantum No-Broadcasting Theorem (`infinite_dim_no_broadcasting`):**
On ANY complex Hilbert space `H`, for any two non-orthogonal, non-identical unit vectors `ψ, φ ∈ H`
(`0 < ‖inner ℂ ψ φ‖ < 1`), and ANY unital `C*`-algebra `A₁₂` carrying commuting local embeddings
`ιL, ιR : B(H) →⋆ₐ[ℂ] A₁₂`, there is NO positive trace-nonincreasing linear map
`Φ : PositiveContractiveMap (cstarBaseNormSpace (H →L[ℂ] H)) (cstarBaseNormSpace A₁₂)` broadcasting
both `vectorFunctional ψ` and `vectorFunctional φ`. -/
theorem infinite_dim_no_broadcasting {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A₁₂ : Type v} [CStarAlgebra A₁₂]
    {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hOverlapPos : 0 < ‖inner ℂ ψ φ‖) (hOverlapLtOne : ‖inner ℂ ψ φ‖ < 1)
    (ιL ιR : (H →L[ℂ] H) →⋆ₐ[ℂ] A₁₂)
    (hComm : ∀ a b : H →L[ℂ] H, ιL a * ιR b = ιR b * ιL a) :
    ¬ ∃ Φ : PositiveContractiveMap (cstarBaseNormSpace (H →L[ℂ] H)) (cstarBaseNormSpace A₁₂),
        (∀ a : H →L[ℂ] H, (Φ.map (vectorFunctional ψ)).1 (ιL a) = (vectorFunctional ψ).1 a) ∧
        (∀ a : H →L[ℂ] H, (Φ.map (vectorFunctional ψ)).1 (ιR a) = (vectorFunctional ψ).1 a) ∧
        (∀ a : H →L[ℂ] H, (Φ.map (vectorFunctional φ)).1 (ιL a) = (vectorFunctional φ).1 a) ∧
        (∀ a : H →L[ℂ] H, (Φ.map (vectorFunctional φ)).1 (ιR a) = (vectorFunctional φ).1 a) := by
  rintro ⟨Φ, hLψ, hRψ, hLφ, hRφ⟩
  set r : ℝ := ‖inner ℂ ψ φ‖
  set P : A₁₂ := ιL (rankOneProj ψ) * ιR (rankOneProj ψ)
  set Q : A₁₂ := ιL (rankOneProj φ) * ιR (rankOneProj φ)
  have hP_star : star P = P := by
    dsimp only [P]
    rw [star_mul, ← map_star, ← map_star, star_rankOneProj, ← hComm]
  have hP_idem : P * P = P := by
    dsimp only [P]
    calc (ιL (rankOneProj ψ) * ιR (rankOneProj ψ)) * (ιL (rankOneProj ψ) * ιR (rankOneProj ψ))
        = ιL (rankOneProj ψ) * (ιR (rankOneProj ψ) * ιL (rankOneProj ψ)) * ιR (rankOneProj ψ) := by
          simp only [mul_assoc]
      _ = ιL (rankOneProj ψ) * (ιL (rankOneProj ψ) * ιR (rankOneProj ψ)) * ιR (rankOneProj ψ) := by
          rw [← hComm]
      _ = (ιL (rankOneProj ψ) * ιL (rankOneProj ψ)) * (ιR (rankOneProj ψ) * ιR (rankOneProj ψ)) := by
          simp only [mul_assoc]
      _ = P := by rw [← map_mul, ← map_mul, rankOneProj_mul_self hψ]
  have hQ_star : star Q = Q := by
    dsimp only [Q]
    rw [star_mul, ← map_star, ← map_star, star_rankOneProj, ← hComm]
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]
    calc (ιL (rankOneProj φ) * ιR (rankOneProj φ)) * (ιL (rankOneProj φ) * ιR (rankOneProj φ))
        = ιL (rankOneProj φ) * (ιR (rankOneProj φ) * ιL (rankOneProj φ)) * ιR (rankOneProj φ) := by
          simp only [mul_assoc]
      _ = ιL (rankOneProj φ) * (ιL (rankOneProj φ) * ιR (rankOneProj φ)) * ιR (rankOneProj φ) := by
          rw [← hComm]
      _ = (ιL (rankOneProj φ) * ιL (rankOneProj φ)) * (ιR (rankOneProj φ) * ιR (rankOneProj φ)) := by
          simp only [mul_assoc]
      _ = Q := by rw [← map_mul, ← map_mul, rankOneProj_mul_self hφ]
  have hPQP : P * Q * P = ((r ^ 4 : ℝ) : ℂ) • P := by
    dsimp only [P, Q]
    calc (ιL (rankOneProj ψ) * ιR (rankOneProj ψ)) *
          (ιL (rankOneProj φ) * ιR (rankOneProj φ)) *
          (ιL (rankOneProj ψ) * ιR (rankOneProj ψ))
        = (ιL (rankOneProj ψ) * ιL (rankOneProj φ) * ιL (rankOneProj ψ)) *
          (ιR (rankOneProj ψ) * ιR (rankOneProj φ) * ιR (rankOneProj ψ)) := by
            have hc1 := hComm (rankOneProj φ) (rankOneProj ψ)
            have hc2 := hComm (rankOneProj ψ) (rankOneProj φ)
            have hc3 := hComm (rankOneProj ψ) (rankOneProj ψ)
            calc (ιL (rankOneProj ψ) * ιR (rankOneProj ψ)) *
                  (ιL (rankOneProj φ) * ιR (rankOneProj φ)) *
                  (ιL (rankOneProj ψ) * ιR (rankOneProj ψ))
                = ιL (rankOneProj ψ) * (ιR (rankOneProj ψ) * ιL (rankOneProj φ)) *
                  (ιR (rankOneProj φ) * ιL (rankOneProj ψ)) * ιR (rankOneProj ψ) := by
                    simp only [mul_assoc]
              _ = ιL (rankOneProj ψ) * (ιL (rankOneProj φ) * ιR (rankOneProj ψ)) *
                  (ιL (rankOneProj ψ) * ιR (rankOneProj φ)) * ιR (rankOneProj ψ) := by
                    rw [← hc1, ← hc2]
              _ = (ιL (rankOneProj ψ) * ιL (rankOneProj φ)) *
                  (ιR (rankOneProj ψ) * ιL (rankOneProj ψ)) *
                  (ιR (rankOneProj φ) * ιR (rankOneProj ψ)) := by
                    simp only [mul_assoc]
              _ = (ιL (rankOneProj ψ) * ιL (rankOneProj φ)) *
                  (ιL (rankOneProj ψ) * ιR (rankOneProj ψ)) *
                  (ιR (rankOneProj φ) * ιR (rankOneProj ψ)) := by
                    rw [← hc3]
              _ = (ιL (rankOneProj ψ) * ιL (rankOneProj φ) * ιL (rankOneProj ψ)) *
                  (ιR (rankOneProj ψ) * ιR (rankOneProj φ) * ιR (rankOneProj ψ)) := by
                    simp only [mul_assoc]
      _ = ιL (rankOneProj ψ * rankOneProj φ * rankOneProj ψ) *
          ιR (rankOneProj ψ * rankOneProj φ * rankOneProj ψ) := by
            simp only [map_mul]
      _ = ιL (((r ^ 2 : ℝ) : ℂ) • rankOneProj ψ) * ιR (((r ^ 2 : ℝ) : ℂ) • rankOneProj ψ) := by
            rw [rankOneProj_triple ψ φ]
      _ = ((r ^ 4 : ℝ) : ℂ) • (ιL (rankOneProj ψ) * ιR (rankOneProj ψ)) := by
            rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
              ← Complex.ofReal_mul]
            congr 2
            ring
  have hQPQ : Q * P * Q = ((r ^ 4 : ℝ) : ℂ) • Q := by
    have hsymm : ‖inner ℂ φ ψ‖ = r := by
      rw [← inner_conj_symm, RCLike.norm_conj]
    dsimp only [P, Q]
    calc (ιL (rankOneProj φ) * ιR (rankOneProj φ)) *
          (ιL (rankOneProj ψ) * ιR (rankOneProj ψ)) *
          (ιL (rankOneProj φ) * ιR (rankOneProj φ))
        = (ιL (rankOneProj φ) * ιL (rankOneProj ψ) * ιL (rankOneProj φ)) *
          (ιR (rankOneProj φ) * ιR (rankOneProj ψ) * ιR (rankOneProj φ)) := by
            have hc1 := hComm (rankOneProj ψ) (rankOneProj φ)
            have hc2 := hComm (rankOneProj φ) (rankOneProj ψ)
            have hc3 := hComm (rankOneProj φ) (rankOneProj φ)
            calc (ιL (rankOneProj φ) * ιR (rankOneProj φ)) *
                  (ιL (rankOneProj ψ) * ιR (rankOneProj ψ)) *
                  (ιL (rankOneProj φ) * ιR (rankOneProj φ))
                = ιL (rankOneProj φ) * (ιR (rankOneProj φ) * ιL (rankOneProj ψ)) *
                  (ιR (rankOneProj ψ) * ιL (rankOneProj φ)) * ιR (rankOneProj φ) := by
                    simp only [mul_assoc]
              _ = ιL (rankOneProj φ) * (ιL (rankOneProj ψ) * ιR (rankOneProj φ)) *
                  (ιL (rankOneProj φ) * ιR (rankOneProj ψ)) * ιR (rankOneProj φ) := by
                    rw [← hc1, ← hc2]
              _ = (ιL (rankOneProj φ) * ιL (rankOneProj ψ)) *
                  (ιR (rankOneProj φ) * ιL (rankOneProj φ)) *
                  (ιR (rankOneProj ψ) * ιR (rankOneProj φ)) := by
                    simp only [mul_assoc]
              _ = (ιL (rankOneProj φ) * ιL (rankOneProj ψ)) *
                  (ιL (rankOneProj φ) * ιR (rankOneProj φ)) *
                  (ιR (rankOneProj ψ) * ιR (rankOneProj φ)) := by
                    rw [← hc3]
              _ = (ιL (rankOneProj φ) * ιL (rankOneProj ψ) * ιL (rankOneProj φ)) *
                  (ιR (rankOneProj φ) * ιR (rankOneProj ψ) * ιR (rankOneProj φ)) := by
                    simp only [mul_assoc]
      _ = ιL (rankOneProj φ * rankOneProj ψ * rankOneProj φ) *
          ιR (rankOneProj φ * rankOneProj ψ * rankOneProj φ) := by
            simp only [map_mul]
      _ = ιL (((r ^ 2 : ℝ) : ℂ) • rankOneProj φ) * ιR (((r ^ 2 : ℝ) : ℂ) • rankOneProj φ) := by
            rw [rankOneProj_triple φ ψ, hsymm]
      _ = ((r ^ 4 : ℝ) : ℂ) • (ιL (rankOneProj φ) * ιR (rankOneProj φ)) := by
            rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
              ← Complex.ofReal_mul]
            congr 2
            ring
  have hρψ_pos : IsPositiveFunctional (Φ.map (vectorFunctional ψ)).1 :=
    Φ.maps_cone (vectorFunctionalCLM_isPositive ψ)
  have hρφ_pos : IsPositiveFunctional (Φ.map (vectorFunctional φ)).1 :=
    Φ.maps_cone (vectorFunctionalCLM_isPositive φ)
  have hρψ_1 : (Φ.map (vectorFunctional ψ)).1 1 = 1 := by
    rw [← map_one ιL, hLψ 1, vectorFunctional_apply, ContinuousLinearMap.one_apply,
      inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow]
  have hρφ_1 : (Φ.map (vectorFunctional φ)).1 1 = 1 := by
    rw [← map_one ιL, hLφ 1, vectorFunctional_apply, ContinuousLinearMap.one_apply,
      inner_self_eq_norm_sq_to_K, hφ, RCLike.ofReal_one, one_pow]
  have hρψ_P : (Φ.map (vectorFunctional ψ)).1 P = 1 := by
    dsimp only [P]
    rw [pure_marginal_factorization hψ ιL ιR hComm hρψ_pos hLψ, hRψ,
      vectorFunctional_rankOneProj_self hψ, mul_one]
  have hρφ_Q : (Φ.map (vectorFunctional φ)).1 Q = 1 := by
    dsimp only [Q]
    rw [pure_marginal_factorization hφ ιL ιR hComm hρφ_pos hLφ, hRφ,
      vectorFunctional_rankOneProj_self hφ, mul_one]
  have hr4_lt1 : r ^ 4 < 1 := by
    have hr2_lt1 : r ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg r]
  have hLower : Real.sqrt (1 - r ^ 4) ≤
      (cstarBaseNormSpace A₁₂).baseDist
        (Φ.map (vectorFunctional ψ)) (Φ.map (vectorFunctional φ)) :=
    two_proj_baseDist_lower_bound hP_star hP_idem hQ_star hQ_idem hr4_lt1 hPQP hQPQ
      hρψ_pos hρφ_pos hρψ_1 hρφ_1 hρψ_P hρφ_Q
  have hDPI :
      (cstarBaseNormSpace A₁₂).baseDist
        (Φ.map (vectorFunctional ψ)) (Φ.map (vectorFunctional φ)) ≤
      (cstarBaseNormSpace (H →L[ℂ] H)).baseDist (vectorFunctional ψ) (vectorFunctional φ) :=
    general_baseDist_dpi Φ (vectorFunctional ψ) (vectorFunctional φ)
  have hExact :
      (cstarBaseNormSpace (H →L[ℂ] H)).baseDist (vectorFunctional ψ) (vectorFunctional φ) =
        Real.sqrt (1 - r ^ 2) :=
    pureState_baseDist_eq hψ hφ
  have hSqrtLe : Real.sqrt (1 - r ^ 4) ≤ Real.sqrt (1 - r ^ 2) :=
    hLower.trans (hDPI.trans_eq hExact)
  have h1mr4_le : 1 - r ^ 4 ≤ 1 - r ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hSqrtLe
    rwa [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (by nlinarith)] at hsq
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hOverlapPos
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  nlinarith

/-! ## Section 5: Abstract Orthogonal Broadcasting Endpoint -/

/-- **Abstract Orthogonal Broadcasting Endpoint (`orthogonal_broadcasting_of_product_states`):**
Whenever `ψ, φ ∈ H` are orthogonal unit vectors (`inner ℂ ψ φ = 0`) and `(A₁₂, ιL, ιR)` admits
joint states `ρ_ψ, ρ_φ` with marginals `(ω_ψ, ω_ψ)` and `(ω_φ, ω_φ)`, the projective-measurement
cloning map `Φ(σ) := (σ P_ψ).re • ρ_ψ + (σ (1 - P_ψ)).re • ρ_φ` is a positive trace-preserving
linear map broadcasting both `vectorFunctional ψ` and `vectorFunctional φ`. -/
theorem orthogonal_broadcasting_of_product_states {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A₁₂ : Type v} [CStarAlgebra A₁₂]
    {ψ φ : H} (hψ : ‖ψ‖ = 1) (hOrth : inner ℂ ψ φ = 0)
    (ιL ιR : (H →L[ℂ] H) →⋆ₐ[ℂ] A₁₂)
    (ρ_ψ ρ_φ : State (cstarBaseNormSpace A₁₂))
    (hLψ : ∀ a : H →L[ℂ] H, ρ_ψ.val.1 (ιL a) = (vectorFunctional ψ).1 a)
    (hRψ : ∀ a : H →L[ℂ] H, ρ_ψ.val.1 (ιR a) = (vectorFunctional ψ).1 a)
    (hLφ : ∀ a : H →L[ℂ] H, ρ_φ.val.1 (ιL a) = (vectorFunctional φ).1 a)
    (hRφ : ∀ a : H →L[ℂ] H, ρ_φ.val.1 (ιR a) = (vectorFunctional φ).1 a) :
    ∃ Φ : PositiveUnitMap (cstarBaseNormSpace (H →L[ℂ] H)) (cstarBaseNormSpace A₁₂),
      (∀ a : H →L[ℂ] H, (Φ.map (vectorFunctional ψ)).1 (ιL a) = (vectorFunctional ψ).1 a) ∧
      (∀ a : H →L[ℂ] H, (Φ.map (vectorFunctional ψ)).1 (ιR a) = (vectorFunctional ψ).1 a) ∧
      (∀ a : H →L[ℂ] H, (Φ.map (vectorFunctional φ)).1 (ιL a) = (vectorFunctional φ).1 a) ∧
      (∀ a : H →L[ℂ] H, (Φ.map (vectorFunctional φ)).1 (ιR a) = (vectorFunctional φ).1 a) := by
  let P : H →L[ℂ] H := rankOneProj ψ
  have hP0 : IsCStarNonneg P := by
    have hEq : P = star P * P := by rw [star_rankOneProj, rankOneProj_mul_self hψ]
    rw [hEq]
    exact isCStarNonneg_star_mul_self P
  have h1mP0 : IsCStarNonneg (1 - P) := by
    have hEq : (1 : H →L[ℂ] H) - P = star (1 - P) * (1 - P) := by
      dsimp only [P]
      simp only [star_sub, star_one, star_rankOneProj, sub_mul, mul_sub, one_mul, mul_one,
        rankOneProj_mul_self hψ]
      abel
    rw [hEq]
    exact isCStarNonneg_star_mul_self (1 - P)
  let Φ : PositiveUnitMap (cstarBaseNormSpace (H →L[ℂ] H)) (cstarBaseNormSpace A₁₂) :=
    { map :=
        { toFun := fun σ => (σ.1 P).re • ρ_ψ.val + (σ.1 (1 - P)).re • ρ_φ.val
          map_add' := fun σ₁ σ₂ => by
            simp only [CStarHermSpan.val_add, ContinuousLinearMap.add_apply, Complex.add_re,
              add_smul]
            abel
          map_smul' := fun c σ => by
            simp only [CStarHermSpan.val_smul, ContinuousLinearMap.smul_apply, Complex.real_smul,
              Complex.re_ofReal_mul, RingHom.id_apply, smul_add, smul_smul] }
      maps_cone := fun {σ} hσ =>
        (cstarBaseNormSpace A₁₂).cone_add
          ((cstarBaseNormSpace A₁₂).cone_smul (hσ P hP0).1 ρ_ψ.pos)
          ((cstarBaseNormSpace A₁₂).cone_smul (hσ (1 - P) h1mP0).1 ρ_φ.pos)
      preserves_trace := fun σ => by
        change (cstarBaseNormSpace A₁₂).trace ((σ.1 P).re • ρ_ψ.val + (σ.1 (1 - P)).re • ρ_φ.val) =
          (cstarBaseNormSpace (H →L[ℂ] H)).trace σ
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ρ_ψ.unit_one, ρ_φ.unit_one,
          mul_one, mul_one, map_sub, Complex.sub_re]
        change (σ.1 P).re + ((σ.1 1).re - (σ.1 P).re) = (σ.1 1).re
        ring }
  have hΦψ : Φ.map (vectorFunctional ψ) = ρ_ψ.val := by
    change ((vectorFunctional ψ).1 P).re • ρ_ψ.val +
        ((vectorFunctional ψ).1 (1 - P)).re • ρ_φ.val = ρ_ψ.val
    have hP1 : (vectorFunctional ψ).1 P = 1 := vectorFunctional_rankOneProj_self hψ
    have h1mP : (vectorFunctional ψ).1 (1 - P) = 0 := by
      rw [map_sub, hP1, vectorFunctional_apply, ContinuousLinearMap.one_apply,
        inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow, sub_self]
    rw [hP1, h1mP, Complex.one_re, Complex.zero_re, one_smul, zero_smul, add_zero]
  have hΦφ : Φ.map (vectorFunctional φ) = ρ_φ.val := by
    change ((vectorFunctional φ).1 P).re • ρ_ψ.val +
        ((vectorFunctional φ).1 (1 - P)).re • ρ_φ.val = ρ_φ.val
    have hP0_val : (vectorFunctional φ).1 P = 0 := by
      rw [vectorFunctional_rankOneProj, ← inner_conj_symm, hOrth, map_zero, norm_zero, zero_pow two_ne_zero,
        Complex.ofReal_zero]
    have h1mP : (vectorFunctional φ).1 (1 - P) = 1 := by
      have hφ1 : (vectorFunctional φ).1 1 = 1 := by
        rw [← hLφ 1, map_one ιL]
        have hpos1 := ρ_φ.pos 1 isCStarNonneg_one
        have htr1 : (ρ_φ.val.1 1).re = 1 := ρ_φ.unit_one
        exact Complex.ext htr1 hpos1.2
      rw [map_sub, hP0_val, sub_zero, hφ1]
    rw [hP0_val, h1mP, Complex.zero_re, Complex.one_re, zero_smul, one_smul, zero_add]
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro a; rw [hΦψ]; exact hLψ a
  · intro a; rw [hΦψ]; exact hRψ a
  · intro a; rw [hΦφ]; exact hLφ a
  · intro a; rw [hΦφ]; exact hRφ a

/-! ## Section 6: Concrete Infinite-Dimensional Spatial Composite on `ℓ²(ℕ, ℂ)` -/

/-- Standard orthonormal basis vector `e_n` in `L2Nat := ℓ²(ℕ, ℂ)`. -/
noncomputable def l2BasisVec (n : ℕ) : L2Nat :=
  lp.single (2 : ℝ≥0∞) n (1 : ℂ)

theorem l2BasisVec_apply (n m : ℕ) :
    l2BasisVec n m = if m = n then (1 : ℂ) else 0 := by
  simp [l2BasisVec, lp.single_apply, Pi.single_apply]

theorem l2BasisVec_norm (n : ℕ) : ‖l2BasisVec n‖ = 1 := by
  rw [l2BasisVec, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

theorem l2BasisVec_inner (n m : ℕ) :
    inner ℂ (l2BasisVec n) (l2BasisVec m) = if m = n then (1 : ℂ) else 0 := by
  rw [l2BasisVec, lp.inner_single_left, l2BasisVec_apply]
  by_cases h : m = n
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The family `(e_n)_{n : ℕ}` in `L2Nat` is `ℂ`-linearly independent. -/
theorem l2BasisVec_linearIndependent : LinearIndependent ℂ l2BasisVec := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have heval := congrArg (fun x : L2Nat => x i) hg
  simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : ∀ j ∈ s, j ≠ i → g j * l2BasisVec j i = 0 := fun j _ hj => by
    rw [l2BasisVec_apply, if_neg (Ne.symm hj), mul_zero]
  rw [Finset.sum_eq_single i hsingle (fun hni => absurd hi hni),
    l2BasisVec_apply, if_pos rfl, mul_one] at heval
  exact heval

/-- **Genuine Infinite Dimensionality of `ℓ²(ℕ, ℂ)` (`l2Nat_infinite_dim`):**
There is no `N : ℕ` and injective `ℂ`-linear map `T : L2Nat →ₗ[ℂ] (Fin N → ℂ)`. -/
theorem l2Nat_infinite_dim :
    ¬ ∃ (N : ℕ) (T : L2Nat →ₗ[ℂ] (Fin N → ℂ)), Function.Injective T := by
  rintro ⟨N, T, hInj⟩
  have hSub : LinearIndependent ℂ (fun k : Fin (N + 1) => l2BasisVec k.1) :=
    l2BasisVec_linearIndependent.comp Fin.val Fin.val_injective
  have hImg : LinearIndependent ℂ (fun k : Fin (N + 1) => T (l2BasisVec k.1)) :=
    hSub.map' T (LinearMap.ker_eq_bot.mpr hInj)
  have hCard := hImg.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hCard
  omega

/-- Concrete infinite-dimensional composite Hilbert space `K := lp (fun _ : ℕ => L2Nat) 2`,
realizing `ℓ²(ℕ, ℂ) ⊗ ℓ²(ℕ, ℂ)` via Hilbert–Schmidt columns. -/
abbrev L2Composite : Type := lp (fun _ : ℕ => L2Nat) (2 : ℝ≥0∞)

theorem memℓp_two_iff {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] (f : ∀ n, E n) :
    Memℓp f (2 : ℝ≥0∞) ↔ Summable (fun n : ℕ => ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hEq : (fun n : ℕ => ‖f n‖ ^ (2 : ℝ≥0∞).toReal) = fun n : ℕ => ‖f n‖ ^ 2 := by
    funext n
    norm_cast
  rw [hEq]

theorem lp_two_norm_sq_eq_tsum {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    (f : lp E (2 : ℝ≥0∞)) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖f n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Elementary product vector `x ⊗ y` in `L2Composite`, with `j`-th slice `(y j) • x`. -/
noncomputable def prodVec (x y : L2Nat) : L2Composite :=
  ⟨fun j => y j • x, (memℓp_two_iff _).mpr <| by
    have hy : Summable (fun j : ℕ => ‖y j‖ ^ 2) := (memℓp_two_iff (y : ℕ → ℂ)).mp y.2
    refine (hy.mul_right (‖x‖ ^ 2)).congr fun j => ?_
    rw [norm_smul, mul_pow]⟩

theorem prodVec_apply (x y : L2Nat) (j : ℕ) :
    prodVec x y j = y j • x :=
  rfl

theorem prodVec_inner (x₁ y₁ x₂ y₂ : L2Nat) :
    inner ℂ (prodVec x₁ y₁) (prodVec x₂ y₂) = inner ℂ x₁ x₂ * inner ℂ y₁ y₂ := by
  conv_lhs => rw [lp.inner_eq_tsum]
  have hTerm : (fun j : ℕ => inner ℂ (prodVec x₁ y₁ j) (prodVec x₂ y₂ j)) =
      fun j : ℕ => inner ℂ (y₁ j) (y₂ j) * inner ℂ x₁ x₂ := by
    funext j
    rw [prodVec_apply, prodVec_apply, inner_smul_left, inner_smul_right,
      RCLike.inner_apply', mul_assoc]
  rw [hTerm, tsum_mul_right, mul_comm, ← lp.inner_eq_tsum]

theorem prodVec_norm (x y : L2Nat) : ‖prodVec x y‖ = ‖x‖ * ‖y‖ := by
  have hsq : ‖prodVec x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), prodVec_inner,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, RCLike.re_to_complex, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  nlinarith [norm_nonneg (prodVec x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem lp_single_eq_prodVec (v : L2Nat) (j : ℕ) :
    lp.single (2 : ℝ≥0∞) j v = prodVec v (l2BasisVec j) := by
  ext k i
  rw [prodVec_apply, lp.coeFn_smul, Pi.smul_apply, l2BasisVec_apply, lp.single_apply]
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj]
    rfl

/-- Left action `a ⊗ I` on `L2Composite`: applies `a : BoundedOpL2` slicewise. -/
noncomputable def actLeftFun (a : BoundedOpL2) (f : L2Composite) : L2Composite :=
  ⟨fun j => a (f j), (memℓp_two_iff _).mpr <| by
    have hf : Summable (fun j : ℕ => ‖f j‖ ^ 2) := (memℓp_two_iff (f : ℕ → L2Nat)).mp f.2
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) (hf.mul_left (‖a‖ ^ 2))
    calc ‖a (f j)‖ ^ 2 ≤ (‖a‖ * ‖f j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm (f j)) 2
      _ = ‖a‖ ^ 2 * ‖f j‖ ^ 2 := mul_pow _ _ _⟩

/-- Bounded operator `a ⊗ I : L2Composite →L[ℂ] L2Composite`. -/
noncomputable def actLeftOp (a : BoundedOpL2) : L2Composite →L[ℂ] L2Composite :=
  LinearMap.mkContinuous
    { toFun := actLeftFun a
      map_add' := fun f g => by
        apply lp.ext
        funext j
        change a ((f + g) j) = a (f j) + a (g j)
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        apply lp.ext
        funext j
        change a ((c • f) j) = c • a (f j)
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
    ‖a‖
    (fun f => by
      change ‖actLeftFun a f‖ ≤ ‖a‖ * ‖f‖
      have hsq : ‖actLeftFun a f‖ ^ 2 ≤ (‖a‖ * ‖f‖) ^ 2 := by
        rw [lp_two_norm_sq_eq_tsum, mul_pow, lp_two_norm_sq_eq_tsum, ← tsum_mul_left]
        have hf : Summable (fun j : ℕ => ‖f j‖ ^ 2) := (memℓp_two_iff (f : ℕ → L2Nat)).mp f.2
        have hLHS : Summable (fun j : ℕ => ‖actLeftFun a f j‖ ^ 2) :=
          (memℓp_two_iff (actLeftFun a f : ℕ → L2Nat)).mp (actLeftFun a f).2
        refine Summable.tsum_le_tsum (fun j => ?_) hLHS (hf.mul_left (‖a‖ ^ 2))
        calc ‖a (f j)‖ ^ 2 ≤ (‖a‖ * ‖f j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm (f j)) 2
          _ = ‖a‖ ^ 2 * ‖f j‖ ^ 2 := mul_pow _ _ _
      nlinarith [norm_nonneg (actLeftFun a f), mul_nonneg (norm_nonneg a) (norm_nonneg f)])

/-- Unital `⋆`-algebra embedding `ιL : B(ℓ²(ℕ, ℂ)) →⋆ₐ[ℂ] B(L2Composite)` (`a ↦ a ⊗ I`). -/
noncomputable def actLeftHom : BoundedOpL2 →⋆ₐ[ℂ] (L2Composite →L[ℂ] L2Composite) where
  toFun := actLeftOp
  map_one' := by
    ext f j i
    rfl
  map_mul' a b := by
    ext f j i
    rfl
  map_zero' := by
    apply ContinuousLinearMap.ext; intro f
    apply lp.ext; funext j
    change (0 : BoundedOpL2) (f j) = (0 : L2Composite) j
    rfl
  map_add' a b := by
    apply ContinuousLinearMap.ext; intro f
    apply lp.ext; funext j
    change (a + b) (f j) = a (f j) + b (f j)
    rfl
  commutes' c := by
    apply ContinuousLinearMap.ext; intro f
    apply lp.ext; funext j
    change (algebraMap ℂ BoundedOpL2 c) (f j) =
      (algebraMap ℂ (L2Composite →L[ℂ] L2Composite) c) f j
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext; intro f
    refine ext_inner_left ℂ fun g => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun j => ?_
    exact ContinuousLinearMap.adjoint_inner_right a (g j) (f j)

theorem actLeftHom_prodVec (a : BoundedOpL2) (x y : L2Nat) :
    actLeftHom a (prodVec x y) = prodVec (a x) y := by
  ext j i
  change a (y j • x) i = (y j • a x) i
  rw [map_smul]

theorem l2Composite_prod_sq_summable (f : L2Composite) :
    Summable (fun p : ℕ × ℕ => ‖f p.1 p.2‖ ^ 2) := by
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun j => ?_, ?_⟩
  · exact (memℓp_two_iff (f j : ℕ → ℂ)).mp (f j).2
  · have hEq : (fun j : ℕ => ∑' i : ℕ, ‖f j i‖ ^ 2) = fun j : ℕ => ‖f j‖ ^ 2 :=
      funext fun j => (lp_two_norm_sq_eq_tsum (f j)).symm
    rw [hEq]
    exact (memℓp_two_iff (f : ℕ → L2Nat)).mp f.2

theorem l2Composite_swap_sq_summable (f : L2Composite) :
    Summable (fun p : ℕ × ℕ => ‖f p.2 p.1‖ ^ 2) :=
  (Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr (l2Composite_prod_sq_summable f)

/-- Transposed `i`-th slice `j ↦ f j i` in `L2Nat`. -/
noncomputable def swapSlice (f : L2Composite) (i : ℕ) : L2Nat :=
  ⟨fun j => f j i, (memℓp_two_iff _).mpr <|
    ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (l2Composite_swap_sq_summable f)).1 i⟩

/-- Coordinate-swap map on `L2Composite` sending `(f j i)` to `(f i j)`. -/
noncomputable def swapUFun (f : L2Composite) : L2Composite :=
  ⟨swapSlice f, (memℓp_two_iff _).mpr <| by
    have hOuter := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp
      (l2Composite_swap_sq_summable f)).2
    refine hOuter.congr fun i => ?_
    exact (lp_two_norm_sq_eq_tsum (swapSlice f i)).symm⟩

theorem swapUFun_norm (f : L2Composite) : ‖swapUFun f‖ = ‖f‖ := by
  have hsq : ‖swapUFun f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [lp_two_norm_sq_eq_tsum, lp_two_norm_sq_eq_tsum]
    have hL : (fun i : ℕ => ‖swapUFun f i‖ ^ 2) = fun i : ℕ => ∑' j : ℕ, ‖f j i‖ ^ 2 :=
      funext fun i => lp_two_norm_sq_eq_tsum (swapSlice f i)
    have hR : (fun j : ℕ => ‖f j‖ ^ 2) = fun j : ℕ => ∑' i : ℕ, ‖f j i‖ ^ 2 :=
      funext fun j => lp_two_norm_sq_eq_tsum (f j)
    rw [hL, hR]
    have hProd := l2Composite_prod_sq_summable f
    have hRow : ∀ i : ℕ, Summable (fun j : ℕ => ‖f j i‖ ^ 2) :=
      ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (l2Composite_swap_sq_summable f)).1
    have hCol : ∀ j : ℕ, Summable (fun i : ℕ => ‖f j i‖ ^ 2) :=
      fun j => (memℓp_two_iff (f j : ℕ → ℂ)).mp (f j).2
    exact Summable.tsum_comm' hProd hCol hRow
  nlinarith [norm_nonneg (swapUFun f), norm_nonneg f]

/-- Coordinate-swap unitary operator `swapU : L2Composite →L[ℂ] L2Composite`. -/
noncomputable def swapU : L2Composite →L[ℂ] L2Composite :=
  LinearMap.mkContinuous
    { toFun := swapUFun
      map_add' := fun f g => by ext i j; rfl
      map_smul' := fun c f => by ext i j; rfl }
    1
    (fun f => by rw [one_mul]; exact le_of_eq (swapUFun_norm f))

theorem swapU_mul_self : swapU * swapU = 1 := by
  ext f j i
  rfl

theorem star_swapU : star swapU = swapU := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext; intro f
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hL : (fun j : ℕ => inner ℂ (swapU g j) (f j)) =
      fun j : ℕ => ∑' i : ℕ, inner ℂ (g i j) (f j i) :=
    funext fun j => lp.inner_eq_tsum (swapU g j) (f j)
  have hR : (fun i : ℕ => inner ℂ (g i) (swapU f i)) =
      fun i : ℕ => ∑' j : ℕ, inner ℂ (g i j) (f j i) :=
    funext fun i => lp.inner_eq_tsum (g i) (swapU f i)
  rw [hL, hR]
  have hProdNorm : Summable (fun p : ℕ × ℕ => ‖inner ℂ (g p.2 p.1) (f p.1 p.2)‖) := by
    have hBound : Summable (fun p : ℕ × ℕ =>
        (1 / 2 : ℝ) * (‖g p.2 p.1‖ ^ 2 + ‖f p.1 p.2‖ ^ 2)) :=
      ((l2Composite_swap_sq_summable g).add (l2Composite_prod_sq_summable f)).mul_left (1 / 2)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hBound
    have hcs : ‖inner ℂ (g p.2 p.1) (f p.1 p.2)‖ ≤ ‖g p.2 p.1‖ * ‖f p.1 p.2‖ :=
      norm_inner_le_norm _ _
    have ham : ‖g p.2 p.1‖ * ‖f p.1 p.2‖ ≤ (1 / 2 : ℝ) * (‖g p.2 p.1‖ ^ 2 + ‖f p.1 p.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖g p.2 p.1‖ - ‖f p.1 p.2‖)]
    exact hcs.trans ham
  have hProd : Summable (fun p : ℕ × ℕ => inner ℂ (g p.2 p.1) (f p.1 p.2)) :=
    Summable.of_norm hProdNorm
  have hRow : ∀ j : ℕ, Summable (fun i : ℕ => inner ℂ (g i j) (f j i)) :=
    fun j => lp.summable_inner (swapU g j) (f j)
  have hCol : ∀ i : ℕ, Summable (fun j : ℕ => inner ℂ (g i j) (f j i)) :=
    fun i => lp.summable_inner (g i) (swapU f i)
  exact (Summable.tsum_comm' hProd hRow hCol).symm

theorem swapU_prodVec (x y : L2Nat) : swapU (prodVec x y) = prodVec y x := by
  ext i j
  change y j * x i = x i * y j
  exact mul_comm _ _

/-- Unital `⋆`-algebra embedding `ιR : B(ℓ²(ℕ, ℂ)) →⋆ₐ[ℂ] B(L2Composite)`
defined by unitary conjugation `b ↦ swapU * actLeftHom b * swapU`. -/
noncomputable def actRightHom : BoundedOpL2 →⋆ₐ[ℂ] (L2Composite →L[ℂ] L2Composite) where
  toFun b := swapU * actLeftHom b * swapU
  map_one' := by
    rw [map_one, mul_one, swapU_mul_self]
  map_mul' a b := by
    rw [map_mul]
    calc swapU * (actLeftHom a * actLeftHom b) * swapU
        = swapU * actLeftHom a * (1 : L2Composite →L[ℂ] L2Composite) * actLeftHom b * swapU := by
          simp only [mul_one, mul_assoc]
      _ = swapU * actLeftHom a * (swapU * swapU) * actLeftHom b * swapU := by
          rw [swapU_mul_self]
      _ = (swapU * actLeftHom a * swapU) * (swapU * actLeftHom b * swapU) := by
          simp only [mul_assoc]
  map_zero' := by simp
  map_add' a b := by
    rw [map_add, mul_add, add_mul]
  commutes' c := by
    have hc : actLeftHom (algebraMap ℂ BoundedOpL2 c) =
        algebraMap ℂ (L2Composite →L[ℂ] L2Composite) c := actLeftHom.commutes c
    rw [hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, swapU_mul_self, ← Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [map_star, star_mul, star_mul, star_swapU, mul_assoc]

theorem actRightHom_prodVec (b : BoundedOpL2) (x y : L2Nat) :
    actRightHom b (prodVec x y) = prodVec x (b y) := by
  change swapU (actLeftHom b (swapU (prodVec x y))) = prodVec x (b y)
  rw [swapU_prodVec, actLeftHom_prodVec, swapU_prodVec]

/-- Left and right embeddings `actLeftHom` and `actRightHom` commute on `L2Composite`. -/
theorem actLeft_actRight_comm (a b : BoundedOpL2) :
    actLeftHom a * actRightHom b = actRightHom b * actLeftHom a := by
  apply ContinuousLinearMap.ext; intro f
  have hSum : HasSum (fun j : ℕ => prodVec (f j) (l2BasisVec j)) f := by
    have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
    refine h.congr_fun fun j => ?_
    exact (lp_single_eq_prodVec (f j) j).symm
  have h1 : HasSum (fun j : ℕ => (actLeftHom a * actRightHom b) (prodVec (f j) (l2BasisVec j)))
      ((actLeftHom a * actRightHom b) f) :=
    hSum.map (actLeftHom a * actRightHom b) (actLeftHom a * actRightHom b).continuous
  have h2 : HasSum (fun j : ℕ => (actRightHom b * actLeftHom a) (prodVec (f j) (l2BasisVec j)))
      ((actRightHom b * actLeftHom a) f) :=
    hSum.map (actRightHom b * actLeftHom a) (actRightHom b * actLeftHom a).continuous
  have hTerm : (fun j : ℕ => (actLeftHom a * actRightHom b) (prodVec (f j) (l2BasisVec j))) =
      fun j : ℕ => (actRightHom b * actLeftHom a) (prodVec (f j) (l2BasisVec j)) := by
    funext j
    simp only [ContinuousLinearMap.mul_apply, actLeftHom_prodVec, actRightHom_prodVec]
  rw [hTerm] at h1
  exact h1.unique h2

/-- Concrete product state `ω_ψ ⊗ ω_φ` on `B(L2Composite)` for unit vectors `ψ, φ ∈ L2Nat`. -/
noncomputable def l2ProdState (ψ φ : L2Nat) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    State (cstarBaseNormSpace (L2Composite →L[ℂ] L2Composite)) :=
  pureState (prodVec ψ φ) (by rw [prodVec_norm, hψ, hφ, mul_one])

theorem l2ProdState_marginal_left (ψ φ : L2Nat) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (a : BoundedOpL2) :
    (l2ProdState ψ φ hψ hφ).val.1 (actLeftHom a) = (vectorFunctional ψ).1 a := by
  change inner ℂ (prodVec ψ φ) (actLeftHom a (prodVec ψ φ)) = inner ℂ ψ (a ψ)
  rw [actLeftHom_prodVec, prodVec_inner, inner_self_eq_norm_sq_to_K, hφ,
    RCLike.ofReal_one, one_pow, mul_one]

theorem l2ProdState_marginal_right (ψ φ : L2Nat) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (b : BoundedOpL2) :
    (l2ProdState ψ φ hψ hφ).val.1 (actRightHom b) = (vectorFunctional φ).1 b := by
  change inner ℂ (prodVec ψ φ) (actRightHom b (prodVec ψ φ)) = inner ℂ φ (b φ)
  rw [actRightHom_prodVec, prodVec_inner, inner_self_eq_norm_sq_to_K, hψ,
    RCLike.ofReal_one, one_pow, one_mul]

/-- Superposition unit vector `|+⟩ := (e₀ + e₁) / √2` in `ℓ²(ℕ, ℂ)`. -/
noncomputable def l2PlusVec : L2Nat :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (l2BasisVec 0 + l2BasisVec 1)

theorem l2PlusVec_norm : ‖l2PlusVec‖ = 1 := by
  have hsq : ‖l2PlusVec‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    dsimp only [l2PlusVec]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_add_right,
      inner_add_right, l2BasisVec_inner, l2BasisVec_inner, l2BasisVec_inner, l2BasisVec_inner]
    simp only [↓reduceIte, Nat.one_ne_zero, zero_ne_one, add_zero, zero_add]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt zero_le_two, inv_mul_cancel₀ two_ne_zero]
    have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + 1)) =
        (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hC, h2, Complex.ofReal_one, RCLike.one_re]
  nlinarith [norm_nonneg l2PlusVec]

/-- **Concrete Infinite-Dimensional No-Broadcasting Witness on `ℓ²(ℕ, ℂ)`:**
On the infinite-dimensional spatial composite `(L2Nat, L2Composite, actLeftHom, actRightHom)`,
no `PositiveContractiveMap` broadcasts both `e₀` and `|+⟩ = (e₀ + e₁) / √2`. -/
theorem l2Nat_no_broadcasting_witness :
    ¬ ∃ Φ : PositiveContractiveMap (cstarBaseNormSpace BoundedOpL2)
        (cstarBaseNormSpace (L2Composite →L[ℂ] L2Composite)),
        (∀ a : BoundedOpL2, (Φ.map (vectorFunctional (l2BasisVec 0))).1 (actLeftHom a) =
          (vectorFunctional (l2BasisVec 0)).1 a) ∧
        (∀ a : BoundedOpL2, (Φ.map (vectorFunctional (l2BasisVec 0))).1 (actRightHom a) =
          (vectorFunctional (l2BasisVec 0)).1 a) ∧
        (∀ a : BoundedOpL2, (Φ.map (vectorFunctional l2PlusVec)).1 (actLeftHom a) =
          (vectorFunctional l2PlusVec).1 a) ∧
        (∀ a : BoundedOpL2, (Φ.map (vectorFunctional l2PlusVec)).1 (actRightHom a) =
          (vectorFunctional l2PlusVec).1 a) := by
  have hInner : inner ℂ (l2BasisVec 0) l2PlusVec = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    dsimp only [l2PlusVec]
    rw [inner_smul_right, inner_add_right, l2BasisVec_inner, l2BasisVec_inner]
    simp
  have hNorm : ‖inner ℂ (l2BasisVec 0) l2PlusVec‖ = (Real.sqrt 2)⁻¹ := by
    rw [hInner, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))]
  have hPos : 0 < ‖inner ℂ (l2BasisVec 0) l2PlusVec‖ := by
    rw [hNorm]
    exact inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hLtOne : ‖inner ℂ (l2BasisVec 0) l2PlusVec‖ < 1 := by
    rw [hNorm]
    have h1lt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    exact inv_lt_one_of_one_lt₀ h1lt
  exact infinite_dim_no_broadcasting (l2BasisVec_norm 0) l2PlusVec_norm hPos hLtOne
    actLeftHom actRightHom actLeft_actRight_comm

/-- **Concrete Infinite-Dimensional Orthogonal Broadcasting Witness on `ℓ²(ℕ, ℂ)`:**
On the exact same infinite-dimensional spatial composite `(L2Nat, L2Composite, actLeftHom, actRightHom)`,
orthogonal basis states `e₀` and `e₁` DO admit a positive trace-preserving broadcasting map. -/
theorem l2Nat_orthogonal_broadcasting_witness :
    ∃ Φ : PositiveUnitMap (cstarBaseNormSpace BoundedOpL2)
        (cstarBaseNormSpace (L2Composite →L[ℂ] L2Composite)),
      (∀ a : BoundedOpL2, (Φ.map (vectorFunctional (l2BasisVec 0))).1 (actLeftHom a) =
        (vectorFunctional (l2BasisVec 0)).1 a) ∧
      (∀ a : BoundedOpL2, (Φ.map (vectorFunctional (l2BasisVec 0))).1 (actRightHom a) =
        (vectorFunctional (l2BasisVec 0)).1 a) ∧
      (∀ a : BoundedOpL2, (Φ.map (vectorFunctional (l2BasisVec 1))).1 (actLeftHom a) =
        (vectorFunctional (l2BasisVec 1)).1 a) ∧
      (∀ a : BoundedOpL2, (Φ.map (vectorFunctional (l2BasisVec 1))).1 (actRightHom a) =
        (vectorFunctional (l2BasisVec 1)).1 a) := by
  have hOrth : inner ℂ (l2BasisVec 0) (l2BasisVec 1) = 0 := by
    rw [l2BasisVec_inner]
    simp
  exact orthogonal_broadcasting_of_product_states (l2BasisVec_norm 0) hOrth
    actLeftHom actRightHom
    (l2ProdState (l2BasisVec 0) (l2BasisVec 0) (l2BasisVec_norm 0) (l2BasisVec_norm 0))
    (l2ProdState (l2BasisVec 1) (l2BasisVec 1) (l2BasisVec_norm 1) (l2BasisVec_norm 1))
    (l2ProdState_marginal_left _ _ _ _)
    (l2ProdState_marginal_right _ _ _ _)
    (l2ProdState_marginal_left _ _ _ _)
    (l2ProdState_marginal_right _ _ _ _)

end InfiniteDimOperational
