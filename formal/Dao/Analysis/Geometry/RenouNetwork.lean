import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Independent-Source Bell Network Separation (Renou et al., 2021)

**Main theorem.** `renouComplexStrictlyBeatsEveryRealNetwork`: every finite-dimensional real independent-source network model scores strictly below the complex witness `renouComplexWitness`.

Finite-dimensional Lean formalization of the independent-source quantum network
experiment of Renou et al. (*Nature* 600, 625–629, 2021), distilled from the
archived `CausalSpaceProjection/RenouNetwork.lean` into Rank 1
`Dao.Analysis.Geometry` with zero legacy or `history/` imports.

## Main Results

1. **Unified network model (`NetworkModel K a u v c`)** over any `[RCLike K]`,
   with two independent normalized PSD sources (`ρAB₁`, `ρB₂C`), a 4-outcome
   complete PSD POVM `N` at Bob, and bounded Hermitian local contractions
   `A : Fin 3 → Op a K`, `C : Fin 6 → Op c K` (abbreviations
   `RealNetworkModel` and `ComplexNetworkModel`).
2. **Marginal factorization & positivity**: `postBobState`, `postBobState_sum`
   (`∑ b, postBobState m b = partialTraceB m.ρAB₁ ⊗ₖ partialTraceA m.ρB₂C`),
   `postBobState_posSemidef`, and `renouScore`.
3. **Sum-of-squares CHSH slack & universal upper bound**: `chshSlack`,
   `renouChshSosLeft`, `renouChshSosRight`, `ChshFrame`, and
   `renouNetworkLeSixSqrtTwo` (`renouScore m ≤ 6 * Real.sqrt 2`).
4. **Finite-dimensional real nonattainment (`renouRealNetworkLtSixSqrtTwo`)**:
   every finite-dimensional real independent-source model satisfies
   `renouScore m < 6 * Real.sqrt 2`.
5. **Complex 4-qubit witness & exact attainment**: `renouComplexWitness` and
   `renouComplexNetworkAttainsSixSqrtTwo`
   (`renouScore renouComplexWitness = 6 * Real.sqrt 2`).
6. **Headline separation (`renouComplexStrictlyBeatsEveryRealNetwork`)**:
   `renouScore m < renouScore renouComplexWitness` for every finite-dimensional
   `RealNetworkModel`.

## Scope and Honest Boundaries

- **Finite-dimensionality**: All source, Bob, Alice, and Charlie spaces are
  arbitrary finite index types (`[Fintype]`, `[DecidableEq]`). Infinite-dimensional
  operator-algebraic models are outside the scope of this theorem.
- **Composition-rule premise**: The real nonattainment bound depends strictly
  on the *standard independent-source tensor-product composition rule* over `ℝ`
  (represented here by `ρAB₁` on `a × u`, `ρB₂C` on `v × c`, and Bob's joint
  effect acting on their Kronecker product). As noted in
  `docs/design/QUANTUM-AND-RECONTACT.zh.md#L131`, alternative real-Hilbert-space
  formulations with a modified composition rule (e.g., Barrios Hita et al., 2025,
  arXiv:2503.17307) change the premise and are not ruled out by this theorem.
- **No new physics claim**: This module formalizes a known finite-dimensional
  mathematical separation from Renou et al. (2021). It makes no claim of new
  physical predictions, experimental falsification, or derivation of the
  tensor-product composition rule itself.
- **Tier**: `Horizon` (Rank 1 `Dao.Analysis.Geometry` foundational physics/math
  extension). It is **not** Rank 3 systemic governance evidence and carries no
  downstream normativity claim.
-/

namespace Dao.Analysis.Geometry.RenouNetwork

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder BigOperators

noncomputable section

/-- Endomorphism matrices on index type `n` with entries in `K`. -/
abbrev Op (n K : Type*) := Matrix n n K

/-! ## Local Qubit Primitives (Pauli Matrices & `|Φ⁺⟩⟨Φ⁺|`) -/

/-- Pauli `X` matrix. -/
def pauliX : Op (Fin 2) ℂ := ![![0, 1], ![1, 0]]

/-- Pauli `Y` matrix. -/
def pauliY : Op (Fin 2) ℂ := ![![0, -Complex.I], ![Complex.I, 0]]

/-- Pauli `Z` matrix. -/
def pauliZ : Op (Fin 2) ℂ := ![![1, 0], ![0, -1]]

theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, conjTranspose_apply]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, conjTranspose_apply]

theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, conjTranspose_apply]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, mul_apply, Fin.sum_univ_two]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, mul_apply, Fin.sum_univ_two]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, mul_apply, Fin.sum_univ_two]

/-- Bell density matrix `|Φ⁺⟩⟨Φ⁺|` on `Fin 2 × Fin 2`. -/
def bellPhiPlusMat : Op (Fin 2 × Fin 2) ℂ :=
  of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (1 / 2 : ℂ) else 0

theorem bellPhiPlusMat_trace : bellPhiPlusMat.trace = 1 := by
  simp [bellPhiPlusMat, trace, diag, Fintype.sum_prod_type]

/-! ## Renou Network Sign Table & Model Definition -/

/-- Sign table indexed by Bob's outcome order `(Φ⁺, Φ⁻, Ψ⁺, Ψ⁻)`. -/
def renouSignZ : Fin 4 → ℝ := ![1, 1, -1, -1]
def renouSignX : Fin 4 → ℝ := ![1, -1, 1, -1]
def renouSignY : Fin 4 → ℝ := ![-1, 1, 1, -1]

theorem renouSignTable (b : Fin 4) :
    renouSignZ b ^ 2 = 1 ∧ renouSignX b ^ 2 = 1 ∧ renouSignY b ^ 2 = 1 ∧
    renouSignZ b * renouSignX b * renouSignY b = -1 := by
  fin_cases b <;> norm_num [renouSignZ, renouSignX, renouSignY, Matrix.cons_val]

/-- Two independently normalized PSD sources, a 4-outcome complete PSD POVM at Bob,
and bounded Hermitian local contractions at Alice and Charlie. The same structure
serves both `ℝ` and `ℂ` via `[RCLike K]`. -/
structure NetworkModel (K a u v c : Type*) [RCLike K] [Fintype a] [Fintype u]
    [Fintype v] [Fintype c] [DecidableEq a] [DecidableEq u] [DecidableEq v] [DecidableEq c] where
  ρAB₁ : Op (a × u) K
  ρB₂C : Op (v × c) K
  leftPSD : ρAB₁.PosSemidef
  rightPSD : ρB₂C.PosSemidef
  leftTrace : ρAB₁.trace = 1
  rightTrace : ρB₂C.trace = 1
  N : Fin 4 → Op (u × v) K
  effectPSD : ∀ b, (N b).PosSemidef
  complete : ∑ b, N b = 1
  A : Fin 3 → Op a K
  C : Fin 6 → Op c K
  hermA : ∀ i, (A i).IsHermitian
  hermC : ∀ j, (C j).IsHermitian
  boundA : ∀ i, (1 - A i * A i).PosSemidef
  boundC : ∀ j, (1 - C j * C j).PosSemidef

/-- Real independent-source network model (`K = ℝ`). -/
abbrev RealNetworkModel (a u v c : Type*) [Fintype a] [Fintype u] [Fintype v] [Fintype c]
    [DecidableEq a] [DecidableEq u] [DecidableEq v] [DecidableEq c] := NetworkModel ℝ a u v c

/-- Complex independent-source network model (`K = ℂ`). -/
abbrev ComplexNetworkModel (a u v c : Type*) [Fintype a] [Fintype u] [Fintype v] [Fintype c]
    [DecidableEq a] [DecidableEq u] [DecidableEq v] [DecidableEq c] := NetworkModel ℂ a u v c

variable {K a u v c n : Type*} [RCLike K]
  [Fintype a] [Fintype u] [Fintype v] [Fintype c] [Fintype n]
  [DecidableEq a] [DecidableEq u] [DecidableEq v] [DecidableEq c] [DecidableEq n]

/-- Partial trace over the second (Bob₁) leg of `a × u`. -/
def partialTraceB (L : Op (a × u) K) : Op a K :=
  of fun i j => ∑ k, L (i, k) (j, k)

/-- Partial trace over the first (Bob₂) leg of `v × c`. -/
def partialTraceA (R : Op (v × c) K) : Op c K :=
  of fun i j => ∑ k, R (k, i) (k, j)

/-- Unnormalized conditional state on Alice–Charlie after Bob observes outcome `b`.
The reversed Bob indices `(l, k)` implement the trace pairing `Tr_{B₁B₂}((I ⊗ N_b) (ρAB₁ ⊗ ρB₂C))`. -/
def postBobState (m : NetworkModel K a u v c) (b : Fin 4) : Op (a × c) K :=
  of fun i j => ∑ k : u × v, ∑ l : u × v,
    m.N b l k * (m.ρAB₁ (i.1, k.1) (j.1, l.1) * m.ρB₂C (k.2, i.2) (l.2, j.2))

/-- Independent-source marginal factorization: summing over Bob's outcomes yields `ρ_A ⊗ₖ ρ_C`. -/
theorem postBobState_sum (m : NetworkModel K a u v c) :
    ∑ b, postBobState m b = partialTraceB m.ρAB₁ ⊗ₖ partialTraceA m.ρB₂C := by
  ext ⟨i, h⟩ ⟨j, t⟩
  simp only [sum_apply, postBobState, of_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)), ← Finset.sum_mul,
    ← sum_apply, m.complete]
  simp [one_apply, Fintype.sum_prod_type, partialTraceB, partialTraceA,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Each post-Bob conditional state is positive semidefinite. -/
theorem postBobState_posSemidef (m : NetworkModel K a u v c) (b : Fin 4) :
    (postBobState m b).PosSemidef := by
  let f (p : (a × c) × (u × v)) := (p.2, ((p.1.1, p.2.1), (p.2.2, p.1.2)))
  let H := ((m.N b)ᵀ ⊗ₖ (m.ρAB₁ ⊗ₖ m.ρB₂C)).submatrix f f
  have hH : H.PosSemidef :=
    ((m.effectPSD b).transpose.kronecker (m.leftPSD.kronecker m.rightPSD)).submatrix f
  let V : Matrix (a × c) ((a × c) × (u × v)) K := of fun i p => if i = p.1 then 1 else 0
  convert hH.mul_mul_conjTranspose_same V using 1
  ext i j
  change (∑ k, ∑ l, H (i, k) (j, l)) = _
  have hv (p q) : V p q = if p = q.1 then 1 else 0 := rfl
  have hvh (p q) : (V * H) p q = ∑ k, H (p, k) q := by
    rw [mul_apply, Fintype.sum_prod_type]
    simp [hv, ite_mul]
  conv_rhs => rw [mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [conjTranspose_apply, hv, hvh, apply_ite star, star_one, star_zero, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_comm

theorem renouMarginalTraces (m : NetworkModel K a u v c) :
    (partialTraceB m.ρAB₁).trace = 1 ∧ (partialTraceA m.ρB₂C).trace = 1 := by
  constructor
  · simpa [trace, partialTraceB, Fintype.sum_prod_type] using m.leftTrace
  · change (∑ j, ∑ k, m.ρB₂C (k, j) (k, j)) = 1
    rw [Finset.sum_comm]
    simpa [trace, Fintype.sum_prod_type] using m.rightTrace

/-! ## Sum-of-Squares CHSH Slack & Universal `6√2` Upper Bound -/

/-- Tsirelson normalization constant `√2 / 2`. -/
def renouScale : ℝ := Real.sqrt 2 / 2

theorem renouScaleSq : renouScale * renouScale = 1 / 2 := by
  unfold renouScale
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem renouScalePos : 0 < renouScale := by unfold renouScale; positivity

def chshOp (P Q U V : Op n K) := P * (U + V) + Q * (U - V)

def leftLift (A : Op a K) : Op (a × c) K := A ⊗ₖ 1
def rightLift (C : Op c K) : Op (a × c) K := 1 ⊗ₖ C

theorem liftCross (A : Op a K) (C : Op c K) :
    leftLift A * rightLift C = A ⊗ₖ C ∧ rightLift C * leftLift A = A ⊗ₖ C := by
  simp [leftLift, rightLift, ← mul_kronecker_mul]

def renouSign (b : Fin 4) (i : Fin 3) := ![renouSignZ, renouSignX, renouSignY] i b

theorem renouSignSquare (b : Fin 4) (i : Fin 3) : renouSign b i * renouSign b i = 1 := by
  obtain ⟨hz, hx, hy, _⟩ := renouSignTable b
  fin_cases i <;> simp_all [renouSign, sq, Matrix.cons_val]

def signedAlice (m : NetworkModel K a u v c) (b : Fin 4) (i : Fin 3) : Op (a × c) K :=
  renouSign b i • leftLift (m.A i)

def renouPair (m : NetworkModel K a u v c) (b : Fin 4) (i j : Fin 3) (k l : Fin 6) :=
  chshOp (signedAlice m b i) (signedAlice m b j) (rightLift (m.C k)) (rightLift (m.C l))

def renouBlockOp (m : NetworkModel K a u v c) (b : Fin 4) :=
  renouPair m b 0 1 0 1 + renouPair m b 0 2 2 3 + renouPair m b 1 2 4 5

/-- Total Renou network Bell score `∑_b Re Tr(B_b σ_b)`. -/
def renouScore (m : NetworkModel K a u v c) : ℝ :=
  ∑ b, RCLike.re ((renouBlockOp m b * postBobState m b).trace)

abbrev renouRealScore (m : RealNetworkModel a u v c) := renouScore m
abbrev renouComplexScore (m : ComplexNetworkModel a u v c) := renouScore m

/-- Sum of the four contraction deficits `(1 - P²) + (1 - Q²) + (1 - U²) + (1 - V²)`. -/
def chshSlack (P Q U V : Op n K) :=
  (1 - P * P) + (1 - Q * Q) + (1 - U * U) + (1 - V * V)

/-- Left-oriented sum-of-squares decomposition of `2√2 · 1 - chshOp P Q U V`. -/
theorem renouChshSosLeft (P Q U V : Op n K)
    (pu : U * P = P * U) (pv : V * P = P * V)
    (qu : U * Q = Q * U) (qv : V * Q = Q * V) :
    (2 * Real.sqrt 2) • (1 : Op n K) - chshOp P Q U V =
    renouScale • ((P - renouScale • (U + V)) ^ 2 + (Q - renouScale • (U - V)) ^ 2 +
      chshSlack P Q U V) := by
  simp only [chshOp, chshSlack, pow_two, sub_mul, mul_sub, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, pu, pv, qu, qv, smul_add, smul_sub, smul_smul]
  match_scalars <;> unfold renouScale <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      congrArg (fun x : ℝ => x * Real.sqrt 2) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]

/-- Right-oriented sum-of-squares decomposition of `2√2 · 1 - chshOp P Q U V`. -/
theorem renouChshSosRight (P Q U V : Op n K)
    (pu : U * P = P * U) (pv : V * P = P * V)
    (qu : U * Q = Q * U) (qv : V * Q = Q * V) :
    (2 * Real.sqrt 2) • (1 : Op n K) - chshOp P Q U V =
    renouScale • ((renouScale • (P + Q) - U) ^ 2 + (renouScale • (P - Q) - V) ^ 2 +
      chshSlack P Q U V) := by
  simp only [chshOp, chshSlack, pow_two, sub_mul, mul_sub, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, pu, pv, qu, qv, smul_add, smul_sub, smul_smul]
  match_scalars <;> unfold renouScale <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      congrArg (fun x : ℝ => x * Real.sqrt 2) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]

theorem renouTraceGramZero {X σ : Op n K} (hs : σ.PosSemidef)
    (h : (Xᴴ * X * σ).trace = 0) : X * σ = 0 := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hs.nonneg
  rw [hL, star_eq_conjTranspose] at h ⊢
  have ht : ((X * Lᴴ)ᴴ * (X * Lᴴ)).trace = 0 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, trace_mul_comm L]
    simpa only [mul_assoc] using h
  have hz := trace_conjTranspose_mul_self_eq_zero_iff.mp ht
  rw [← mul_assoc, hz, zero_mul]

theorem renouTracePsdZero {M σ : Op n K} (hm : M.PosSemidef) (hs : σ.PosSemidef)
    (h : (M * σ).trace = 0) : M * σ = 0 := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  exact (mul_assoc _ _ _).trans (by rw [renouTraceGramZero hs h, mul_zero])

def expectation (σ X : Op n K) := RCLike.re (X * σ).trace

omit [DecidableEq n] in
theorem expectationAdd (σ X Y : Op n K) :
    expectation σ (X + Y) = expectation σ X + expectation σ Y := by
  simp [expectation, add_mul]

omit [DecidableEq n] in
theorem expectationSub (σ X Y : Op n K) :
    expectation σ (X - Y) = expectation σ X - expectation σ Y := by
  simp [expectation, sub_mul]

omit [DecidableEq n] in
theorem expectationSmul (σ X : Op n K) (r : ℝ) :
    expectation σ (r • X) = r * expectation σ X := by
  unfold expectation
  rw [smul_mul_assoc, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]

theorem renouTraceProductNonneg {X σ : Op n K} (hx : X.PosSemidef) (hs : σ.PosSemidef) :
    0 ≤ (X * σ).trace := by
  obtain ⟨L, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hs.nonneg
  rw [star_eq_conjTranspose, trace_mul_cycle']
  simpa [mul_assoc] using (hx.mul_mul_conjTranspose_same L).trace_nonneg

theorem expectationNonneg {X σ : Op n K} (hx : X.PosSemidef) (hs : σ.PosSemidef) :
    0 ≤ expectation σ X := (RCLike.nonneg_iff.mp (renouTraceProductNonneg hx hs)).1

/-- Four commuting pairs of bounded Hermitian contractions forming a CHSH frame. -/
structure ChshFrame (n K : Type*) [RCLike K] [Fintype n] [DecidableEq n] where
  P : Op n K
  Q : Op n K
  U : Op n K
  V : Op n K
  hP : P.IsHermitian
  hQ : Q.IsHermitian
  hU : U.IsHermitian
  hV : V.IsHermitian
  bP : (1 - P * P).PosSemidef
  bQ : (1 - Q * Q).PosSemidef
  bU : (1 - U * U).PosSemidef
  bV : (1 - V * V).PosSemidef
  pu : U * P = P * U
  pv : V * P = P * V
  qu : U * Q = Q * U
  qv : V * Q = Q * V

def ChshFrame.gap (f : ChshFrame n K) (σ : Op n K) :=
  2 * Real.sqrt 2 * RCLike.re σ.trace - expectation σ (chshOp f.P f.Q f.U f.V)

theorem ChshFrame.gapExpansion (f : ChshFrame n K) (σ X Y : Op n K)
    (h : (2 * Real.sqrt 2) • (1 : Op n K) - chshOp f.P f.Q f.U f.V =
      renouScale • (X ^ 2 + Y ^ 2 + chshSlack f.P f.Q f.U f.V)) :
    f.gap σ = renouScale * (expectation σ (X ^ 2) + expectation σ (Y ^ 2) +
      (expectation σ (1 - f.P * f.P) + expectation σ (1 - f.Q * f.Q) +
      expectation σ (1 - f.U * f.U) + expectation σ (1 - f.V * f.V))) := by
  have he := congrArg (expectation σ) h
  dsimp only [chshSlack] at he
  rw [expectationSub, expectationSmul, expectationSmul, expectationAdd, expectationAdd,
    expectationAdd, expectationAdd, expectationAdd] at he
  simpa only [gap, expectation, one_mul] using he

theorem hermitianSquarePsd {X : Op n K} (hx : X.IsHermitian) : (X ^ 2).PosSemidef := by
  simpa only [pow_two, hx.eq] using posSemidef_conjTranspose_mul_self X

theorem ChshFrame.gapNonneg (f : ChshFrame n K) {σ : Op n K} (hs : σ.PosSemidef) :
    0 ≤ f.gap σ := by
  rw [f.gapExpansion _ _ _ (renouChshSosLeft _ _ _ _ f.pu f.pv f.qu f.qv)]
  apply mul_nonneg renouScalePos.le
  have x := f.hP.sub ((f.hU.add f.hV).smul (IsSelfAdjoint.all renouScale))
  have y := f.hQ.sub ((f.hU.sub f.hV).smul (IsSelfAdjoint.all renouScale))
  linarith only [expectationNonneg (hermitianSquarePsd x) hs,
    expectationNonneg (hermitianSquarePsd y) hs, expectationNonneg f.bP hs,
    expectationNonneg f.bQ hs, expectationNonneg f.bU hs, expectationNonneg f.bV hs]

theorem ChshFrame.zeroTerms (f : ChshFrame n ℝ) {σ X Y : Op n ℝ}
    (hs : σ.PosSemidef) (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : (2 * Real.sqrt 2) • (1 : Op n ℝ) - chshOp f.P f.Q f.U f.V =
      renouScale • (X ^ 2 + Y ^ 2 + chshSlack f.P f.Q f.U f.V)) (hz : f.gap σ = 0) :
    X * σ = 0 ∧ Y * σ = 0 ∧ f.P * f.P * σ = σ ∧ f.Q * f.Q * σ = σ ∧
      f.U * f.U * σ = σ ∧ f.V * f.V * σ = σ := by
  have he := f.gapExpansion σ X Y h
  rw [hz, eq_comm, mul_eq_zero, or_iff_right (ne_of_gt renouScalePos)] at he
  have ex := expectationNonneg (hermitianSquarePsd hx) hs
  have ey := expectationNonneg (hermitianSquarePsd hy) hs
  have ep := expectationNonneg f.bP hs
  have eqv := expectationNonneg f.bQ hs
  have eu := expectationNonneg f.bU hs
  have ev := expectationNonneg f.bV hs
  have residual (D : Op n ℝ) (hd : D.IsHermitian) (e : expectation σ (D ^ 2) = 0) :
      D * σ = 0 := by
    apply renouTraceGramZero hs
    rw [hd.eq]
    simpa only [expectation, RCLike.re_to_real, pow_two] using e
  have contract (D : Op n ℝ) (hd : (1 - D * D).PosSemidef)
      (e : expectation σ (1 - D * D) = 0) : D * D * σ = σ := by
    have z := renouTracePsdZero hd hs e
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at z
  exact ⟨residual _ hx (by linarith), residual _ hy (by linarith),
    contract _ f.bP (by linarith), contract _ f.bQ (by linarith),
    contract _ f.bU (by linarith), contract _ f.bV (by linarith)⟩

def networkFrame (m : NetworkModel K a u v c) (b : Fin 4) (i j : Fin 3) (k l : Fin 6) :
    ChshFrame (a × c) K := by
  have ha (t) : (signedAlice m b t).IsHermitian := by
    apply IsHermitian.smul _ (IsSelfAdjoint.all _)
    simp only [leftLift, IsHermitian, conjTranspose_kronecker, (m.hermA t).eq, conjTranspose_one]
  have hc (t) : (rightLift (a := a) (m.C t)).IsHermitian := by
    simp only [rightLift, IsHermitian, conjTranspose_kronecker, (m.hermC t).eq, conjTranspose_one]
  have ba (t) : (1 - signedAlice m b t * signedAlice m b t).PosSemidef := by
    simp only [signedAlice, smul_mul_assoc, mul_smul_comm, smul_smul, renouSignSquare,
      one_smul, leftLift, ← mul_kronecker_mul, one_mul]
    convert (m.boundA t).kronecker (PosSemidef.one (n := c)) using 1
    ext p q
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [one_apply, Prod.ext_iff, sub_apply, h1, h2]
  have bc (t) : (1 - rightLift (a := a) (m.C t) * rightLift (m.C t)).PosSemidef := by
    simp only [rightLift, ← mul_kronecker_mul, one_mul]
    convert (PosSemidef.one (n := a)).kronecker (m.boundC t) using 1
    ext p q
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [one_apply, Prod.ext_iff, sub_apply, h1, h2]
  have cm (r t) : rightLift (m.C t) * signedAlice m b r =
      signedAlice m b r * rightLift (m.C t) := by
    simp only [signedAlice, smul_mul_assoc, mul_smul_comm, (liftCross _ _).1, (liftCross _ _).2]
  exact ⟨_, _, _, _, ha i, ha j, hc k, hc l, ba i, ba j, bc k, bc l,
    cm i k, cm i l, cm j k, cm j l⟩

def blockGap (m : NetworkModel K a u v c) (b : Fin 4) :=
  (networkFrame m b 0 1 0 1).gap (postBobState m b) +
  (networkFrame m b 0 2 2 3).gap (postBobState m b) +
  (networkFrame m b 1 2 4 5).gap (postBobState m b)

theorem blockGapNonneg (m : NetworkModel K a u v c) (b : Fin 4) : 0 ≤ blockGap m b :=
  add_nonneg (add_nonneg (ChshFrame.gapNonneg _ (postBobState_posSemidef m b))
    (ChshFrame.gapNonneg _ (postBobState_posSemidef m b)))
    (ChshFrame.gapNonneg _ (postBobState_posSemidef m b))

theorem renouTotalGap (m : NetworkModel K a u v c) :
    ∑ b, blockGap m b = 6 * Real.sqrt 2 - renouScore m := by
  have ht : ∑ b, RCLike.re (postBobState m b).trace = 1 := by
    rw [← map_sum, ← trace_sum, postBobState_sum, trace_kronecker,
      (renouMarginalTraces m).1, (renouMarginalTraces m).2, one_mul, RCLike.one_re]
  have hb (b) : blockGap m b = 6 * Real.sqrt 2 * RCLike.re (postBobState m b).trace -
      expectation (postBobState m b) (renouBlockOp m b) := by
    simp only [renouBlockOp, expectationAdd]
    unfold blockGap ChshFrame.gap
    change _ - expectation _ (renouPair m b 0 1 0 1) +
      (_ - expectation _ (renouPair m b 0 2 2 3)) + (_ - expectation _ (renouPair m b 1 2 4 5)) = _
    ring
  simp_rw [hb]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht, mul_one]
  rfl

/-- Universal Tsirelson network bound: every finite-dimensional model over `ℝ` or `ℂ`
satisfies `renouScore m ≤ 6 * √2`. -/
theorem renouNetworkLeSixSqrtTwo (m : NetworkModel K a u v c) :
    renouScore m ≤ 6 * Real.sqrt 2 := by
  have h := Finset.sum_nonneg (fun b (_ : b ∈ Finset.univ) => blockGapNonneg m b)
  rwa [renouTotalGap, sub_nonneg] at h

theorem ChshFrame.rigidity (f : ChshFrame n ℝ) {σ : Op n ℝ} (hs : σ.PosSemidef)
    (hz : f.gap σ = 0) :
    f.P * σ = (renouScale • (f.U + f.V)) * σ ∧
    f.Q * σ = (renouScale • (f.U - f.V)) * σ ∧
    f.P * f.P * σ = σ ∧ f.Q * f.Q * σ = σ ∧
    f.P * f.Q * σ = -(f.Q * f.P * σ) := by
  obtain ⟨hp, hq, hp2, hq2, hu2, _⟩ := f.zeroTerms hs
    (f.hP.sub ((f.hU.add f.hV).smul (IsSelfAdjoint.all _)))
    (f.hQ.sub ((f.hU.sub f.hV).smul (IsSelfAdjoint.all _)))
    (renouChshSosLeft _ _ _ _ f.pu f.pv f.qu f.qv) hz
  rw [sub_mul, sub_eq_zero] at hp hq
  refine ⟨hp, hq, hp2, hq2, ?_⟩
  let D := renouScale • (f.P + f.Q)
  obtain ⟨hd, _⟩ := f.zeroTerms hs
    (((f.hP.add f.hQ).smul (IsSelfAdjoint.all _)).sub f.hU)
    (((f.hP.sub f.hQ).smul (IsSelfAdjoint.all _)).sub f.hV)
    (renouChshSosRight _ _ _ _ f.pu f.pv f.qu f.qv) hz
  have hd' : D * σ = f.U * σ := sub_eq_zero.mp ((sub_mul _ _ _).symm.trans hd)
  have comm : D * f.U = f.U * D := by simp [D, add_mul, mul_add, f.pu, f.qu]
  have hsq : D * D * σ = σ := by
    rw [mul_assoc, hd', ← mul_assoc, comm, mul_assoc, hd', ← mul_assoc, hu2]
  simp only [D, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_smul,
    renouScaleSq, hp2, hq2] at hsq
  linear_combination (norm := module) (2 : ℝ) • hsq

omit [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] in
theorem kroneckerSubRight (A : Op a K) (B C : Op c K) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_sub]

/-! ## Finite-Dimensional Real Quantum Nonattainment (`renouScore m < 6√2`) -/

/-- No finite-dimensional real quantum model with two independent sources can attain `6√2`. -/
theorem renouRealNetworkLtSixSqrtTwo (m : RealNetworkModel a u v c) :
    renouScore m < 6 * Real.sqrt 2 := by
  refine lt_of_le_of_ne (renouNetworkLeSixSqrtTwo m) ?_
  intro hEq
  have hsumGap : ∑ b : Fin 4, blockGap m b = 0 := by
    rw [renouTotalGap, hEq, sub_self]
  have hGapZero : ∀ b : Fin 4, blockGap m b = 0 := fun b =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => blockGapNonneg m i).mp hsumGap b (Finset.mem_univ b)
  let LA : Fin 3 → Op (a × c) ℝ := fun i => leftLift (c := c) (m.A i)
  let D0 : Op c ℝ := renouScale • (m.C 0 + m.C 1)
  let D1 : Op c ℝ := renouScale • (m.C 0 - m.C 1)
  let D2 : Op c ℝ := renouScale • (m.C 2 - m.C 3)
  let RD0 : Op (a × c) ℝ := rightLift (a := a) D0
  let RD1 : Op (a × c) ℝ := rightLift (a := a) D1
  let RD2 : Op (a × c) ℝ := rightLift (a := a) D2
  have hcomm (i : Fin 3) (R : Op c ℝ) : LA i * rightLift (a := a) R = rightLift (a := a) R * LA i :=
    (liftCross (m.A i) R).1.trans (liftCross (m.A i) R).2.symm
  have hbranch (b : Fin 4) :
      LA 0 * (LA 1 * (LA 2 * postBobState m b)) = -(RD2 * (RD1 * (RD0 * postBobState m b))) ∧
      LA 0 * (LA 1 * (LA 2 * postBobState m b)) = -(LA 2 * (LA 1 * (LA 0 * postBobState m b))) ∧
      LA 2 * (LA 1 * (LA 0 * (LA 0 * (LA 1 * (LA 2 * postBobState m b))))) = postBobState m b := by
    have hgb := hGapZero b
    unfold blockGap at hgb
    have h01 := ChshFrame.gapNonneg (networkFrame m b 0 1 0 1) (postBobState_posSemidef m b)
    have h02 := ChshFrame.gapNonneg (networkFrame m b 0 2 2 3) (postBobState_posSemidef m b)
    have h12 := ChshFrame.gapNonneg (networkFrame m b 1 2 4 5) (postBobState_posSemidef m b)
    have hz01 : (networkFrame m b 0 1 0 1).gap (postBobState m b) = 0 := by linarith
    have hz02 : (networkFrame m b 0 2 2 3).gap (postBobState m b) = 0 := by linarith
    have hz12 : (networkFrame m b 1 2 4 5).gap (postBobState m b) = 0 := by linarith
    obtain ⟨hp01, hq01, hp2_01, hq2_01, ha01⟩ :=
      (networkFrame m b 0 1 0 1).rigidity (postBobState_posSemidef m b) hz01
    obtain ⟨_, hq02, _, hq2_02, ha02⟩ :=
      (networkFrame m b 0 2 2 3).rigidity (postBobState_posSemidef m b) hz02
    obtain ⟨_, _, _, _, ha12⟩ :=
      (networkFrame m b 1 2 4 5).rigidity (postBobState_posSemidef m b) hz12
    have hsign_cancel (i : Fin 3) (X Y : Op (a × c) ℝ)
        (h : (renouSign b i • LA i) * X = Y) : LA i * X = renouSign b i • Y := by
      have h1 := congrArg (renouSign b i • ·) h
      simpa only [smul_mul_assoc, smul_smul, renouSignSquare, one_smul] using h1
    have hsq_strip (i : Fin 3)
        (h : signedAlice m b i * signedAlice m b i * postBobState m b = postBobState m b) :
        LA i * (LA i * postBobState m b) = postBobState m b := by
      simpa only [signedAlice, smul_mul_assoc, mul_smul_comm, smul_smul, renouSignSquare,
        one_smul, mul_assoc] using h
    have hanti_strip (i j : Fin 3)
        (h : signedAlice m b i * signedAlice m b j * postBobState m b =
          -(signedAlice m b j * signedAlice m b i * postBobState m b)) :
        LA i * (LA j * postBobState m b) = -(LA j * (LA i * postBobState m b)) := by
      have h1 := congrArg ((renouSign b i * renouSign b j) • ·) h
      simp only [signedAlice, smul_mul_assoc, mul_smul_comm, smul_smul, smul_neg, mul_assoc] at h1
      have hsqij : renouSign b i * (renouSign b j * (renouSign b i * renouSign b j)) = 1 := by
        calc
          renouSign b i * (renouSign b j * (renouSign b i * renouSign b j))
              = (renouSign b i * renouSign b i) * (renouSign b j * renouSign b j) := by ring
          _ = 1 := by rw [renouSignSquare, renouSignSquare, one_mul]
      have hsqji : renouSign b i * (renouSign b j * (renouSign b j * renouSign b i)) = 1 := by
        calc
          renouSign b i * (renouSign b j * (renouSign b j * renouSign b i))
              = (renouSign b i * renouSign b i) * (renouSign b j * renouSign b j) := by ring
          _ = 1 := by rw [renouSignSquare, renouSignSquare, one_mul]
      simpa only [hsqij, hsqji, one_smul] using h1
    have hA0 : LA 0 * postBobState m b = renouSign b 0 • (RD0 * postBobState m b) := by
      have h := hsign_cancel 0 (postBobState m b) _ hp01
      simpa only [RD0, D0, rightLift, kronecker_smul, kronecker_add] using h
    have hA1 : LA 1 * postBobState m b = renouSign b 1 • (RD1 * postBobState m b) := by
      have h := hsign_cancel 1 (postBobState m b) _ hq01
      simpa only [RD1, D1, rightLift, kronecker_smul, kroneckerSubRight] using h
    have hA2 : LA 2 * postBobState m b = renouSign b 2 • (RD2 * postBobState m b) := by
      have h := hsign_cancel 2 (postBobState m b) _ hq02
      simpa only [RD2, D2, rightLift, kronecker_smul, kroneckerSubRight] using h
    have hA0sq : LA 0 * (LA 0 * postBobState m b) = postBobState m b := hsq_strip 0 hp2_01
    have hA1sq : LA 1 * (LA 1 * postBobState m b) = postBobState m b := hsq_strip 1 hq2_01
    have hA2sq : LA 2 * (LA 2 * postBobState m b) = postBobState m b := hsq_strip 2 hq2_02
    have h01a : LA 0 * (LA 1 * postBobState m b) = -(LA 1 * (LA 0 * postBobState m b)) :=
      hanti_strip 0 1 ha01
    have h02a : LA 0 * (LA 2 * postBobState m b) = -(LA 2 * (LA 0 * postBobState m b)) :=
      hanti_strip 0 2 ha02
    have h12a : LA 1 * (LA 2 * postBobState m b) = -(LA 2 * (LA 1 * postBobState m b)) :=
      hanti_strip 1 2 ha12
    have hprodSign : renouSign b 2 * (renouSign b 1 * renouSign b 0) = -1 := by
      have h := (renouSignTable b).2.2.2
      change renouSign b 0 * renouSign b 1 * renouSign b 2 = -1 at h
      linarith
    have hEq1 : LA 0 * (LA 1 * (LA 2 * postBobState m b)) =
        -(RD2 * (RD1 * (RD0 * postBobState m b))) := by
      calc
        LA 0 * (LA 1 * (LA 2 * postBobState m b))
            = LA 0 * (LA 1 * (renouSign b 2 • (RD2 * postBobState m b))) := by rw [hA2]
        _ = renouSign b 2 • (LA 0 * (LA 1 * (RD2 * postBobState m b))) := by
              simp only [mul_smul_comm]
        _ = renouSign b 2 • (RD2 * (LA 0 * (LA 1 * postBobState m b))) := by
              rw [← mul_assoc (LA 1) RD2, hcomm 1 D2, mul_assoc RD2 (LA 1),
                ← mul_assoc (LA 0) RD2, hcomm 0 D2, mul_assoc RD2 (LA 0)]
        _ = renouSign b 2 • (RD2 * (LA 0 * (renouSign b 1 • (RD1 * postBobState m b)))) := by
              rw [hA1]
        _ = (renouSign b 2 * renouSign b 1) • (RD2 * (RD1 * (LA 0 * postBobState m b))) := by
              simp only [mul_smul_comm, smul_smul]
              rw [← mul_assoc (LA 0) RD1, hcomm 0 D1, mul_assoc RD1 (LA 0)]
        _ = (renouSign b 2 * (renouSign b 1 * renouSign b 0)) •
              (RD2 * (RD1 * (RD0 * postBobState m b))) := by
              rw [hA0]
              simp only [mul_smul_comm, smul_smul, mul_assoc]
        _ = -(RD2 * (RD1 * (RD0 * postBobState m b))) := by rw [hprodSign, neg_one_smul]
    have hEq2 : LA 0 * (LA 1 * (LA 2 * postBobState m b)) =
        -(LA 2 * (LA 1 * (LA 0 * postBobState m b))) := by
      calc
        LA 0 * (LA 1 * (LA 2 * postBobState m b))
            = -(LA 0 * (LA 2 * (LA 1 * postBobState m b))) := by rw [h12a, mul_neg]
        _ = -(renouSign b 1 • (RD1 * (LA 0 * (LA 2 * postBobState m b)))) := by
              rw [hA1]
              simp only [mul_smul_comm]
              rw [← mul_assoc (LA 2) RD1, hcomm 2 D1, mul_assoc RD1 (LA 2),
                ← mul_assoc (LA 0) RD1, hcomm 0 D1, mul_assoc RD1 (LA 0)]
        _ = renouSign b 1 • (RD1 * (LA 2 * (LA 0 * postBobState m b))) := by
              rw [h02a, mul_neg, smul_neg, neg_neg]
        _ = LA 2 * (LA 0 * (LA 1 * postBobState m b)) := by
              rw [hA1]
              simp only [mul_smul_comm]
              rw [← mul_assoc (LA 0) RD1, hcomm 0 D1, mul_assoc RD1 (LA 0),
                ← mul_assoc (LA 2) RD1, hcomm 2 D1, mul_assoc RD1 (LA 2)]
        _ = -(LA 2 * (LA 1 * (LA 0 * postBobState m b))) := by rw [h01a, mul_neg]
    have hEq3 : LA 2 * (LA 1 * (LA 0 * (LA 0 * (LA 1 * (LA 2 * postBobState m b))))) =
        postBobState m b := by
      have hstep0 : LA 0 * (LA 0 * (LA 1 * (LA 2 * postBobState m b))) =
          LA 1 * (LA 2 * postBobState m b) := by
        rw [hA2]
        simp only [mul_smul_comm]
        rw [← mul_assoc (LA 1) RD2, hcomm 1 D2, mul_assoc RD2 (LA 1), hA1]
        simp only [mul_smul_comm]
        rw [← mul_assoc (LA 0) RD2, hcomm 0 D2, mul_assoc RD2 (LA 0),
          ← mul_assoc (LA 0) RD1, hcomm 0 D1, mul_assoc RD1 (LA 0),
          ← mul_assoc (LA 0) RD2, hcomm 0 D2, mul_assoc RD2 (LA 0),
          ← mul_assoc (LA 0) RD1, hcomm 0 D1, mul_assoc RD1 (LA 0), hA0sq]
      have hstep1 : LA 1 * (LA 1 * (LA 2 * postBobState m b)) = LA 2 * postBobState m b := by
        rw [hA2]
        simp only [mul_smul_comm]
        rw [← mul_assoc (LA 1) RD2, hcomm 1 D2, mul_assoc RD2 (LA 1),
          ← mul_assoc (LA 1) RD2, hcomm 1 D2, mul_assoc RD2 (LA 1), hA1sq]
      rw [hstep0, hstep1, hA2sq]
    exact ⟨hEq1, hEq2, hEq3⟩
  let ρA := partialTraceB m.ρAB₁
  let ρC := partialTraceA m.ρB₂C
  let J := m.A 0 * m.A 1 * m.A 2
  let K := m.A 2 * m.A 1 * m.A 0
  let R := D2 * D1 * D0
  have hsum1 : leftLift (c := c) J * (ρA ⊗ₖ ρC) = -(rightLift (a := a) R * (ρA ⊗ₖ ρC)) := by
    rw [← postBobState_sum m, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := (hbranch b).1
    have hL : leftLift (c := c) J = LA 0 * LA 1 * LA 2 := by
      simp [J, LA, leftLift, ← mul_kronecker_mul]
    have hR : rightLift (a := a) R = RD2 * RD1 * RD0 := by
      simp [R, RD2, RD1, RD0, rightLift, ← mul_kronecker_mul]
    simpa only [hL, hR, mul_assoc] using hb
  have hsum2 : leftLift (c := c) J * (ρA ⊗ₖ ρC) = -(leftLift (c := c) K * (ρA ⊗ₖ ρC)) := by
    rw [← postBobState_sum m, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := (hbranch b).2.1
    have hL : leftLift (c := c) J = LA 0 * LA 1 * LA 2 := by
      simp [J, LA, leftLift, ← mul_kronecker_mul]
    have hK : leftLift (c := c) K = LA 2 * LA 1 * LA 0 := by
      simp [K, LA, leftLift, ← mul_kronecker_mul]
    simpa only [hL, hK, mul_assoc] using hb
  have hsum3 : leftLift (c := c) K * (leftLift (c := c) J * (ρA ⊗ₖ ρC)) = ρA ⊗ₖ ρC := by
    rw [← postBobState_sum m, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := (hbranch b).2.2
    have hL : leftLift (c := c) J = LA 0 * LA 1 * LA 2 := by
      simp [J, LA, leftLift, ← mul_kronecker_mul]
    have hK : leftLift (c := c) K = LA 2 * LA 1 * LA 0 := by
      simp [K, LA, leftLift, ← mul_kronecker_mul]
    simpa only [hL, hK, mul_assoc] using hb
  have htrA : ρA.trace = 1 := (renouMarginalTraces m).1
  have htrC : ρC.trace = 1 := (renouMarginalTraces m).2
  have hsymρA : ρAᵀ = ρA := by
    ext i j
    simp only [ρA, partialTraceB, transpose_apply, of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsym := m.leftPSD.isHermitian
    simpa [IsHermitian, conjTranspose_apply] using congrFun (congrFun hsym.eq (i, k)) (j, k)
  have hKJ : Kᵀ = J := by
    have h0 : (m.A 0)ᵀ = m.A 0 := by simpa [IsHermitian] using (m.hermA 0).eq
    have h1 : (m.A 1)ᵀ = m.A 1 := by simpa [IsHermitian] using (m.hermA 1).eq
    have h2 : (m.A 2)ᵀ = m.A 2 := by simpa [IsHermitian] using (m.hermA 2).eq
    simp [K, J, transpose_mul, h0, h1, h2, mul_assoc]
  have htrKJ : (K * ρA).trace = (J * ρA).trace := by
    calc
      (K * ρA).trace = (K * ρA)ᵀ.trace := (trace_transpose _).symm
      _ = (ρAᵀ * Kᵀ).trace := by rw [transpose_mul]
      _ = (ρA * J).trace := by rw [hsymρA, hKJ]
      _ = (J * ρA).trace := trace_mul_comm _ _
  have htrNeg : (J * ρA).trace = -(K * ρA).trace := by
    have ht := congrArg Matrix.trace hsum2
    simp only [leftLift, ← mul_kronecker_mul, one_mul, trace_neg, trace_kronecker, htrC, mul_one] at ht
    exact ht
  have htrZero : (K * ρA).trace = 0 := by linarith
  have hcontra := congrArg (fun M => (leftLift (c := c) K * M).trace) hsum1
  dsimp only at hcontra
  rw [hsum3, mul_neg, trace_neg] at hcontra
  have hLHS : (ρA ⊗ₖ ρC).trace = 1 := by rw [trace_kronecker, htrA, htrC, mul_one]
  have hRHS : (leftLift (c := c) K * (rightLift (a := a) R * (ρA ⊗ₖ ρC))).trace = 0 := by
    rw [← mul_assoc, (liftCross K R).1, ← mul_kronecker_mul, trace_kronecker, htrZero, zero_mul]
  rw [hLHS, hRHS, neg_zero] at hcontra
  norm_num at hcontra

/-- Exact nonattainment under independent real sources. -/
theorem renouRealNetworkStrictlyBelowSixSqrtTwo (m : RealNetworkModel a u v c) :
    renouScore m ≠ 6 * Real.sqrt 2 :=
  ne_of_lt (renouRealNetworkLtSixSqrtTwo m)

/-! ## Explicit 4-Qubit Complex Witness & Attainment (`renouScore = 6√2`) -/

def bellVec (b : Fin 4) : Fin 2 × Fin 2 → ℂ :=
  let s : ℂ := (renouScale : ℂ)
  match b with
  | 0 => fun p => if p = (0, 0) then s else if p = (1, 1) then s else 0
  | 1 => fun p => if p = (0, 0) then s else if p = (1, 1) then -s else 0
  | 2 => fun p => if p = (0, 1) then s else if p = (1, 0) then s else 0
  | 3 => fun p => if p = (0, 1) then s else if p = (1, 0) then -s else 0

def bellProj (b : Fin 4) : Op (Fin 2 × Fin 2) ℂ :=
  vecMulVec (bellVec b) (star (bellVec b))

theorem bellProjPosSemidef (b : Fin 4) : (bellProj b).PosSemidef := by
  let M : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ := of fun _ p => star (bellVec b p)
  have hEq : bellProj b = Mᴴ * M := by
    ext i j
    simp [bellProj, vecMulVec_apply, M, mul_apply, conjTranspose_apply]
  rw [hEq]
  exact posSemidef_conjTranspose_mul_self M

theorem bellProjSumOne : ∑ b : Fin 4, bellProj b = 1 := by
  have hs : (renouScale : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, renouScaleSq]
    norm_num
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [sum_apply, Fin.sum_univ_four, one_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bellProj, bellVec, vecMulVec_apply, ← sq, hs] <;> norm_num

/-- Identify the first Bell effect with `bellPhiPlusMat`. -/
theorem bellProjZeroEqBellPhiPlus : bellProj 0 = bellPhiPlusMat := by
  have hs : (renouScale : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, renouScaleSq]
    norm_num
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bellProj, bellVec, vecMulVec_apply, bellPhiPlusMat, ← sq, hs]

theorem bellProjZeroTrace : (bellProj 0).trace = 1 := by
  rw [bellProjZeroEqBellPhiPlus, bellPhiPlusMat_trace]

def renouComplexA : Fin 3 → Op (Fin 2) ℂ :=
  ![pauliZ, pauliX, pauliY]

def renouComplexC : Fin 6 → Op (Fin 2) ℂ :=
  let s : ℂ := (renouScale : ℂ)
  ![s • (pauliZ + pauliX),
    s • (pauliZ - pauliX),
    s • (pauliZ + pauliY),
    s • (pauliZ - pauliY),
    s • (pauliX + pauliY),
    s • (pauliX - pauliY)]

theorem renouComplexAHermAndSq (i : Fin 3) :
    (renouComplexA i).IsHermitian ∧ renouComplexA i * renouComplexA i = 1 := by
  fin_cases i
  · exact ⟨pauliZ_isHermitian, pauliZ_sq⟩
  · exact ⟨pauliX_isHermitian, pauliX_sq⟩
  · exact ⟨pauliY_isHermitian, pauliY_sq⟩

theorem renouComplexCHermAndSq (j : Fin 6) :
    (renouComplexC j).IsHermitian ∧ renouComplexC j * renouComplexC j = 1 := by
  have hs : (renouScale : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, renouScaleSq]
    norm_num
  fin_cases j <;>
    constructor <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [renouComplexC, pauliZ, pauliX, pauliY, conjTranspose_apply, mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [hs, Complex.I_sq] <;>
      try norm_num)

/-- Explicit 4-qubit complex witness using two `|Φ⁺⟩⟨Φ⁺|` sources, Bell basis POVM at Bob,
Pauli observables `(Z, X, Y)` at Alice, and rotated diagonals at Charlie. -/
def renouComplexWitness : ComplexNetworkModel (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  ρAB₁ := bellPhiPlusMat
  ρB₂C := bellPhiPlusMat
  leftPSD := bellProjZeroEqBellPhiPlus ▸ bellProjPosSemidef 0
  rightPSD := bellProjZeroEqBellPhiPlus ▸ bellProjPosSemidef 0
  leftTrace := bellPhiPlusMat_trace
  rightTrace := bellPhiPlusMat_trace
  N := bellProj
  effectPSD := bellProjPosSemidef
  complete := bellProjSumOne
  A := renouComplexA
  C := renouComplexC
  hermA := fun i => (renouComplexAHermAndSq i).1
  hermC := fun j => (renouComplexCHermAndSq j).1
  boundA := fun i => by rw [(renouComplexAHermAndSq i).2, sub_self]; exact PosSemidef.zero
  boundC := fun j => by rw [(renouComplexCHermAndSq j).2, sub_self]; exact PosSemidef.zero

theorem bellVecStar (b : Fin 4) (p : Fin 2 × Fin 2) : star (bellVec b p) = bellVec b p := by
  fin_cases b <;> dsimp [bellVec] <;> split_ifs <;> simp

theorem renouComplexWitnessPostBob (b : Fin 4) :
    postBobState renouComplexWitness b = ((1 / 4 : ℝ) : ℂ) • bellProj b := by
  have hsymm (p q : Fin 2 × Fin 2) : bellProj b q p = bellProj b p q := by
    change bellVec b q * star (bellVec b p) = bellVec b p * star (bellVec b q)
    rw [bellVecStar, bellVecStar, mul_comm]
  ext ⟨i, h⟩ ⟨j, t⟩
  simp only [postBobState, renouComplexWitness, bellPhiPlusMat, of_apply, smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  have hterm (k1 k2 l1 l2 : Fin 2) :
      bellProj b (l1, l2) (k1, k2) *
        ((if i = k1 ∧ j = l1 then (1 / 2 : ℂ) else 0) *
         (if k2 = h ∧ l2 = t then (1 / 2 : ℂ) else 0)) =
      if k1 = i ∧ k2 = h ∧ l1 = j ∧ l2 = t then ((1 / 4 : ℝ) : ℂ) * bellProj b (i, h) (j, t)
      else 0 := by
    by_cases h1 : k1 = i ∧ k2 = h ∧ l1 = j ∧ l2 = t
    · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hsymm (k1, k2) (l1, l2)]
      norm_num
      ring
    · rw [if_neg h1]
      split_ifs with ha hb
      · exfalso
        exact h1 ⟨ha.1.symm, hb.1, ha.2.symm, hb.2⟩
      · ring
      · ring
      · ring
  simp_rw [hterm]
  fin_cases i <;> fin_cases h <;> fin_cases j <;> fin_cases t <;> simp

/-- Exact complex attainment: `renouScore renouComplexWitness = 6 * √2`. -/
theorem renouComplexNetworkAttainsSixSqrtTwo :
    renouScore renouComplexWitness = 6 * Real.sqrt 2 := by
  have hs2 : (renouScale : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, renouScaleSq]
    norm_num
  have hterm (b : Fin 4) :
      RCLike.re ((renouBlockOp renouComplexWitness b * postBobState renouComplexWitness b).trace) =
        (3 / 2) * Real.sqrt 2 := by
    rw [renouComplexWitnessPostBob b]
    have hP01 : renouComplexWitness.C 0 + renouComplexWitness.C 1 =
        (2 * (renouScale : ℂ)) • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [renouComplexWitness, renouComplexC, pauliZ, pauliX] <;> ring
    have hM01 : renouComplexWitness.C 0 - renouComplexWitness.C 1 =
        (2 * (renouScale : ℂ)) • pauliX := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [renouComplexWitness, renouComplexC, pauliZ, pauliX] <;> ring
    have hP23 : renouComplexWitness.C 2 + renouComplexWitness.C 3 =
        (2 * (renouScale : ℂ)) • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [renouComplexWitness, renouComplexC, pauliZ, pauliY] <;> ring
    have hM23 : renouComplexWitness.C 2 - renouComplexWitness.C 3 =
        (2 * (renouScale : ℂ)) • pauliY := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [renouComplexWitness, renouComplexC, pauliZ, pauliY] <;> ring
    have hP45 : renouComplexWitness.C 4 + renouComplexWitness.C 5 =
        (2 * (renouScale : ℂ)) • pauliX := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [renouComplexWitness, renouComplexC, pauliX, pauliY] <;> ring
    have hM45 : renouComplexWitness.C 4 - renouComplexWitness.C 5 =
        (2 * (renouScale : ℂ)) • pauliY := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [renouComplexWitness, renouComplexC, pauliX, pauliY] <;> ring
    have hZZ : ((pauliZ ⊗ₖ pauliZ) * bellProj b).trace = (renouSignZ b : ℂ) := by
      fin_cases b <;>
        (simp [trace, diag, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          pauliZ, bellProj, bellVec, vecMulVec_apply, renouSignZ, ← sq, hs2];
         norm_num)
    have hXX : ((pauliX ⊗ₖ pauliX) * bellProj b).trace = (renouSignX b : ℂ) := by
      fin_cases b <;>
        (simp [trace, diag, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          pauliX, bellProj, bellVec, vecMulVec_apply, renouSignX, ← sq, hs2];
         norm_num)
    have hYY : ((pauliY ⊗ₖ pauliY) * bellProj b).trace = (renouSignY b : ℂ) := by
      fin_cases b <;>
        (simp [trace, diag, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          pauliY, bellProj, bellVec, vecMulVec_apply, renouSignY, ← sq, hs2];
         norm_num)
    have hpair (i j : Fin 3) (k l : Fin 6) :
        renouPair renouComplexWitness b i j k l =
          renouSign b i • (renouComplexWitness.A i ⊗ₖ (renouComplexWitness.C k + renouComplexWitness.C l)) +
          renouSign b j • (renouComplexWitness.A j ⊗ₖ (renouComplexWitness.C k - renouComplexWitness.C l)) := by
      simp [renouPair, chshOp, signedAlice, rightLift, leftLift, ← kronecker_add,
        ← kroneckerSubRight, ← mul_kronecker_mul]
    rw [renouBlockOp, hpair 0 1 0 1, hpair 0 2 2 3, hpair 1 2 4 5,
      hP01, hM01, hP23, hM23, hP45, hM45]
    change (((renouSignZ b • (pauliZ ⊗ₖ ((2 * (renouScale : ℂ)) • pauliZ)) +
        renouSignX b • (pauliX ⊗ₖ ((2 * (renouScale : ℂ)) • pauliX))) +
      (renouSignZ b • (pauliZ ⊗ₖ ((2 * (renouScale : ℂ)) • pauliZ)) +
        renouSignY b • (pauliY ⊗ₖ ((2 * (renouScale : ℂ)) • pauliY))) +
      (renouSignX b • (pauliX ⊗ₖ ((2 * (renouScale : ℂ)) • pauliX)) +
        renouSignY b • (pauliY ⊗ₖ ((2 * (renouScale : ℂ)) • pauliY)))) *
      (((1 / 4 : ℝ) : ℂ) • bellProj b)).trace.re = (3 / 2) * Real.sqrt 2
    simp only [kronecker_smul, add_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul,
      hZZ, hXX, hYY, Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul, Complex.real_smul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul, Complex.ofReal_re, renouScale]
    obtain ⟨hz, hx, hy, _⟩ := renouSignTable b
    linear_combination (1 / 2 * Real.sqrt 2) * hz + (1 / 2 * Real.sqrt 2) * hx +
      (1 / 2 * Real.sqrt 2) * hy
  unfold renouScore
  simp_rw [hterm]
  norm_num [Fin.sum_univ_four]
  ring

/-- Headline Renou et al. (2021) separation: the explicit 4-qubit complex witness strictly beats
every finite-dimensional independent-source real quantum network model. -/
theorem renouComplexStrictlyBeatsEveryRealNetwork (m : RealNetworkModel a u v c) :
    renouScore m < renouScore renouComplexWitness := by
  rw [renouComplexNetworkAttainsSixSqrtTwo]
  exact renouRealNetworkLtSixSqrtTwo m

end
end Dao.Analysis.Geometry.RenouNetwork
