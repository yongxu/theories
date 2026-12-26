import Dao.Analysis.Dynamics.SymmetryFlowBridge
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Lie Algebra Commutants, Matrix Exponential Flows & `so(3)`

**Main theorem.** `infinitesimalMetricConserved`: whenever `Hᵀ * M + M * H = 0`, the quadratic form defined by `M` is conserved along the matrix exponential flow `matExpFlow H t *ᵥ x₀` for all `t : ℝ`.

Proved inside this model:
1. **Lie Algebra Commutants & Invariant Submodules**:
   - `commutantLieSubalgebra`: for any Lie algebra `L` over `R` and any subset `S : Set L`, the
     centralizer `{x : L | ∀ s ∈ S, ⁅s, x⁆ = 0}` is a `LieSubalgebra R L` (closed under bracket
     by the Jacobi/Leibniz identity).
   - `lieModuleCommutantSubalgebra`: for any Lie module `M` over `L` and subset `S : Set L`, the
     endomorphisms commuting with the action of every `s ∈ S` form a `LieSubalgebra` of
     `Module.End R M`.
   - `lieModuleCommutantPreserved`: any `f : Module.End R M` commuting with the action of `S`
     intertwines the action, preserves the fixed/annihilated submodule `{m | ∀ s ∈ S, ⁅s, m⁆ = 0}`,
     preserves every eigenspace `{m | ⁅s, m⁆ = μ • m}` (`s ∈ S`), and preserves `ker f` and
     `range f` as `S`-invariant submodules.
2. **Matrix Exponential One-Parameter Group Flows**:
   - `matExpFlow A t = NormedSpace.exp (t • A)` for `A : Matrix n n ℝ`, with `matExpFlowZero`,
     `matExpFlowAdd`, `matExpFlowNegMul`, and bridge instances `matExpGroupFlow` / `matExpSemiFlow`
     reusing `SymmetryFlowBridge.GroupFlow` and `SymmetryFlowBridge.SemiFlow`.
   - `hasDerivAtMatExpFlow` / `hasDerivAtMatExpFlowRight` (under `Matrix.Norms.Operator`) and
     norm-independent entrywise/trajectory derivatives `hasDerivAtMatExpFlowEntry` and
     `hasDerivAtMatExpTraj`.
   - `commutingGeneratorsCommuteFlows`, `matExpFlowAddGenerators`, `matExpFlowTranspose`,
     `matExpFlowOrthogonalOfSkew`, and `matExpFlowIntertwinesOfCommute`.
3. **Infinitesimal Symmetry & Metric Conservation**:
   - `matExpFlowEqOfDeriv`: ODE uniqueness lemma identifying a differentiable matrix curve solving
     `R' = A * R`, `R 0 = 1` with `matExpFlow A`.
   - `matExpFlowPreservesMetricMatrix` and `infinitesimalMetricConserved`: whenever
     `Hᵀ * M + M * H = 0`, both the bilinear form matrix `(matExpFlow H t)ᵀ * M * matExpFlow H t = M`
     and the quadratic form `dotProduct (x t) (M *ᵥ x t)` along `x t = matExpFlow H t *ᵥ x₀` are
     conserved for all `t : ℝ` via vanishing derivative.
   - `euclideanNormSqConservedOfSkew`: special case `M = 1` for skew-symmetric `Hᵀ = -H`.
4. **Concrete Non-Abelian `so(3)` & Non-Commuting Finite Rotations**:
   - Explicit skew-symmetric 3×3 generators `jx`, `jy`, `jz` and exact rotation curves `rx`, `ry`,
     `rz` proved equal to `matExpFlow jx`, `matExpFlow jy`, `matExpFlow jz` for all `t : ℝ`.
   - `so3LieAlgebraAndNonCommutingFlows`: proves `⁅jx, jy⁆ = jz`, `⁅jy, jz⁆ = jx`, `⁅jz, jx⁆ = jy`,
     membership in `skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ)`, Euclidean norm conservation for all
     `t : ℝ` along every `so(3)` flow, and explicit non-commutativity of finite `π/2` rotations
     `matExpFlow jx (π/2) * matExpFlow jy (π/2) ≠ matExpFlow jy (π/2) * matExpFlow jx (π/2)`.

External assumptions & scope:
- Rank-1 Mathlib module (`Dao.Analysis.Dynamics`).
- Does not claim that any empirical physical or software system realizes a given Lie algebra flow.
-/

namespace Dao.Analysis.Dynamics.LieAlgebraDynamics

open Dao.Analysis.Dynamics.SymmetryFlowBridge
open NormedSpace
open scoped BigOperators Matrix

/-! ## 1. Lie Algebra Commutants & Invariant Submodules -/

section LieCommutants

variable {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The centralizer (commutant) `{x : L | ∀ s ∈ S, ⁅s, x⁆ = 0}` of a subset `S : Set L`
forms a `LieSubalgebra R L`, with bracket closure following from the Leibniz/Jacobi identity. -/
def commutantLieSubalgebra (S : Set L) : LieSubalgebra R L where
  carrier := {x : L | ∀ s ∈ S, ⁅s, x⁆ = 0}
  add_mem' {x y} hx hy s hs := by
    rw [lie_add, hx s hs, hy s hs, add_zero]
  zero_mem' s _ := by
    rw [lie_zero]
  smul_mem' c x hx s hs := by
    rw [lie_smul, hx s hs, smul_zero]
  lie_mem' {x y} hx hy s hs := by
    rw [leibniz_lie, hx s hs, hy s hs, zero_lie, lie_zero, add_zero]

theorem memCommutantLieSubalgebraIff (S : Set L) (x : L) :
    x ∈ commutantLieSubalgebra (R := R) S ↔ ∀ s ∈ S, ⁅s, x⁆ = 0 := Iff.rfl

theorem commutantLieSubalgebraAntitone {S₁ S₂ : Set L} (h : S₁ ⊆ S₂) :
    commutantLieSubalgebra (R := R) S₂ ≤ commutantLieSubalgebra (R := R) S₁ := by
  intro x hx s hs
  exact hx s (h hs)

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The endomorphisms of a Lie module `M` that commute with the action of every `s ∈ S`
form a `LieSubalgebra` of `Module.End R M`. -/
def lieModuleCommutantSubalgebra (S : Set L) : LieSubalgebra R (Module.End R M) where
  carrier := {f : Module.End R M | ∀ s ∈ S, ∀ m : M, f ⁅s, m⁆ = ⁅s, f m⁆}
  add_mem' {f g} hf hg s hs m := by
    simp only [LinearMap.add_apply, hf s hs m, hg s hs m, lie_add]
  zero_mem' s _ m := by
    simp only [LinearMap.zero_apply, lie_zero]
  smul_mem' c f hf s hs m := by
    simp only [LinearMap.smul_apply, hf s hs m, lie_smul]
  lie_mem' {f g} hf hg s hs m := by
    change f (g ⁅s, m⁆) - g (f ⁅s, m⁆) = ⁅s, f (g m) - g (f m)⁆
    rw [hg s hs m, hf s hs (g m), hf s hs m, hg s hs (f m), lie_sub]

/-- The Lie-action eigenspace `{m : M | ⁅s, m⁆ = μ • m}` associated with `s : L` and scalar `μ`. -/
def lieEigenspace (s : L) (μ : R) : Submodule R M where
  carrier := {m : M | ⁅s, m⁆ = μ • m}
  add_mem' {u v} hu hv := by
    change ⁅s, u + v⁆ = μ • (u + v)
    rw [lie_add, hu, hv, smul_add]
  zero_mem' := by
    change ⁅s, (0 : M)⁆ = μ • (0 : M)
    rw [lie_zero, smul_zero]
  smul_mem' c m hm := by
    change ⁅s, c • m⁆ = μ • (c • m)
    rw [lie_smul, hm, smul_comm]

/-- The annihilated (infinitesimally invariant) submodule `{m : M | ∀ s ∈ S, ⁅s, m⁆ = 0}`. -/
def lieFixedSubmodule (S : Set L) : Submodule R M where
  carrier := {m : M | ∀ s ∈ S, ⁅s, m⁆ = 0}
  add_mem' {u v} hu hv s hs := by
    rw [lie_add, hu s hs, hv s hs, add_zero]
  zero_mem' s _ := lie_zero s
  smul_mem' c m hm s hs := by
    rw [lie_smul, hm s hs, smul_zero]

/-- An endomorphism `f` in `lieModuleCommutantSubalgebra S` intertwines the action of `S`,
preserves `lieFixedSubmodule S`, preserves every `lieEigenspace s μ` (`s ∈ S`), and leaves both
`LinearMap.ker f` and `LinearMap.range f` invariant under every `s ∈ S`. -/
theorem lieModuleCommutantPreserved (S : Set L) (f : Module.End R M)
    (hf : f ∈ lieModuleCommutantSubalgebra (R := R) (M := M) S) :
    (∀ s ∈ S, ∀ m : M, f ⁅s, m⁆ = ⁅s, f m⁆) ∧
    (∀ {m : M}, m ∈ lieFixedSubmodule (R := R) (M := M) S →
      f m ∈ lieFixedSubmodule (R := R) (M := M) S) ∧
    (∀ s ∈ S, ∀ μ : R, ∀ {m : M}, m ∈ lieEigenspace (R := R) (M := M) s μ →
      f m ∈ lieEigenspace (R := R) (M := M) s μ) ∧
    (∀ s ∈ S, ∀ {m : M}, m ∈ LinearMap.ker f → ⁅s, m⁆ ∈ LinearMap.ker f) ∧
    (∀ s ∈ S, ∀ {m : M}, m ∈ LinearMap.range f → ⁅s, m⁆ ∈ LinearMap.range f) := by
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · intro m hm s hs
    rw [← hf s hs m, hm s hs, map_zero]
  · intro s hs μ m hm
    change ⁅s, f m⁆ = μ • f m
    rw [← hf s hs m, hm, map_smul]
  · intro s hs m hm
    rw [LinearMap.mem_ker] at hm ⊢
    rw [hf s hs m, hm, lie_zero]
  · intro s hs m hm
    rcases hm with ⟨w, rfl⟩
    exact ⟨⁅s, w⁆, hf s hs w⟩

omit [LieRingModule L M] [LieModule R L M] in
/-- For a Lie algebra representation `ρ : L →ₗ⁅R⁆ Module.End R M`, the endomorphism commutant
`commutantLieSubalgebra (ρ '' S)` coincides with `lieModuleCommutantSubalgebra` via `ρ`. -/
theorem memCommutantImageIff (ρ : L →ₗ⁅R⁆ Module.End R M) (S : Set L) (f : Module.End R M) :
    f ∈ commutantLieSubalgebra (R := R) (ρ '' S) ↔
      ∀ s ∈ S, ∀ m : M, f (ρ s m) = ρ s (f m) := by
  constructor
  · intro hf s hs m
    have h0 := hf (ρ s) ⟨s, hs, rfl⟩
    have hm := congrArg (fun g : Module.End R M => g m) h0
    change ρ s (f m) - f (ρ s m) = 0 at hm
    exact (sub_eq_zero.mp hm).symm
  · intro hf g hg
    rcases hg with ⟨s, hs, rfl⟩
    ext m
    change ρ s (f m) - f (ρ s m) = 0
    exact sub_eq_zero.mpr (hf s hs m).symm

end LieCommutants

/-! ## 2. Matrix Exponential One-Parameter Group Flows -/

section MatrixExponentialFlows

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous one-parameter matrix group flow `t ↦ exp (t • A)`. -/
noncomputable def matExpFlow (A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  exp (t • A)

/-- At `t = 0`, the matrix exponential flow equals the identity matrix. -/
@[simp] theorem matExpFlowZero (A : Matrix n n ℝ) : matExpFlow A 0 = 1 := by
  simp [matExpFlow]

/-- One-parameter group law `exp ((s + t) • A) = exp (s • A) * exp (t • A)`. -/
theorem matExpFlowAdd (A : Matrix n n ℝ) (s t : ℝ) :
    matExpFlow A (s + t) = matExpFlow A s * matExpFlow A t := by
  unfold matExpFlow
  rw [add_smul]
  have hcomm : Commute (s • A) (t • A) := (Commute.refl A).smul_left s |>.smul_right t
  exact Matrix.exp_add_of_commute (s • A) (t • A) hcomm

/-- Left inverse law for `matExpFlow`. -/
@[simp] theorem matExpFlowNegMul (A : Matrix n n ℝ) (t : ℝ) :
    matExpFlow A (-t) * matExpFlow A t = 1 := by
  rw [← matExpFlowAdd, neg_add_cancel, matExpFlowZero]

/-- Right inverse law for `matExpFlow`. -/
@[simp] theorem matExpFlowMulNeg (A : Matrix n n ℝ) (t : ℝ) :
    matExpFlow A t * matExpFlow A (-t) = 1 := by
  rw [← matExpFlowAdd, add_neg_cancel, matExpFlowZero]

/-- `matExpFlow A` induces a `SymmetryFlowBridge.GroupFlow` on `n → ℝ` by left multiplication. -/
noncomputable def matExpGroupFlow (A : Matrix n n ℝ) : GroupFlow (n → ℝ) where
  act t x := matExpFlow A t *ᵥ x
  map_zero x := by simp [matExpFlowZero]
  map_add_all s t x := by
    rw [matExpFlowAdd, Matrix.mulVec_mulVec]

/-- Induced `SymmetryFlowBridge.SemiFlow` on `n → ℝ`. -/
noncomputable def matExpSemiFlow (A : Matrix n n ℝ) : SemiFlow (n → ℝ) :=
  (matExpGroupFlow A).toSemiFlow

/-- Right-factored derivative of `matExpFlow A`: `d/dt exp (t • A) = exp (t • A) * A`. -/
theorem hasDerivAtMatExpFlowRight (A : Matrix n n ℝ) (t : ℝ) :
    letI := Matrix.linftyOpNormedRing (α := ℝ) (n := n)
    letI := Matrix.linftyOpNormedAlgebra (R := ℝ) (α := ℝ) (n := n)
    HasDerivAt (fun s : ℝ => matExpFlow A s) (matExpFlow A t * A) t := by
  open scoped Matrix.Norms.Operator in
  simpa [matExpFlow] using hasDerivAt_exp_smul_const (𝕂 := ℝ) A t

/-- Left-factored derivative of `matExpFlow A`: `d/dt exp (t • A) = A * exp (t • A)`. -/
theorem hasDerivAtMatExpFlow (A : Matrix n n ℝ) (t : ℝ) :
    letI := Matrix.linftyOpNormedRing (α := ℝ) (n := n)
    letI := Matrix.linftyOpNormedAlgebra (R := ℝ) (α := ℝ) (n := n)
    HasDerivAt (fun s : ℝ => matExpFlow A s) (A * matExpFlow A t) t := by
  open scoped Matrix.Norms.Operator in
  simpa [matExpFlow] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t

/-- Norm-independent entrywise derivative:
`d/dt (exp (t • A))_{i j} = (A * exp (t • A))_{i j}`. -/
theorem hasDerivAtMatExpFlowEntry (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => matExpFlow A s i j) ((A * matExpFlow A t) i j) t := by
  open scoped Matrix.Norms.Operator in
  have hmat : HasDerivAt (fun s : ℝ => matExpFlow A s) (A * matExpFlow A t) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  let evalIJ : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_apply_apply i j }
  exact evalIJ.hasFDerivAt.comp_hasDerivAt t hmat

/-- Norm-independent entrywise right-factored derivative:
`d/dt (exp (t • A))_{i j} = (exp (t • A) * A)_{i j}`. -/
theorem hasDerivAtMatExpFlowEntryRight (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => matExpFlow A s i j) ((matExpFlow A t * A) i j) t := by
  open scoped Matrix.Norms.Operator in
  have hmat : HasDerivAt (fun s : ℝ => matExpFlow A s) (matExpFlow A t * A) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  let evalIJ : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_apply_apply i j }
  exact evalIJ.hasFDerivAt.comp_hasDerivAt t hmat

/-- Norm-independent coordinatewise ODE law for trajectories `x(t) = exp (t • A) *ᵥ x₀`. -/
theorem hasDerivAtMatExpTraj (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) (i : n) :
    HasDerivAt (fun s : ℝ => (matExpFlow A s *ᵥ x₀) i)
      ((A *ᵥ (matExpFlow A t *ᵥ x₀)) i) t := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ j : n, matExpFlow A s i j * x₀ j)
      (∑ j : n, (A * matExpFlow A t) i j * x₀ j) t := by
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAtMatExpFlowEntry A t i j).mul_const (x₀ j)
  have hfun : (fun s : ℝ => (matExpFlow A s *ᵥ x₀) i) =
      (fun s : ℝ => ∑ j : n, matExpFlow A s i j * x₀ j) := rfl
  have hval : ∑ j : n, (A * matExpFlow A t) i j * x₀ j =
      (A *ᵥ (matExpFlow A t *ᵥ x₀)) i := by
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hfun, ← hval]
  exact hsum

/-- Commuting generators yield commuting one-parameter matrix exponential flows. -/
theorem commutingGeneratorsCommuteFlows {A B : Matrix n n ℝ} (hAB : Commute A B) (s t : ℝ) :
    Commute (matExpFlow A s) (matExpFlow B t) := by
  open scoped Matrix.Norms.Operator in
  exact (hAB.smul_left s |>.smul_right t).exp

/-- Baker-Campbell-Hausdorff abelian case: commuting generators add inside `matExpFlow`. -/
theorem matExpFlowAddGenerators {A B : Matrix n n ℝ} (hAB : Commute A B) (t : ℝ) :
    matExpFlow (A + B) t = matExpFlow A t * matExpFlow B t := by
  unfold matExpFlow
  rw [smul_add]
  exact Matrix.exp_add_of_commute (t • A) (t • B) ((hAB.smul_left t).smul_right t)

/-- Matrix exponential commutes with transpose. -/
theorem matExpFlowTranspose (A : Matrix n n ℝ) (t : ℝ) :
    (matExpFlow A t)ᵀ = matExpFlow Aᵀ t := by
  unfold matExpFlow
  rw [← Matrix.exp_transpose, Matrix.transpose_smul]

/-- Any skew-symmetric generator `Aᵀ = -A` generates an orthogonal flow for all `t : ℝ`. -/
theorem matExpFlowOrthogonalOfSkew {A : Matrix n n ℝ} (hSkew : Aᵀ = -A) (t : ℝ) :
    (matExpFlow A t)ᵀ * matExpFlow A t = 1 := by
  rw [matExpFlowTranspose, hSkew]
  unfold matExpFlow
  rw [smul_neg, ← neg_smul]
  exact matExpFlowNegMul A t

/-- If `B` commutes with generator `A`, then `B` intertwines `matExpFlow A t` for all `t : ℝ`. -/
theorem matExpFlowIntertwinesOfCommute {A B : Matrix n n ℝ} (hAB : Commute A B)
    (t : ℝ) (x : n → ℝ) :
    B *ᵥ (matExpFlow A t *ᵥ x) = matExpFlow A t *ᵥ (B *ᵥ x) := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hcomm : Commute (matExpFlow A t) B := (hAB.smul_left t).exp_left
  rw [hcomm.eq]

end MatrixExponentialFlows

/-! ## 3. Infinitesimal Symmetry & Metric Conservation -/

section MetricConservation

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Helper: entrywise product rule for matrix multiplication. -/
theorem hasDerivAtMatrixMulEntry {F G : ℝ → Matrix n n ℝ} {F' G' : Matrix n n ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) (F' i j) t)
    (hG : ∀ i j, HasDerivAt (fun s => G s i j) (G' i j) t)
    (i j : n) :
    HasDerivAt (fun s => (F s * G s) i j) ((F' * G t + F t * G') i j) t := by
  have hsum : HasDerivAt (fun s => ∑ k : n, F s i k * G s k j)
      (∑ k : n, (F' i k * G t k j + F t i k * G' k j)) t :=
    HasDerivAt.fun_sum fun k _ => (hF i k).mul (hG k j)
  have hval : ∑ k : n, (F' i k * G t k j + F t i k * G' k j) = (F' * G t + F t * G') i j := by
    rw [Finset.sum_add_distrib]
    rfl
  rw [← hval]
  exact hsum

/-- **ODE Uniqueness Lemma (`matExpFlowEqOfDeriv`)**:
Any matrix curve `R : ℝ → Matrix n n ℝ` with `R 0 = 1` and entrywise derivative `R'(t) = A * R(t)`
for all `t : ℝ` coincides with `matExpFlow A t` for all `t : ℝ`. -/
theorem matExpFlowEqOfDeriv (A : Matrix n n ℝ) (R : ℝ → Matrix n n ℝ)
    (h0 : R 0 = 1)
    (hd : ∀ (t : ℝ) (i j : n), HasDerivAt (fun s => R s i j) ((A * R t) i j) t) :
    ∀ t : ℝ, matExpFlow A t = R t := by
  have hConst : ∀ (t : ℝ), matExpFlow A (-t) * R t = 1 := by
    intro t
    have hEntryConst : ∀ (i j : n), (matExpFlow A (-t) * R t) i j = (1 : Matrix n n ℝ) i j := by
      intro i j
      have hderivZero : ∀ s : ℝ,
          HasDerivAt (fun u : ℝ => (matExpFlow A (-u) * R u) i j) 0 s := by
        intro s
        have hLeft : ∀ a b,
            HasDerivAt (fun u : ℝ => matExpFlow A (-u) a b)
              ((matExpFlow A (-s) * (-A)) a b) s := by
          intro a b
          have h1 := hasDerivAtMatExpFlowEntryRight A (-s) a b
          have hneg : HasDerivAt (fun u : ℝ => -u) (-1) s := (hasDerivAt_id s).neg
          have hcomp := h1.comp s hneg
          have hval : (matExpFlow A (-s) * A) a b * (-1) =
              (matExpFlow A (-s) * (-A)) a b := by
            rw [Matrix.mul_neg]
            change (matExpFlow A (-s) * A) a b * (-1) = -((matExpFlow A (-s) * A) a b)
            ring
          rw [hval] at hcomp
          exact hcomp
        have hprod := hasDerivAtMatrixMulEntry hLeft (hd s) i j
        have hcancel : (matExpFlow A (-s) * (-A)) * R s + matExpFlow A (-s) * (A * R s) = 0 := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
        rw [hcancel] at hprod
        exact hprod
      have hdiff : Differentiable ℝ (fun u : ℝ => (matExpFlow A (-u) * R u) i j) :=
        fun s => (hderivZero s).differentiableAt
      have heq := is_const_of_deriv_eq_zero hdiff (fun s => (hderivZero s).deriv) t 0
      simpa [matExpFlowZero, h0] using heq
    ext i j
    exact hEntryConst i j
  intro t
  calc
    matExpFlow A t = matExpFlow A t * (matExpFlow A (-t) * R t) := by rw [hConst t, Matrix.mul_one]
    _ = (matExpFlow A t * matExpFlow A (-t)) * R t := by rw [Matrix.mul_assoc]
    _ = R t := by rw [matExpFlowMulNeg, Matrix.one_mul]

/-- If `Hᵀ * M + M * H = 0`, the derivative of the pulled-back metric matrix
`t ↦ (matExpFlow H t)ᵀ * M * matExpFlow H t` vanishes identically at every `t : ℝ`. -/
theorem hasDerivAtMetricMatrixZero {H M : Matrix n n ℝ} (hSkew : Hᵀ * M + M * H = 0)
    (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => ((matExpFlow H s)ᵀ * M * matExpFlow H s) i j) 0 t := by
  have hLeft : ∀ a b,
      HasDerivAt (fun s : ℝ => ((matExpFlow H s)ᵀ * M) a b)
        (((matExpFlow H t)ᵀ * (Hᵀ * M)) a b) t := by
    intro a b
    have hTrans : ∀ p q,
        HasDerivAt (fun s : ℝ => (matExpFlow H s)ᵀ p q)
          (((matExpFlow H t)ᵀ * Hᵀ) p q) t := by
      intro p q
      have h := hasDerivAtMatExpFlowEntry H t q p
      have hval : (H * matExpFlow H t) q p = ((matExpFlow H t)ᵀ * Hᵀ) p q := by
        rw [← Matrix.transpose_mul]
        rfl
      rw [hval] at h
      exact h
    have hM : ∀ p q, HasDerivAt (fun _ : ℝ => M p q) ((0 : Matrix n n ℝ) p q) t :=
      fun p q => hasDerivAt_const t (M p q)
    have hprod := hasDerivAtMatrixMulEntry hTrans hM a b
    have hsimp : ((matExpFlow H t)ᵀ * Hᵀ) * M + (matExpFlow H t)ᵀ * (0 : Matrix n n ℝ) =
        (matExpFlow H t)ᵀ * (Hᵀ * M) := by
      rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    rw [hsimp] at hprod
    exact hprod
  have hprod := hasDerivAtMatrixMulEntry hLeft (hasDerivAtMatExpFlowEntry H t) i j
  have hzero : ((matExpFlow H t)ᵀ * (Hᵀ * M)) * matExpFlow H t +
      ((matExpFlow H t)ᵀ * M) * (H * matExpFlow H t) = 0 := by
    calc
      ((matExpFlow H t)ᵀ * (Hᵀ * M)) * matExpFlow H t +
          ((matExpFlow H t)ᵀ * M) * (H * matExpFlow H t)
          = (matExpFlow H t)ᵀ * (Hᵀ * M + M * H) * matExpFlow H t := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hSkew, Matrix.mul_zero, Matrix.zero_mul]
  rw [hzero] at hprod
  exact hprod

/-- **Matrix-Level Infinitesimal Metric Conservation**:
If `Hᵀ * M + M * H = 0`, then `(matExpFlow H t)ᵀ * M * matExpFlow H t = M` for all `t : ℝ`. -/
theorem matExpFlowPreservesMetricMatrix {H M : Matrix n n ℝ} (hSkew : Hᵀ * M + M * H = 0)
    (t : ℝ) :
    (matExpFlow H t)ᵀ * M * matExpFlow H t = M := by
  ext i j
  have hdiff : Differentiable ℝ (fun s : ℝ => ((matExpFlow H s)ᵀ * M * matExpFlow H s) i j) :=
    fun s => (hasDerivAtMetricMatrixZero hSkew s i j).differentiableAt
  have hderiv : ∀ s : ℝ, deriv (fun u : ℝ => ((matExpFlow H u)ᵀ * M * matExpFlow H u) i j) s = 0 :=
    fun s => (hasDerivAtMetricMatrixZero hSkew s i j).deriv
  have heq := is_const_of_deriv_eq_zero hdiff hderiv t 0
  simpa [matExpFlowZero] using heq

/-- Direct vanishing-derivative law for the quadratic form `t ↦ dotProduct (x t) (M *ᵥ x t)`
along the trajectory `x t = matExpFlow H t *ᵥ x₀`. -/
theorem hasDerivAtQuadraticFormZero {H M : Matrix n n ℝ} (hSkew : Hᵀ * M + M * H = 0)
    (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => dotProduct (matExpFlow H s *ᵥ x₀) (M *ᵥ (matExpFlow H s *ᵥ x₀)))
      0 t := by
  have hrewrite :
      (fun s : ℝ => dotProduct (matExpFlow H s *ᵥ x₀) (M *ᵥ (matExpFlow H s *ᵥ x₀))) =
      (fun s : ℝ => ∑ i : n, ∑ j : n,
        x₀ i * (((matExpFlow H s)ᵀ * M * matExpFlow H s) i j * x₀ j)) := by
    funext s
    calc
      dotProduct (matExpFlow H s *ᵥ x₀) (M *ᵥ (matExpFlow H s *ᵥ x₀))
          = dotProduct (x₀ ᵥ* (matExpFlow H s)ᵀ) (M *ᵥ (matExpFlow H s *ᵥ x₀)) := by
            rw [Matrix.vecMul_transpose]
      _ = dotProduct x₀ ((matExpFlow H s)ᵀ *ᵥ (M *ᵥ (matExpFlow H s *ᵥ x₀))) :=
            (Matrix.dotProduct_mulVec x₀ (matExpFlow H s)ᵀ (M *ᵥ (matExpFlow H s *ᵥ x₀))).symm
      _ = dotProduct x₀ (((matExpFlow H s)ᵀ * M * matExpFlow H s) *ᵥ x₀) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ∑ i : n, ∑ j : n,
            x₀ i * (((matExpFlow H s)ᵀ * M * matExpFlow H s) i j * x₀ j) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hrewrite]
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i : n, ∑ j : n,
        x₀ i * (((matExpFlow H s)ᵀ * M * matExpFlow H s) i j * x₀ j))
      (∑ i : n, ∑ j : n, x₀ i * (0 * x₀ j)) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact ((hasDerivAtMetricMatrixZero hSkew t i j).mul_const (x₀ j)).const_mul (x₀ i)
  simpa using hsum

/-- **Infinitesimal Metric Conservation (`infinitesimalMetricConserved`)**:
If `Hᵀ * M + M * H = 0`, then along every trajectory `x t = matExpFlow H t *ᵥ x₀`, the quadratic
form `dotProduct (x t) (M *ᵥ x t)` is conserved for all `t : ℝ` (proved via vanishing derivative). -/
theorem infinitesimalMetricConserved {H M : Matrix n n ℝ} (hSkew : Hᵀ * M + M * H = 0)
    (x₀ : n → ℝ) (t : ℝ) :
    dotProduct (matExpFlow H t *ᵥ x₀) (M *ᵥ (matExpFlow H t *ᵥ x₀)) =
      dotProduct x₀ (M *ᵥ x₀) := by
  have hdiff : Differentiable ℝ
      (fun s : ℝ => dotProduct (matExpFlow H s *ᵥ x₀) (M *ᵥ (matExpFlow H s *ᵥ x₀))) :=
    fun s => (hasDerivAtQuadraticFormZero hSkew x₀ s).differentiableAt
  have hderiv : ∀ s : ℝ,
      deriv (fun u : ℝ => dotProduct (matExpFlow H u *ᵥ x₀) (M *ᵥ (matExpFlow H u *ᵥ x₀))) s = 0 :=
    fun s => (hasDerivAtQuadraticFormZero hSkew x₀ s).deriv
  have heq := is_const_of_deriv_eq_zero hdiff hderiv t 0
  simpa [matExpFlowZero] using heq

/-- Euclidean squared-norm conservation for any skew-symmetric generator `Hᵀ = -H`
(instance of `infinitesimalMetricConserved` with `M = 1`). -/
theorem euclideanNormSqConservedOfSkew {H : Matrix n n ℝ} (hSkew : Hᵀ = -H)
    (x₀ : n → ℝ) (t : ℝ) :
    dotProduct (matExpFlow H t *ᵥ x₀) (matExpFlow H t *ᵥ x₀) = dotProduct x₀ x₀ := by
  have hM : Hᵀ * (1 : Matrix n n ℝ) + (1 : Matrix n n ℝ) * H = 0 := by
    rw [Matrix.mul_one, Matrix.one_mul, hSkew, neg_add_cancel]
  simpa [Matrix.one_mulVec] using infinitesimalMetricConserved hM x₀ t

end MetricConservation

/-! ## 4. Concrete Non-Abelian `so(3)` & Non-Commuting Finite Rotations -/

section SO3Concrete

/-- Infinitesimal generator of rotation around the `x`-axis in `so(3)`. -/
def jx : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]]

/-- Infinitesimal generator of rotation around the `y`-axis in `so(3)`. -/
def jy : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]

/-- Infinitesimal generator of rotation around the `z`-axis in `so(3)`. -/
def jz : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- Rotation matrix around the `x`-axis by angle `t`. -/
noncomputable def rx (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, Real.cos t, -Real.sin t], ![0, Real.sin t, Real.cos t]]

/-- Rotation matrix around the `y`-axis by angle `t`. -/
noncomputable def ry (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.cos t, 0, Real.sin t], ![0, 1, 0], ![-Real.sin t, 0, Real.cos t]]

/-- Rotation matrix around the `z`-axis by angle `t`. -/
noncomputable def rz (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.cos t, -Real.sin t, 0], ![Real.sin t, Real.cos t, 0], ![0, 0, 1]]

theorem jxBracketJy : ⁅jx, jy⁆ = jz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, jx, jy, jz, Matrix.mul_apply, Fin.sum_univ_three]

theorem jyBracketJz : ⁅jy, jz⁆ = jx := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, jx, jy, jz, Matrix.mul_apply, Fin.sum_univ_three]

theorem jzBracketJx : ⁅jz, jx⁆ = jy := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, jx, jy, jz, Matrix.mul_apply, Fin.sum_univ_three]

theorem jxSkew : jxᵀ = -jx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jx]

theorem jySkew : jyᵀ = -jy := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jy]

theorem jzSkew : jzᵀ = -jz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jz]

theorem jxMemSkewAdjoint :
    jx ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change jxᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ) * (-jx)
  rw [Matrix.mul_one, Matrix.one_mul, jxSkew]

theorem jyMemSkewAdjoint :
    jy ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change jyᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ) * (-jy)
  rw [Matrix.mul_one, Matrix.one_mul, jySkew]

theorem jzMemSkewAdjoint :
    jz ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change jzᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ) * (-jz)
  rw [Matrix.mul_one, Matrix.one_mul, jzSkew]

theorem matExpFlowJxEqRx (t : ℝ) : matExpFlow jx t = rx t := by
  apply matExpFlowEqOfDeriv jx rx
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rx]
  · intro s i j
    fin_cases i <;> fin_cases j
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos s
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using (Real.hasDerivAt_sin s).neg
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_sin s
    · simpa [jx, rx, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos s

theorem matExpFlowJyEqRy (t : ℝ) : matExpFlow jy t = ry t := by
  apply matExpFlowEqOfDeriv jy ry
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ry]
  · intro s i j
    fin_cases i <;> fin_cases j
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos s
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_sin s
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using (Real.hasDerivAt_sin s).neg
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jy, ry, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos s

theorem matExpFlowJzEqRz (t : ℝ) : matExpFlow jz t = rz t := by
  apply matExpFlowEqOfDeriv jz rz
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rz]
  · intro s i j
    fin_cases i <;> fin_cases j
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos s
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using (Real.hasDerivAt_sin s).neg
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_sin s
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos s
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [jz, rz, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)

/-- **Concrete Non-Abelian `so(3)` Witness (`so3LieAlgebraAndNonCommutingFlows`)**:
1. The three 3×3 skew-symmetric generators satisfy the canonical `so(3)` commutation relations
   `⁅jx, jy⁆ = jz`, `⁅jy, jz⁆ = jx`, `⁅jz, jx⁆ = jy`;
2. They are skew-symmetric (`jᵀ = -j`) and lie in `skewAdjointMatricesLieSubalgebra 1`;
3. Every element of `so(3)` conserves the Euclidean squared norm `dotProduct x x` for all `t : ℝ`
   (as an instance of `infinitesimalMetricConserved` with `M = 1`);
4. Finite `π/2` rotations around `x` and `y` fail to commute:
   `matExpFlow jx (π/2) * matExpFlow jy (π/2) ≠ matExpFlow jy (π/2) * matExpFlow jx (π/2)`,
   explicitly witnessed on `e₀ = ![1, 0, 0]` (sending it to `![0, 1, 0]` vs. `![0, 0, -1]`). -/
theorem so3LieAlgebraAndNonCommutingFlows :
    (⁅jx, jy⁆ = jz ∧ ⁅jy, jz⁆ = jx ∧ ⁅jz, jx⁆ = jy) ∧
    (jxᵀ = -jx ∧ jyᵀ = -jy ∧ jzᵀ = -jz) ∧
    (jx ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      jy ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      jz ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ A ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ),
      ∀ (t : ℝ) (x₀ : Fin 3 → ℝ),
        dotProduct (matExpFlow A t *ᵥ x₀) (matExpFlow A t *ᵥ x₀) = dotProduct x₀ x₀) ∧
    matExpFlow jx (Real.pi / 2) * matExpFlow jy (Real.pi / 2) ≠
      matExpFlow jy (Real.pi / 2) * matExpFlow jx (Real.pi / 2) := by
  refine ⟨⟨jxBracketJy, jyBracketJz, jzBracketJx⟩, ⟨jxSkew, jySkew, jzSkew⟩,
    ⟨jxMemSkewAdjoint, jyMemSkewAdjoint, jzMemSkewAdjoint⟩, ?_, ?_⟩
  · intro A hA t x₀
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hA
    have hSkew : Aᵀ = -A := by
      change Aᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ) * (-A) at hA
      simpa [Matrix.mul_one, Matrix.one_mul] using hA
    exact euclideanNormSqConservedOfSkew hSkew x₀ t
  · rw [matExpFlowJxEqRx, matExpFlowJyEqRy]
    intro hEq
    have hAct := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => (M *ᵥ ![1, 0, 0]) (1 : Fin 3)) hEq
    simp [rx, ry, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at hAct

end SO3Concrete

end Dao.Analysis.Dynamics.LieAlgebraDynamics
