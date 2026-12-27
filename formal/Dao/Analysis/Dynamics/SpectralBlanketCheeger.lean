import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Coordinate-Free Spectral Blankets, Two-Sided Cheeger Inequality, and Equivariant Plasticity

Formalizes coordinate-free spectral boundary emergence, retention, and thermal erasure on an
unlabeled finite vertex set `V` equipped with a symmetric non-negative coupling kernel
`W : V → V → ℝ`, distilled and de-toyed from the historical `archive/v1-final` sources
`Item12ScopePhaseBoundary/CoordinateFreeSpectralBlanket.lean` and
`Item12ScopePhaseBoundary/CheegerAndPlasticityBifurcation.lean`.
The preset-block updater `plasticityStep (B : Finset V)` from the archive is completely removed and
replaced by the block-free, `Equiv.Perm V`-equivariant local activity-similarity rule
`equivariantHebbianStep`.

**Main theorem.** `twoSidedDiscreteCheeger`: on any finite symmetric non-negative coupling graph
with a valid small positive-volume cut, `(1 / 2) * cheegerConstant W ^ 2 ≤ spectralGap W` and
`spectralGap W ≤ 2 * cheegerConstant W`.
**Main theorem.** `equivariantHebbianFlowConstPreservesExpander`: under constant (unbroken)
activity, the block-free permutation-equivariant local Hebbian flow strictly preserves global
permutation symmetry, all conductances, and every expander lower bound `IsExpander W₀ φ₀`.
**Main theorem.** `equivariantHebbianFlowDecayExpanderFloor`: under any activity stream whose
pairwise squared spread decays geometrically as `(r ^ 2) ^ t * D` (`0 ≤ r < 1`, `0 ≤ D`), the
block-free permutation-equivariant local Hebbian flow preserves a uniform expander floor
`exp (-(γH * D / (1 - r ^ 2))) * φ₀` for all `T` with no index-map or partition assumption
(supporting world-coupled flows such as `WorldCoupledGenesisBridge`).
**Main theorem.** `equivariantHebbianFlowCondensation`: given a separated upstream activity stream
`ActivityClusterSeparated (actSeq s) B ε δ` with `0 ≤ ε < δ`, the exact same block-free
permutation-equivariant local rule exponentially drives `conductance (W_t) B`,
`conductance (W_t) Bᶜ`, `cheegerConstant (W_t)`, `spectralGap (W_t)`, and the centered-mode
Rayleigh quotient to `0` at rate `((1 + γ * ε ^ 2) / (1 + γ * δ ^ 2)) ^ t`.
**Main theorem.** `thermalHomogenizeDestroysBlanketWall`: symmetric thermal mixing toward
`meanWeight W` erases all weight asymmetry and forces the kernel into
`IsExpander _ (1 / (4 * card V))` in finite time, destroying every low-conductance boundary.
**Main theorem.** `obsBFiberSplitIffPosConductance`: on a positive-volume subset `B`, positive
conductance `0 < conductance W B` is necessary and sufficient for `obsB W B` to admit a one-step
`Dao.Core.Kernel.Observation.FiberSplit` for macro-persistence under `markovStep W`.
**Main theorem.** `spectralBlanketFiniteLogWall`: finite kernel-trace prefixes never certify
eternal low conductance against post-horizon thermal dispersion (`Dao.Core.Kernel.FiniteLog`).
**Main theorem.** `spectralBlanketEvaluativeNonEntailment`: descriptive two-sided Cheeger and
equivariant condensation laws are parameter-independent (`Dao.Core.Kernel.Boundaries.ParamIndep`)
and cannot entail any normative stance admitting a counter-stance.

## Scope and Honest Limitations
- All proofs concern finite symmetric non-negative coupling kernels `W : V → V → ℝ` and reversible
  degree-normalized (or lazy) Markov operators. Empirical correspondence with physical or
  biological systems is outside the scope of these formal results.
- `equivariantHebbianStep` proves conditional condensation: it never breaks global permutation
  symmetry on its own from a constant activity profile (indeed,
  `equivariantHebbianFlowConstPreservesPermSymm` proves the impossibility). A separated upstream
  activity profile is required to induce level-set condensation without passing any preset block `B`
  to the kernel updater.
-/

set_option genInjectivity false

namespace Dao.Analysis.Dynamics.SpectralBlanketCheeger

open scoped BigOperators
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

/-! ## Section 1: Unlabeled Finite Coupling Kernel & Exact `Equiv.Perm V` Group Action -/

section KernelAndConductance

/-- Relabeling action of `π : Equiv.Perm V` on a coupling kernel `W : V → V → ℝ`. -/
def permuteKernel {V : Type*} (π : Equiv.Perm V) (W : V → V → ℝ) : V → V → ℝ :=
  fun u v => W (π.symm u) (π.symm v)

theorem permuteKernelRefl {V : Type*} (W : V → V → ℝ) :
    permuteKernel (Equiv.refl V) W = W := by
  funext u v
  rfl

theorem permuteKernelMul {V : Type*} (π₂ π₁ : Equiv.Perm V) (W : V → V → ℝ) :
    permuteKernel (π₂ * π₁) W = permuteKernel π₂ (permuteKernel π₁ W) := by
  funext u v
  unfold permuteKernel
  have hSymm : ∀ z : V, (π₂ * π₁).symm z = π₁.symm (π₂.symm z) := by
    intro z
    apply (π₂ * π₁).injective
    simp [Equiv.Perm.mul_apply]
  rw [hSymm u, hSymm v]

theorem permuteKernelSymm {V : Type*} (π : Equiv.Perm V) {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) :
    ∀ u v, permuteKernel π W u v = permuteKernel π W v u :=
  fun u v => hSymm (π.symm u) (π.symm v)

theorem permuteKernelNonneg {V : Type*} (π : Equiv.Perm V) {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) :
    ∀ u v, 0 ≤ permuteKernel π W u v :=
  fun u v => hNonneg (π.symm u) (π.symm v)

/-- Weighted vertex degree `∑ v, W u v`. -/
def deg {V : Type*} [Fintype V] (W : V → V → ℝ) (u : V) : ℝ :=
  ∑ v : V, W u v

/-- Subset volume `∑ u ∈ B, deg W u`. -/
def vol {V : Type*} [Fintype V] (W : V → V → ℝ) (B : Finset V) : ℝ :=
  ∑ u ∈ B, deg W u

/-- Intra-block coupling weight sum `∑ u ∈ B, ∑ v ∈ B, W u v`. -/
def intraVol {V : Type*} (W : V → V → ℝ) (B : Finset V) : ℝ :=
  ∑ u ∈ B, ∑ v ∈ B, W u v

/-- Boundary cut flux `∑ u ∈ B, ∑ v ∈ Bᶜ, W u v`. -/
def cutFlux {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (B : Finset V) : ℝ :=
  ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v

/-- Endogenous Cheeger conductance `cutFlux W B / vol W B` (`0` when `vol W B = 0`). -/
noncomputable def conductance {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) : ℝ :=
  cutFlux W B / vol W B

theorem degNonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (u : V) :
    0 ≤ deg W u :=
  Finset.sum_nonneg fun v _ => hNonneg u v

theorem volNonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    0 ≤ vol W B :=
  Finset.sum_nonneg fun u _ => degNonneg hNonneg u

theorem intraVolNonneg {V : Type*} {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    0 ≤ intraVol W B :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hNonneg u v

theorem volAddCompl {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    vol W B + vol W Bᶜ = vol W Finset.univ := by
  unfold vol
  exact Finset.sum_add_sum_compl B (deg W)

theorem volEqIntraVolAddCutFlux {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    vol W B = intraVol W B + cutFlux W B := by
  unfold vol deg intraVol cutFlux
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (Finset.sum_add_sum_compl B (W u)).symm

theorem cutFluxNonneg {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    0 ≤ cutFlux W B :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hNonneg u v

theorem cutFluxCompl {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    cutFlux W Bᶜ = cutFlux W B := by
  unfold cutFlux
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact hSymm v u

theorem cutFluxLeVol {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    cutFlux W B ≤ vol W B := by
  unfold cutFlux vol deg
  refine Finset.sum_le_sum fun u _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bᶜ)
    (fun v _ _ => hNonneg u v)

theorem conductanceNonneg {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    0 ≤ conductance W B :=
  div_nonneg (cutFluxNonneg hNonneg B) (volNonneg hNonneg B)

theorem conductanceLeOne {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    conductance W B ≤ 1 := by
  unfold conductance
  by_cases hZero : vol W B = 0
  · rw [hZero, div_zero]
    norm_num
  · have hPos : 0 < vol W B := lt_of_le_of_ne (volNonneg hNonneg B) (Ne.symm hZero)
    exact (div_le_one hPos).mpr (cutFluxLeVol hNonneg B)

theorem complMapPerm {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (B : Finset V) :
    (B.map π.toEmbedding)ᶜ = Bᶜ.map π.toEmbedding := by
  ext y
  simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro hy
    refine ⟨π.symm y, ?_, by simp⟩
    intro hMem
    exact hy ⟨π.symm y, hMem, by simp⟩
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzEq⟩
    exact hx (π.injective hzEq ▸ hz)

theorem degPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (u : V) :
    deg (permuteKernel π W) (π u) = deg W u := by
  unfold deg permuteKernel
  exact Fintype.sum_equiv π.symm (fun v => W (π.symm (π u)) (π.symm v)) (fun v => W u v)
    (fun v => by simp)

theorem volPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (B : Finset V) :
    vol (permuteKernel π W) (B.map π.toEmbedding) = vol W B := by
  unfold vol
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  simpa [Equiv.toEmbedding_apply] using degPermute π W u

theorem cutFluxPermute {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (B : Finset V) :
    cutFlux (permuteKernel π W) (B.map π.toEmbedding) = cutFlux W B := by
  unfold cutFlux
  rw [complMapPerm, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [permuteKernel, Equiv.toEmbedding_apply]

/-- Exact coordinate-free permutation invariance of Cheeger conductance. -/
theorem conductancePermuteInvariant {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (B : Finset V) :
    conductance (permuteKernel π W) (B.map π.toEmbedding) = conductance W B := by
  unfold conductance
  rw [cutFluxPermute, volPermute]

theorem conductanceScaleInvariant {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : c ≠ 0) (W : V → V → ℝ) (B : Finset V) :
    conductance (fun u v => c * W u v) B = conductance W B := by
  unfold conductance cutFlux vol deg
  have hCut : ∑ u ∈ B, ∑ v ∈ Bᶜ, c * W u v = c * ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  have hVol : ∑ u ∈ B, ∑ v : V, c * W u v = c * ∑ u ∈ B, ∑ v : V, W u v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hCut, hVol, mul_div_mul_left _ _ hc]

end KernelAndConductance

/-! ## Section 2: Coordinate-Free Macro-Observable `obsB`, Markov Leakage, & Dirichlet / Rayleigh -/

section MacroObservableAndDirichlet

/-- Coordinate-free volume-weighted block average observable induced by subset `B`. -/
noncomputable def obsB {V : Type*} [Fintype V]
    (W : V → V → ℝ) (B : Finset V) (x : V → ℝ) : ℝ :=
  (∑ u ∈ B, deg W u * x u) / vol W B

/-- Reversible degree-normalized Markov transition step induced by `W`. -/
noncomputable def markovStep {V : Type*} [Fintype V]
    (W : V → V → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  if deg W u = 0 then 0 else (∑ v : V, W u v * x v) / deg W u

/-- Subset indicator function on `V`. -/
def indSet {V : Type*} [DecidableEq V] (B : Finset V) (u : V) : ℝ :=
  if u ∈ B then 1 else 0

theorem obsBPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (B : Finset V) (x : V → ℝ) :
    obsB (permuteKernel π W) (B.map π.toEmbedding) (fun v => x (π.symm v)) = obsB W B x := by
  unfold obsB
  rw [volPermute, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.toEmbedding_apply, degPermute, Equiv.symm_apply_apply]

theorem markovStepPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (x : V → ℝ) (u : V) :
    markovStep (permuteKernel π W) (fun v => x (π.symm v)) (π u) = markovStep W x u := by
  unfold markovStep
  rw [degPermute]
  by_cases hZero : deg W u = 0
  · simp [hZero]
  · simp only [hZero, ↓reduceIte]
    congr 1
    exact Fintype.sum_equiv π.symm
      (fun v => permuteKernel π W (π u) v * x (π.symm v))
      (fun v => W u v * x v)
      (fun v => by simp [permuteKernel])

theorem degMulMarkovStep {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (x : V → ℝ) (u : V) :
    deg W u * markovStep W x u = ∑ v : V, W u v * x v := by
  unfold markovStep
  by_cases hZero : deg W u = 0
  · simp only [hZero, ↓reduceIte, mul_zero]
    have hEachZero : ∀ v ∈ (Finset.univ : Finset V), W u v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hNonneg u v).mp hZero
    symm
    exact Finset.sum_eq_zero fun v hv => by simp [hEachZero v hv]
  · simp only [hZero, ↓reduceIte]
    exact mul_div_cancel₀ _ hZero

/-- Exact reversible Markov-step drift identity: interior `B × B` fluxes cancel by symmetry,
leaving only the `B × Bᶜ` boundary cut flux. -/
theorem obsBMarkovStepSubObsB {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (B : Finset V) (x : V → ℝ) :
    obsB W B (markovStep W x) - obsB W B x =
      (∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)) / vol W B := by
  unfold obsB
  rw [← sub_div]
  congr 1
  have hStepSum :
      ∑ u ∈ B, deg W u * markovStep W x u =
        (∑ u ∈ B, ∑ v ∈ B, W u v * x v) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x v := by
    calc
      ∑ u ∈ B, deg W u * markovStep W x u
          = ∑ u ∈ B, ∑ v : V, W u v * x v :=
            Finset.sum_congr rfl fun u _ => degMulMarkovStep hNonneg x u
      _ = ∑ u ∈ B, ((∑ v ∈ B, W u v * x v) + ∑ v ∈ Bᶜ, W u v * x v) :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B fun v => W u v * x v).symm
      _ = (∑ u ∈ B, ∑ v ∈ B, W u v * x v) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x v :=
            Finset.sum_add_distrib
  have hOrigSum :
      ∑ u ∈ B, deg W u * x u =
        (∑ u ∈ B, ∑ v ∈ B, W u v * x u) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x u := by
    calc
      ∑ u ∈ B, deg W u * x u
          = ∑ u ∈ B, ∑ v : V, W u v * x u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold deg
            rw [Finset.sum_mul]
      _ = ∑ u ∈ B, ((∑ v ∈ B, W u v * x u) + ∑ v ∈ Bᶜ, W u v * x u) :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B fun v => W u v * x u).symm
      _ = (∑ u ∈ B, ∑ v ∈ B, W u v * x u) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x u :=
            Finset.sum_add_distrib
  have hInnerEq :
      ∑ u ∈ B, ∑ v ∈ B, W u v * x v = ∑ u ∈ B, ∑ v ∈ B, W u v * x u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hSymm u v]
  rw [hStepSum, hOrigSum, hInnerEq]
  have hSubCut :
      ((∑ u ∈ B, ∑ v ∈ B, W u v * x u) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x v) -
        ((∑ u ∈ B, ∑ v ∈ B, W u v * x u) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x u) =
        (∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x v) - ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x u := by
    ring
  rw [hSubCut, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Block-average Markov screening bound: one Markov step shifts `obsB W B x` by at most `η * M`
whenever `conductance W B ≤ η` and `|x v - x u| ≤ M`. -/
theorem obsBMarkovStepDriftLe {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (B : Finset V) (x : V → ℝ) {η M : ℝ}
    (hCond : conductance W B ≤ η) (hM : 0 ≤ M)
    (hOsc : ∀ u v, |x v - x u| ≤ M) :
    |obsB W B (markovStep W x) - obsB W B x| ≤ η * M := by
  rw [obsBMarkovStepSubObsB hSymm hNonneg, abs_div, abs_of_nonneg (volNonneg hNonneg B)]
  have hNum : |∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)| ≤ cutFlux W B * M := by
    calc
      |∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)|
          ≤ ∑ u ∈ B, |∑ v ∈ Bᶜ, W u v * (x v - x u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ B, ∑ v ∈ Bᶜ, |W u v * (x v - x u)| :=
            Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * M := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul, abs_of_nonneg (hNonneg u v)]
            exact mul_le_mul_of_nonneg_left (hOsc u v) (hNonneg u v)
      _ = (∑ u ∈ B, ∑ v ∈ Bᶜ, W u v) * M := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
      _ = cutFlux W B * M := rfl
  have hDiv : |∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)| / vol W B ≤
      (cutFlux W B * M) / vol W B :=
    div_le_div_of_nonneg_right hNum (volNonneg hNonneg B)
  have hEq : (cutFlux W B * M) / vol W B = conductance W B * M := by
    unfold conductance
    ring
  have hLe : conductance W B * M ≤ η * M := mul_le_mul_of_nonneg_right hCond hM
  linarith

theorem obsBConstEq {V : Type*} [Fintype V] {W : V → V → ℝ}
    {B : Finset V} (hVol : 0 < vol W B) (c : ℝ) :
    obsB W B (fun _ => c) = c := by
  unfold obsB
  have hNum : ∑ u ∈ B, deg W u * c = vol W B * c := by
    unfold vol
    rw [Finset.sum_mul]
  rw [hNum]
  exact mul_div_cancel_left₀ c hVol.ne'

theorem obsBIndSetEqOne {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    {B : Finset V} (hVol : 0 < vol W B) :
    obsB W B (indSet B) = 1 := by
  unfold obsB
  have hNum : ∑ u ∈ B, deg W u * indSet B u = vol W B := by
    unfold vol
    refine Finset.sum_congr rfl fun u hu => ?_
    simp [indSet, hu]
  rw [hNum]
  exact div_self hVol.ne'

/-- Exact one-step indicator leakage equals conductance identically. -/
theorem indSetLeakageEqConductance {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVol : 0 < vol W B) :
    1 - obsB W B (markovStep W (indSet B)) = conductance W B := by
  have hOne := obsBIndSetEqOne hVol
  have hDiff := obsBMarkovStepSubObsB hSymm hNonneg B (indSet B)
  have hSumNeg :
      ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (indSet B v - indSet B u) = -cutFlux W B := by
    unfold cutFlux
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvNot : v ∉ B := Finset.mem_compl.mp hv
    simp [indSet, hu, hvNot]
  rw [hSumNeg, neg_div] at hDiff
  unfold conductance
  linarith

theorem indSetLeakageLeOfConductanceLe {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVol : 0 < vol W B) {η : ℝ} (hCond : conductance W B ≤ η) :
    1 - obsB W B (markovStep W (indSet B)) ≤ η := by
  rw [indSetLeakageEqConductance hSymm hNonneg hVol]
  exact hCond

/-- Discrete Dirichlet energy `(1 / 2) * ∑ u, ∑ v, W u v * (f u - f v)^2`. -/
noncomputable def dirichletEnergy {V : Type*} [Fintype V] (W : V → V → ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (f u - f v) ^ 2

/-- Volume-weighted `L²` squared norm `∑ u, deg W u * (f u)^2`. -/
def volNormSq {V : Type*} [Fintype V] (W : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u : V, deg W u * (f u) ^ 2

/-- Rayleigh quotient `dirichletEnergy W f / volNormSq W f`. -/
noncomputable def rayleighQuotient {V : Type*} [Fintype V] (W : V → V → ℝ) (f : V → ℝ) : ℝ :=
  dirichletEnergy W f / volNormSq W f

/-- Volume-orthogonal centered bipartition mode induced by `B`. -/
def centeredMode {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) (u : V) : ℝ :=
  if u ∈ B then vol W Bᶜ else -(vol W B)

theorem dirichletEnergyNonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (f : V → ℝ) :
    0 ≤ dirichletEnergy W f := by
  unfold dirichletEnergy
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hNonneg u v) (sq_nonneg _)

theorem volNormSqNonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (f : V → ℝ) :
    0 ≤ volNormSq W f :=
  Finset.sum_nonneg fun u _ => mul_nonneg (degNonneg hNonneg u) (sq_nonneg _)

theorem rayleighQuotientNonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (f : V → ℝ) :
    0 ≤ rayleighQuotient W f :=
  div_nonneg (dirichletEnergyNonneg hNonneg f) (volNormSqNonneg hNonneg f)

theorem dirichletEnergyPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (f : V → ℝ) :
    dirichletEnergy (permuteKernel π W) (fun v => f (π.symm v)) = dirichletEnergy W f := by
  unfold dirichletEnergy permuteKernel
  congr 1
  refine Fintype.sum_equiv π.symm _ _ fun u => ?_
  exact Fintype.sum_equiv π.symm _ _ fun v => rfl

theorem volNormSqPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (f : V → ℝ) :
    volNormSq (permuteKernel π W) (fun v => f (π.symm v)) = volNormSq W f := by
  unfold volNormSq
  refine Fintype.sum_equiv π.symm
    (fun u => deg (permuteKernel π W) u * (f (π.symm u)) ^ 2)
    (fun u => deg W u * (f u) ^ 2)
    fun u => ?_
  have hDeg : deg (permuteKernel π W) u = deg W (π.symm u) := by
    have h := degPermute π W (π.symm u)
    simpa using h
  dsimp only
  rw [hDeg]

theorem rayleighQuotientPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (f : V → ℝ) :
    rayleighQuotient (permuteKernel π W) (fun v => f (π.symm v)) = rayleighQuotient W f := by
  unfold rayleighQuotient
  rw [dirichletEnergyPermute, volNormSqPermute]

theorem dirichletEnergyBipartition {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) (a b : ℝ) :
    dirichletEnergy W (fun u => if u ∈ B then a else b) = (a - b) ^ 2 * cutFlux W B := by
  unfold dirichletEnergy
  have hSplitOuter :
      ∑ u : V, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 =
        (∑ u ∈ B, ∑ v : V, W u v *
            ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) +
          ∑ u ∈ Bᶜ, ∑ v : V, W u v *
            ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 :=
    (Finset.sum_add_sum_compl B _).symm
  have hPartB :
      ∑ u ∈ B, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 =
        (a - b) ^ 2 * cutFlux W B := by
    calc
      ∑ u ∈ B, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2
          = ∑ u ∈ B, ((∑ v ∈ B, W u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) +
              ∑ v ∈ Bᶜ, W u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B _).symm
      _ = ∑ u ∈ B, (0 + ∑ v ∈ Bᶜ, W u v * (a - b) ^ 2) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            congr 1
            · exact Finset.sum_eq_zero fun v hv => by simp [hu, hv]
            · refine Finset.sum_congr rfl fun v hv => ?_
              have hvNot : v ∉ B := Finset.mem_compl.mp hv
              simp [hu, hvNot]
      _ = (a - b) ^ 2 * cutFlux W B := by
            unfold cutFlux
            simp only [zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            ring
  have hPartC :
      ∑ u ∈ Bᶜ, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 =
        (a - b) ^ 2 * cutFlux W B := by
    calc
      ∑ u ∈ Bᶜ, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2
          = ∑ u ∈ Bᶜ, ((∑ v ∈ B, W u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) +
              ∑ v ∈ Bᶜ, W u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B _).symm
      _ = ∑ u ∈ Bᶜ, ((∑ v ∈ B, W u v * (b - a) ^ 2) + 0) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huNot : u ∉ B := Finset.mem_compl.mp hu
            congr 1
            · refine Finset.sum_congr rfl fun v hv => ?_
              simp [huNot, hv]
            · exact Finset.sum_eq_zero fun v hv => by
                have hvNot : v ∉ B := Finset.mem_compl.mp hv
                simp [huNot, hvNot]
      _ = (a - b) ^ 2 * cutFlux W Bᶜ := by
            unfold cutFlux
            rw [compl_compl]
            simp only [add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            ring
      _ = (a - b) ^ 2 * cutFlux W B := by rw [cutFluxCompl hSymm B]
  rw [hSplitOuter, hPartB, hPartC]
  ring

theorem dirichletEnergyIndSet {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    dirichletEnergy W (indSet B) = cutFlux W B := by
  have hEq : indSet B = fun u => if u ∈ B then (1 : ℝ) else 0 := rfl
  rw [hEq, dirichletEnergyBipartition hSymm B 1 0]
  ring

theorem volNormSqIndSet {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    volNormSq W (indSet B) = vol W B := by
  unfold volNormSq vol
  rw [← Finset.sum_add_sum_compl B]
  have hOnB : ∑ u ∈ B, deg W u * (indSet B u) ^ 2 = ∑ u ∈ B, deg W u :=
    Finset.sum_congr rfl fun u hu => by simp [indSet, hu]
  have hOnC : ∑ u ∈ Bᶜ, deg W u * (indSet B u) ^ 2 = 0 :=
    Finset.sum_eq_zero fun u hu => by
      have huNot : u ∉ B := Finset.mem_compl.mp hu
      simp [indSet, huNot]
  rw [hOnB, hOnC, add_zero]

theorem rayleighQuotientIndSet {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    rayleighQuotient W (indSet B) = conductance W B := by
  unfold rayleighQuotient conductance
  rw [dirichletEnergyIndSet hSymm, volNormSqIndSet]

/-- `centeredMode W B` is strictly `deg`-orthogonal to constant vectors. -/
theorem centeredModeOrthogonal {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    ∑ u : V, deg W u * centeredMode W B u = 0 := by
  rw [← Finset.sum_add_sum_compl B]
  have hB : ∑ u ∈ B, deg W u * centeredMode W B u = vol W B * vol W Bᶜ := by
    calc
      ∑ u ∈ B, deg W u * centeredMode W B u
          = ∑ u ∈ B, deg W u * vol W Bᶜ :=
            Finset.sum_congr rfl fun u hu => by simp [centeredMode, hu]
      _ = (∑ u ∈ B, deg W u) * vol W Bᶜ := (Finset.sum_mul B (deg W) (vol W Bᶜ)).symm
      _ = vol W B * vol W Bᶜ := rfl
  have hC : ∑ u ∈ Bᶜ, deg W u * centeredMode W B u = -(vol W Bᶜ * vol W B) := by
    calc
      ∑ u ∈ Bᶜ, deg W u * centeredMode W B u
          = ∑ u ∈ Bᶜ, deg W u * (-(vol W B)) :=
            Finset.sum_congr rfl fun u hu => by
              have huNot : u ∉ B := Finset.mem_compl.mp hu
              simp [centeredMode, huNot]
      _ = (∑ u ∈ Bᶜ, deg W u) * (-(vol W B)) := (Finset.sum_mul Bᶜ (deg W) (-(vol W B))).symm
      _ = -(vol W Bᶜ * vol W B) := by unfold vol; ring
  rw [hB, hC]
  ring

theorem dirichletEnergyCenteredMode {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    dirichletEnergy W (centeredMode W B) = (vol W Finset.univ) ^ 2 * cutFlux W B := by
  have hEq : centeredMode W B = fun u => if u ∈ B then vol W Bᶜ else -(vol W B) := rfl
  rw [hEq, dirichletEnergyBipartition hSymm B (vol W Bᶜ) (-(vol W B))]
  have hSum : vol W Bᶜ - -(vol W B) = vol W Finset.univ := by
    linarith [volAddCompl W B]
  rw [hSum]

theorem volNormSqCenteredMode {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    volNormSq W (centeredMode W B) = vol W B * vol W Bᶜ * vol W Finset.univ := by
  unfold volNormSq
  rw [← Finset.sum_add_sum_compl B]
  have hB : ∑ u ∈ B, deg W u * (centeredMode W B u) ^ 2 = vol W B * (vol W Bᶜ) ^ 2 := by
    calc
      ∑ u ∈ B, deg W u * (centeredMode W B u) ^ 2
          = ∑ u ∈ B, deg W u * (vol W Bᶜ) ^ 2 :=
            Finset.sum_congr rfl fun u hu => by simp [centeredMode, hu]
      _ = (∑ u ∈ B, deg W u) * (vol W Bᶜ) ^ 2 := (Finset.sum_mul B (deg W) ((vol W Bᶜ) ^ 2)).symm
      _ = vol W B * (vol W Bᶜ) ^ 2 := rfl
  have hC : ∑ u ∈ Bᶜ, deg W u * (centeredMode W B u) ^ 2 = vol W Bᶜ * (vol W B) ^ 2 := by
    calc
      ∑ u ∈ Bᶜ, deg W u * (centeredMode W B u) ^ 2
          = ∑ u ∈ Bᶜ, deg W u * (vol W B) ^ 2 :=
            Finset.sum_congr rfl fun u hu => by
              have huNot : u ∉ B := Finset.mem_compl.mp hu
              simp [centeredMode, huNot]
      _ = (∑ u ∈ Bᶜ, deg W u) * (vol W B) ^ 2 := (Finset.sum_mul Bᶜ (deg W) ((vol W B) ^ 2)).symm
      _ = vol W Bᶜ * (vol W B) ^ 2 := rfl
  rw [hB, hC]
  have hTot : vol W B + vol W Bᶜ = vol W Finset.univ := volAddCompl W B
  rw [← hTot]
  ring

/-- Exact centered-mode Rayleigh identity: `rayleighQuotient W (centeredMode W B) = conductance W B + conductance W Bᶜ`. -/
theorem centeredModeRayleighEq {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) {B : Finset V}
    (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) :
    0 < volNormSq W (centeredMode W B) ∧
      rayleighQuotient W (centeredMode W B) = conductance W B + conductance W Bᶜ := by
  have hTot : 0 < vol W Finset.univ := by linarith [volAddCompl W B]
  have hNormPos : 0 < volNormSq W (centeredMode W B) := by
    rw [volNormSqCenteredMode]
    exact mul_pos (mul_pos hVolB hVolC) hTot
  refine ⟨hNormPos, ?_⟩
  unfold rayleighQuotient conductance
  rw [dirichletEnergyCenteredMode hSymm, volNormSqCenteredMode, cutFluxCompl hSymm B]
  have hSum : vol W B + vol W Bᶜ = vol W Finset.univ := volAddCompl W B
  field_simp [hVolB.ne', hVolC.ne', hTot.ne']
  rw [← hSum]
  ring

/-- Low conductance on the smaller side forces `rayleighQuotient W (centeredMode W B) ≤ 2 * η`. -/
theorem centeredModeRayleighLeTwoMul {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v) {B : Finset V}
    (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) (hSmall : vol W B ≤ vol W Bᶜ)
    {η : ℝ} (hCut : conductance W B ≤ η) :
    rayleighQuotient W (centeredMode W B) ≤ 2 * η := by
  rw [(centeredModeRayleighEq hSymm hVolB hVolC).2]
  have hComplLe : conductance W Bᶜ ≤ conductance W B := by
    unfold conductance
    rw [cutFluxCompl hSymm B]
    exact div_le_div_of_nonneg_left (cutFluxNonneg hNonneg B) hVolB hSmall
  linarith

end MacroObservableAndDirichlet

/-! ## Section 3: Full Two-Sided Discrete Cheeger Inequality (`(1/2) * φ_W ^ 2 ≤ λ₂ ≤ 2 * φ_W`) -/

section CheegerInequality

open Classical

/-- Small positive-volume bipartitions `B` (`0 < vol W B` and `vol W B ≤ vol W Bᶜ`). -/
noncomputable def validCuts (V : Type*) [Fintype V] [DecidableEq V] (W : V → V → ℝ) :
    Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter fun B => 0 < vol W B ∧ vol W B ≤ vol W Bᶜ

/-- Discrete Cheeger conductance constant `φ_W = min_{B ∈ validCuts V W} conductance W B`. -/
noncomputable def cheegerConstant {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : ℝ :=
  if h : (validCuts V W).Nonempty then (validCuts V W).inf' h (conductance W) else 0

theorem cheegerConstantNonneg {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) :
    0 ≤ cheegerConstant W := by
  unfold cheegerConstant
  by_cases hNe : (validCuts V W).Nonempty
  · rw [dif_pos hNe]
    exact Finset.le_inf' hNe (conductance W) fun B _ => conductanceNonneg hNonneg B
  · rw [dif_neg hNe]

theorem cheegerConstantLeOne {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) :
    cheegerConstant W ≤ 1 := by
  unfold cheegerConstant
  by_cases hNe : (validCuts V W).Nonempty
  · rw [dif_pos hNe]
    obtain ⟨B, hB⟩ := hNe
    exact le_trans (Finset.inf'_le (conductance W) hB) (conductanceLeOne hNonneg B)
  · rw [dif_neg hNe]
    norm_num

theorem cheegerConstantLeConductance {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {B : Finset V} (hVolB : 0 < vol W B) (hSmall : vol W B ≤ vol W Bᶜ) :
    cheegerConstant W ≤ conductance W B := by
  have hMem : B ∈ validCuts V W := by
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hVolB, hSmall⟩
  have hNe : (validCuts V W).Nonempty := ⟨B, hMem⟩
  unfold cheegerConstant
  rw [dif_pos hNe]
  exact Finset.inf'_le (conductance W) hMem

theorem cheegerConstantLeMaxConductance {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {B : Finset V} (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) :
    cheegerConstant W ≤ max (conductance W B) (conductance W Bᶜ) := by
  rcases le_total (vol W B) (vol W Bᶜ) with hSmall | hLarge
  · exact le_trans (cheegerConstantLeConductance hVolB hSmall) (le_max_left _ _)
  · have hComplSmall : vol W Bᶜ ≤ vol W Bᶜᶜ := by simpa using hLarge
    exact le_trans (cheegerConstantLeConductance hVolC hComplSmall) (le_max_right _ _)

theorem leCheegerConstant {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    {φ₀ : ℝ} (hNe : (validCuts V W).Nonempty)
    (hAll : ∀ B ∈ validCuts V W, φ₀ ≤ conductance W B) :
    φ₀ ≤ cheegerConstant W := by
  unfold cheegerConstant
  rw [dif_pos hNe]
  exact Finset.le_inf' hNe (conductance W) hAll

theorem existsCheegerMinimizer {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hNe : (validCuts V W).Nonempty) :
    ∃ B ∈ validCuts V W, conductance W B = cheegerConstant W := by
  obtain ⟨B, hBMem, hBEq⟩ := Finset.exists_mem_eq_inf' hNe (conductance W)
  refine ⟨B, hBMem, ?_⟩
  unfold cheegerConstant
  rw [dif_pos hNe, hBEq]

theorem validCutsNonemptyOfTwoPosDeg {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W u v)
    {u₁ u₂ : V} (hNe : u₁ ≠ u₂) (hDeg₁ : 0 < deg W u₁) (hDeg₂ : 0 < deg W u₂) :
    (validCuts V W).Nonempty := by
  let B : Finset V := {u₁}
  have hVolB : 0 < vol W B := by
    unfold vol B
    simpa using hDeg₁
  have hMemC : u₂ ∈ Bᶜ := by
    simp [B, hNe.symm]
  have hVolC : 0 < vol W Bᶜ := by
    unfold vol
    have hSingle : deg W u₂ ≤ ∑ u ∈ Bᶜ, deg W u :=
      Finset.single_le_sum (fun u _ => degNonneg hNonneg u) hMemC
    linarith
  rcases le_total (vol W B) (vol W Bᶜ) with hSmall | hLarge
  · exact ⟨B, by simp [validCuts, hVolB, hSmall]⟩
  · refine ⟨Bᶜ, ?_⟩
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and, compl_compl]
    exact ⟨hVolC, hLarge⟩

theorem validCutsNonemptyOfPosVolSides {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {B : Finset V} (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) :
    (validCuts V W).Nonempty := by
  rcases le_total (vol W B) (vol W Bᶜ) with hSmall | hLarge
  · exact ⟨B, by simp [validCuts, hVolB, hSmall]⟩
  · refine ⟨Bᶜ, ?_⟩
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and, compl_compl]
    exact ⟨hVolC, hLarge⟩

theorem cheegerConstantPermuteInvariant {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (W : V → V → ℝ) :
    cheegerConstant (permuteKernel π W) = cheegerConstant W := by
  have hFwd : ∀ B ∈ validCuts V W, B.map π.toEmbedding ∈ validCuts V (permuteKernel π W) := by
    intro B hB
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    rw [complMapPerm, volPermute, volPermute]
    exact hB
  have hBwd : ∀ B' ∈ validCuts V (permuteKernel π W),
      B'.map π.symm.toEmbedding ∈ validCuts V W := by
    intro B' hB'
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hB' ⊢
    have hMapBack : (B'.map π.symm.toEmbedding).map π.toEmbedding = B' := by
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨π.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have hV1 : vol W (B'.map π.symm.toEmbedding) = vol (permuteKernel π W) B' := by
      simpa [hMapBack] using (volPermute π W (B'.map π.symm.toEmbedding)).symm
    have hV2 : vol W (B'.map π.symm.toEmbedding)ᶜ = vol (permuteKernel π W) B'ᶜ := by
      have hCompl := volPermute π W (B'.map π.symm.toEmbedding)ᶜ
      rw [← complMapPerm, hMapBack] at hCompl
      exact hCompl.symm
    rw [hV1, hV2]
    exact hB'
  by_cases hNe : (validCuts V W).Nonempty
  · obtain ⟨B, hB, hBEq⟩ := existsCheegerMinimizer W hNe
    have hNe' : (validCuts V (permuteKernel π W)).Nonempty := ⟨B.map π.toEmbedding, hFwd B hB⟩
    obtain ⟨B', hB', hB'Eq⟩ := existsCheegerMinimizer (permuteKernel π W) hNe'
    have hLe1 : cheegerConstant (permuteKernel π W) ≤ cheegerConstant W := by
      rw [← hBEq, ← conductancePermuteInvariant π W B]
      unfold cheegerConstant
      rw [dif_pos hNe']
      exact Finset.inf'_le (conductance (permuteKernel π W)) (hFwd B hB)
    have hLe2 : cheegerConstant W ≤ cheegerConstant (permuteKernel π W) := by
      have hMapBack : (B'.map π.symm.toEmbedding).map π.toEmbedding = B' := by
        ext y
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hy
          exact ⟨π.symm y, ⟨y, hy, rfl⟩, by simp⟩
      have hCondEq : conductance W (B'.map π.symm.toEmbedding) =
          conductance (permuteKernel π W) B' := by
        simpa [hMapBack] using
          (conductancePermuteInvariant π W (B'.map π.symm.toEmbedding)).symm
      rw [← hB'Eq, ← hCondEq]
      unfold cheegerConstant
      rw [dif_pos hNe]
      exact Finset.inf'_le (conductance W) (hBwd B' hB')
    exact le_antisymm hLe1 hLe2
  · have hNe' : ¬ (validCuts V (permuteKernel π W)).Nonempty := by
      intro ⟨B', hB'⟩
      exact hNe ⟨B'.map π.symm.toEmbedding, hBwd B' hB'⟩
    unfold cheegerConstant
    rw [dif_neg hNe, dif_neg hNe']

/-- Set of Rayleigh quotients over `vol`-mean-zero non-zero functions on `(V, W)`. -/
def meanZeroRayleighSet {V : Type*} [Fintype V] (W : V → V → ℝ) : Set ℝ :=
  {r : ℝ | ∃ f : V → ℝ, (∑ u : V, deg W u * f u = 0) ∧ 0 < volNormSq W f ∧
    rayleighQuotient W f = r}

/-- Variational spectral gap `λ₂(W) = sInf (meanZeroRayleighSet W)`. -/
noncomputable def spectralGap {V : Type*} [Fintype V] (W : V → V → ℝ) : ℝ :=
  sInf (meanZeroRayleighSet W)

theorem meanZeroRayleighSetPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) :
    meanZeroRayleighSet (permuteKernel π W) = meanZeroRayleighSet W := by
  ext r
  simp only [meanZeroRayleighSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨g, hOrth, hNorm, hRay⟩
    refine ⟨fun u => g (π u), ?_, ?_, ?_⟩
    · have hSum := Fintype.sum_equiv π (fun u => deg W u * g (π u))
        (fun v => deg (permuteKernel π W) v * g v) (fun u => by dsimp only; rw [degPermute])
      rw [hSum, hOrth]
    · have hNormEq := volNormSqPermute π W (fun u => g (π u))
      have hFun : (fun v => g (π (π.symm v))) = g := by funext v; simp
      rw [hFun] at hNormEq
      linarith
    · have hRayEq := rayleighQuotientPermute π W (fun u => g (π u))
      have hFun : (fun v => g (π (π.symm v))) = g := by funext v; simp
      rw [hFun] at hRayEq
      rw [← hRayEq, hRay]
  · rintro ⟨f, hOrth, hNorm, hRay⟩
    refine ⟨fun v => f (π.symm v), ?_, ?_, ?_⟩
    · have hSum := Fintype.sum_equiv π.symm
        (fun v => deg (permuteKernel π W) v * f (π.symm v))
        (fun u => deg W u * f u)
        (fun v => by
          dsimp only
          have hDeg : deg (permuteKernel π W) v = deg W (π.symm v) := by
            simpa using degPermute π W (π.symm v)
          rw [hDeg])
      rw [hSum, hOrth]
    · rwa [volNormSqPermute]
    · rwa [rayleighQuotientPermute]

theorem spectralGapPermuteInvariant {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) :
    spectralGap (permuteKernel π W) = spectralGap W := by
  unfold spectralGap
  rw [meanZeroRayleighSetPermute]

theorem spectralGapNonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (hNe : (meanZeroRayleighSet W).Nonempty) :
    0 ≤ spectralGap W := by
  refine le_csInf hNe ?_
  rintro r ⟨f, _, _, rfl⟩
  exact rayleighQuotientNonneg hNonneg f

theorem spectralGapLeRayleigh {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {f : V → ℝ}
    (hOrth : ∑ u : V, deg W u * f u = 0) (hNorm : 0 < volNormSq W f) :
    spectralGap W ≤ rayleighQuotient W f := by
  have hBdd : BddBelow (meanZeroRayleighSet W) :=
    ⟨0, fun r ⟨g, _, _, hg⟩ => hg ▸ rayleighQuotientNonneg hNonneg g⟩
  exact csInf_le hBdd ⟨f, hOrth, hNorm, rfl⟩

/-- Discrete Cheeger upper bound: `spectralGap W ≤ 2 * cheegerConstant W`. -/
theorem spectralGapLeTwoMulCheegerConstant {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (hNe : (validCuts V W).Nonempty) :
    (meanZeroRayleighSet W).Nonempty ∧ spectralGap W ≤ 2 * cheegerConstant W := by
  obtain ⟨B, hBMem, hBEq⟩ := existsCheegerMinimizer W hNe
  simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hBMem
  have hVolB : 0 < vol W B := hBMem.1
  have hSmall : vol W B ≤ vol W Bᶜ := hBMem.2
  have hVolC : 0 < vol W Bᶜ := lt_of_lt_of_le hVolB hSmall
  have hOrth : ∑ u : V, deg W u * centeredMode W B u = 0 := centeredModeOrthogonal W B
  have hNorm : 0 < volNormSq W (centeredMode W B) :=
    (centeredModeRayleighEq hSymm hVolB hVolC).1
  have hRay : rayleighQuotient W (centeredMode W B) ≤ 2 * cheegerConstant W := by
    rw [← hBEq]
    exact centeredModeRayleighLeTwoMul hSymm hNonneg hVolB hVolC hSmall (le_refl _)
  refine ⟨⟨rayleighQuotient W (centeredMode W B), centeredMode W B, hOrth, hNorm, rfl⟩, ?_⟩
  exact le_trans (spectralGapLeRayleigh hNonneg hOrth hNorm) hRay

/-- Volume-weighted median: there exists `m : ℝ` such that both `{u | m < f u}` and `{u | f u < m}`
have volume at most half the total volume. -/
theorem existsVolMedian {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (hNe : (Finset.univ : Finset V).Nonempty) (f : V → ℝ) :
    ∃ m : ℝ,
      vol W (Finset.univ.filter fun u => m < f u) ≤ vol W Finset.univ / 2 ∧
      vol W (Finset.univ.filter fun u => f u < m) ≤ vol W Finset.univ / 2 := by
  let vals : Finset ℝ := Finset.univ.image f
  let M : Finset ℝ := vals.filter fun m =>
    vol W Finset.univ / 2 ≤ vol W (Finset.univ.filter fun u => f u ≤ m)
  obtain ⟨uMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup' hNe f
  have hMaxMem : f uMax ∈ M := by
    simp only [M, vals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨uMax, rfl⟩, ?_⟩
    have hAllUniv : (Finset.univ.filter fun u => f u ≤ f uMax) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [← hMaxEq]
      exact Finset.le_sup' f (Finset.mem_univ u)
    rw [hAllUniv]
    linarith [volNonneg hNonneg Finset.univ]
  have hMNe : M.Nonempty := ⟨f uMax, hMaxMem⟩
  obtain ⟨m, hmMem, hmEq⟩ := Finset.exists_mem_eq_inf' hMNe id
  have hmProp : m ∈ vals ∧ vol W Finset.univ / 2 ≤ vol W (Finset.univ.filter fun u => f u ≤ m) := by
    simpa [M] using hmMem
  have hGt : vol W (Finset.univ.filter fun u => m < f u) ≤ vol W Finset.univ / 2 := by
    have hCompl : (Finset.univ.filter fun u => f u ≤ m)ᶜ =
        Finset.univ.filter fun u => m < f u := by
      ext u
      simp [not_le]
    have hAdd := volAddCompl W (Finset.univ.filter fun u => f u ≤ m)
    rw [hCompl] at hAdd
    linarith [hmProp.2]
  have hLt : vol W (Finset.univ.filter fun u => f u < m) ≤ vol W Finset.univ / 2 := by
    rcases (Finset.univ.filter fun u => f u < m).eq_empty_or_nonempty with hEmp | hLtNe
    · rw [hEmp]
      have hVolEmpty : vol W ∅ = 0 := by simp [vol]
      rw [hVolEmpty]
      linarith [volNonneg hNonneg Finset.univ]
    · obtain ⟨uLt, huLtMem, huLtEq⟩ := Finset.exists_mem_eq_sup' hLtNe f
      have huLtProp : f uLt < m := (Finset.mem_filter.mp huLtMem).2
      have hm'NotMem : f uLt ∉ M := by
        intro hMem'
        have hLe := Finset.inf'_le id hMem'
        rw [hmEq] at hLe
        dsimp only [id] at hLe
        linarith
      have hm'Vals : f uLt ∈ vals := by
        simp only [vals, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨uLt, rfl⟩
      have hm'Vol : vol W (Finset.univ.filter fun u => f u ≤ f uLt) < vol W Finset.univ / 2 := by
        by_contra hNotLt
        have hGe : vol W Finset.univ / 2 ≤ vol W (Finset.univ.filter fun u => f u ≤ f uLt) :=
          le_of_not_gt hNotLt
        exact hm'NotMem (Finset.mem_filter.mpr ⟨hm'Vals, hGe⟩)
      have hSub : Finset.univ.filter (fun u => f u < m) ⊆
          Finset.univ.filter (fun u => f u ≤ f uLt) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [← huLtEq]
        exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
      have hMono : vol W (Finset.univ.filter fun u => f u < m) ≤
          vol W (Finset.univ.filter fun u => f u ≤ f uLt) := by
        unfold vol
        exact Finset.sum_le_sum_of_subset_of_nonneg hSub fun u _ _ => degNonneg hNonneg u
      exact le_trans hMono (le_of_lt hm'Vol)
  exact ⟨m, hGt, hLt⟩

/-- Insertion into a nondecreasing list of reals. -/
noncomputable def insertSorted (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Nondecreasing predicate on a list of reals. -/
def isNondec : List ℝ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ isNondec (b :: rest)

theorem memInsertSorted (x z : ℝ) (l : List ℝ) :
    z ∈ insertSorted x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    by_cases hxy : x ≤ y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte, List.mem_cons, ih]
      tauto

theorem isNondecCons {a : ℝ} {l : List ℝ} (hnd : isNondec l) (hAll : ∀ z ∈ l, a ≤ z) :
    isNondec (a :: l) := by
  cases l with
  | nil => trivial
  | cons b bs => exact ⟨hAll b (by simp), hnd⟩

theorem isNondecMemLe (a : ℝ) (rest : List ℝ) (hnd : isNondec (a :: rest)) :
    ∀ z ∈ a :: rest, a ≤ z := by
  revert hnd
  induction rest generalizing a with
  | nil =>
    intro _ z hz
    simp only [List.mem_singleton] at hz
    rw [hz]
  | cons b bs ih =>
    intro hnd z hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact le_rfl
    · exact le_trans hnd.1 (ih b hnd.2 z hz')

theorem isNondecInsertSorted (x : ℝ) {l : List ℝ} (hnd : isNondec l) :
    isNondec (insertSorted x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    unfold insertSorted
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]
      exact ⟨hxy, hnd⟩
    · simp only [hxy, ↓reduceIte]
      have hyx : y ≤ x := le_of_not_ge hxy
      have hndYs : isNondec ys := by
        cases ys with
        | nil => trivial
        | cons _ _ => exact hnd.2
      refine isNondecCons (ih hndYs) fun z hz => ?_
      rw [memInsertSorted] at hz
      rcases hz with rfl | hzYs
      · exact hyx
      · exact isNondecMemLe y ys hnd z (List.mem_cons_of_mem y hzYs)

theorem foldrInsertSortedNondec (xs : List ℝ) :
    isNondec (xs.foldr insertSorted []) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact isNondecInsertSorted x ih

theorem memFoldrInsertSorted (z : ℝ) (xs : List ℝ) :
    z ∈ xs.foldr insertSorted [] ↔ z ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, memInsertSorted, ih, List.mem_cons]

/-- Nondecreasing threshold list starting at `0` and containing every `(h u) ^ 2`. -/
noncomputable def sortedSqList {V : Type*} [Fintype V] (h : V → ℝ) : List ℝ :=
  0 :: ((Finset.univ : Finset V).toList.map fun u => (h u) ^ 2).foldr insertSorted []

theorem memSortedSqList {V : Type*} [Fintype V] (h : V → ℝ) (u : V) :
    (h u) ^ 2 ∈ sortedSqList h := by
  unfold sortedSqList
  rw [List.mem_cons]
  right
  rw [memFoldrInsertSorted, List.mem_map]
  exact ⟨u, Finset.mem_toList.mpr (Finset.mem_univ u), rfl⟩

theorem sortedSqListNonneg {V : Type*} [Fintype V] (h : V → ℝ) :
    ∀ z ∈ sortedSqList h, 0 ≤ z := by
  intro z hz
  unfold sortedSqList at hz
  rw [List.mem_cons] at hz
  rcases hz with rfl | hz'
  · exact le_refl 0
  · rw [memFoldrInsertSorted, List.mem_map] at hz'
    rcases hz' with ⟨u, _, rfl⟩
    exact sq_nonneg (h u)

theorem sortedSqListNondec {V : Type*} [Fintype V] (h : V → ℝ) :
    isNondec (sortedSqList h) := by
  unfold sortedSqList
  refine isNondecCons (foldrInsertSortedNondec _) fun z hz => ?_
  rw [memFoldrInsertSorted, List.mem_map] at hz
  rcases hz with ⟨u, _, rfl⟩
  exact sq_nonneg (h u)

/-- Indicator layer-cake telescoping sum for threshold `x` along a list `ts`. -/
noncomputable def indSum (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b ≤ x then b - a else 0) + indSum x (b :: rest)

/-- Pair indicator layer-cake telescoping sum for `(x, y)` along a list `ts`. -/
noncomputable def pairIndSum (x y : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b ≤ x ∧ ¬ (b ≤ y) then b - a else 0) + pairIndSum x y (b :: rest)

theorem indSumEqZeroOfLe (x a : ℝ) (rest : List ℝ)
    (hnd : isNondec (a :: rest)) (hle : x ≤ a) :
    indSum x (a :: rest) = 0 := by
  revert hnd hle
  induction rest generalizing a with
  | nil =>
    intro _ _
    simp [indSum]
  | cons b bs ih =>
    intro hnd hle
    have hab : a ≤ b := hnd.1
    have hIh : indSum x (b :: bs) = 0 := ih b hnd.2 (le_trans hle hab)
    unfold indSum
    rw [hIh, add_zero]
    by_cases hbx : b ≤ x
    · have hEq : b = a := le_antisymm (le_trans hbx hle) hab
      subst hEq
      simp [hbx]
    · simp [hbx]

theorem indSumEqSub (x a : ℝ) (rest : List ℝ)
    (hnd : isNondec (a :: rest)) (hmem : x ∈ a :: rest) :
    indSum x (a :: rest) = x - a := by
  revert hnd hmem
  induction rest generalizing a with
  | nil =>
    intro _ hmem
    simp only [List.mem_singleton] at hmem
    simp [indSum, hmem]
  | cons b bs ih =>
    intro hnd hmem
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · rw [indSumEqZeroOfLe x x (b :: bs) hnd (le_refl x)]
      ring
    · have hbx : b ≤ x := isNondecMemLe b bs hnd.2 x hmem'
      unfold indSum
      rw [if_pos hbx, ih b hnd.2 hmem']
      ring

theorem pairIndSumEqSub (x y : ℝ) (l : List ℝ) (hyx : y ≤ x) :
    pairIndSum x y l = indSum x l - indSum y l := by
  cases l with
  | nil => simp [pairIndSum, indSum]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [pairIndSum, indSum]
    | cons b bs ih =>
      unfold pairIndSum indSum
      rw [ih b]
      by_cases hby : b ≤ y
      · have hbx : b ≤ x := le_trans hby hyx
        simp [hbx, hby]
      · by_cases hbx : b ≤ x
        · simp [hbx, hby]
          ring
        · simp [hbx, hby]

theorem pairIndSumEqZeroOfLe (x y : ℝ) (l : List ℝ) (hxy : x ≤ y) :
    pairIndSum x y l = 0 := by
  cases l with
  | nil => simp [pairIndSum]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [pairIndSum]
    | cons b bs ih =>
      unfold pairIndSum
      rw [ih b, add_zero]
      by_cases hbx : b ≤ x
      · have hby : b ≤ y := le_trans hbx hxy
        simp [hbx, hby]
      · simp [hbx]

theorem pairIndSumAddSymm (x y a : ℝ) (rest : List ℝ)
    (hnd : isNondec (a :: rest)) (hx : x ∈ a :: rest) (hy : y ∈ a :: rest) :
    pairIndSum x y (a :: rest) + pairIndSum y x (a :: rest) = |x - y| := by
  rcases le_total y x with hyx | hxy
  · rw [pairIndSumEqSub x y (a :: rest) hyx,
        pairIndSumEqZeroOfLe y x (a :: rest) hyx,
        indSumEqSub x a rest hnd hx,
        indSumEqSub y a rest hnd hy,
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring
  · rw [pairIndSumEqZeroOfLe x y (a :: rest) hxy,
        pairIndSumEqSub y x (a :: rest) hxy,
        indSumEqSub x a rest hnd hx,
        indSumEqSub y a rest hnd hy,
        abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring

/-- Superlevel set `{u | t ≤ (h u) ^ 2}`. -/
noncomputable def levelCut {V : Type*} [Fintype V] (h : V → ℝ) (t : ℝ) : Finset V :=
  Finset.univ.filter fun u => t ≤ (h u) ^ 2

/-- Coarea volume integral along sorted threshold list `l`. -/
noncomputable def coareaVolSum {V : Type*} [Fintype V]
    (W : V → V → ℝ) (h : V → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * vol W (levelCut h b) + coareaVolSum W h (b :: rest)

/-- Coarea cut-flux integral along sorted threshold list `l`. -/
noncomputable def coareaCutSum {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (h : V → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * cutFlux W (levelCut h b) + coareaCutSum W h (b :: rest)

theorem coareaVolSumEq {V : Type*} [Fintype V]
    (W : V → V → ℝ) (h : V → ℝ) (l : List ℝ) :
    coareaVolSum W h l = ∑ u : V, deg W u * indSum ((h u) ^ 2) l := by
  cases l with
  | nil => simp [coareaVolSum, indSum]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [coareaVolSum, indSum]
    | cons b bs ih =>
      unfold coareaVolSum indSum
      rw [ih b]
      have hStep : (b - a) * vol W (levelCut h b) =
          ∑ u : V, deg W u * (if b ≤ (h u) ^ 2 then b - a else 0) := by
        unfold vol levelCut
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : b ≤ (h u) ^ 2 <;> simp [hu, mul_comm]
      rw [hStep, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring

theorem coareaCutSumEq {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (h : V → ℝ) (l : List ℝ) :
    coareaCutSum W h l =
      ∑ u : V, ∑ v : V, W u v * pairIndSum ((h u) ^ 2) ((h v) ^ 2) l := by
  cases l with
  | nil => simp [coareaCutSum, pairIndSum]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [coareaCutSum, pairIndSum]
    | cons b bs ih =>
      unfold coareaCutSum pairIndSum
      rw [ih b]
      have hCompl : (levelCut h b)ᶜ = Finset.univ.filter fun v => ¬ (b ≤ (h v) ^ 2) := by
        ext v
        simp [levelCut]
      have hStep : (b - a) * cutFlux W (levelCut h b) =
          ∑ u : V, ∑ v : V,
            W u v * (if b ≤ (h u) ^ 2 ∧ ¬ (b ≤ (h v) ^ 2) then b - a else 0) := by
        unfold cutFlux
        rw [hCompl]
        unfold levelCut
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_filter]
        by_cases hu : b ≤ (h u) ^ 2
        · simp only [hu, ↓reduceIte, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : ¬ (b ≤ (h v) ^ 2) <;> simp [hv, mul_comm]
        · simp [hu]
      rw [hStep, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring

theorem cheegerCoareaStep {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {h : V → ℝ}
    (hhNonneg : ∀ u, 0 ≤ h u)
    (hhSmall : vol W (Finset.univ.filter fun u => 0 < h u) ≤ vol W Finset.univ / 2)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (cheegerConstant W * vol W (levelCut h b)) ≤
      (b - a) * cutFlux W (levelCut h b) := by
  by_cases hb0 : b = 0
  · have hEq : b - a = 0 := by linarith
    simp [hEq]
  · have hbPos : 0 < b := lt_of_le_of_ne (le_trans ha0 hab) (Ne.symm hb0)
    have hSub : levelCut h b ⊆ Finset.univ.filter fun u => 0 < h u := by
      intro u hu
      simp only [levelCut, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hSqPos : 0 < (h u) ^ 2 := lt_of_lt_of_le hbPos hu
      have hNe0 : h u ≠ 0 := fun hz => by rw [hz] at hSqPos; norm_num at hSqPos
      exact lt_of_le_of_ne (hhNonneg u) (Ne.symm hNe0)
    have hVolLeHalf : vol W (levelCut h b) ≤ vol W Finset.univ / 2 :=
      le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hSub fun u _ _ => degNonneg hNonneg u)
        hhSmall
    have hVolSmall : vol W (levelCut h b) ≤ vol W (levelCut h b)ᶜ := by
      linarith [volAddCompl W (levelCut h b)]
    have hCore : cheegerConstant W * vol W (levelCut h b) ≤ cutFlux W (levelCut h b) := by
      by_cases hVol0 : vol W (levelCut h b) = 0
      · rw [hVol0, mul_zero]
        exact cutFluxNonneg hNonneg _
      · have hVolPos : 0 < vol W (levelCut h b) :=
          lt_of_le_of_ne (volNonneg hNonneg _) (Ne.symm hVol0)
        have hCheegerLe := cheegerConstantLeConductance hVolPos hVolSmall
        unfold conductance at hCheegerLe
        calc
          cheegerConstant W * vol W (levelCut h b)
              ≤ (cutFlux W (levelCut h b) / vol W (levelCut h b)) * vol W (levelCut h b) :=
                mul_le_mul_of_nonneg_right hCheegerLe (volNonneg hNonneg _)
          _ = cutFlux W (levelCut h b) := div_mul_cancel₀ _ hVol0
    exact mul_le_mul_of_nonneg_left hCore (sub_nonneg.mpr hab)

theorem cheegerCoareaLe {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {h : V → ℝ}
    (hhNonneg : ∀ u, 0 ≤ h u)
    (hhSmall : vol W (Finset.univ.filter fun u => 0 < h u) ≤ vol W Finset.univ / 2)
    (l : List ℝ) (hnd : isNondec l) (hl0 : ∀ z ∈ l, 0 ≤ z) :
    cheegerConstant W * coareaVolSum W h l ≤ coareaCutSum W h l := by
  cases l with
  | nil => simp [coareaVolSum, coareaCutSum]
  | cons a rest =>
    revert hnd hl0
    induction rest generalizing a with
    | nil =>
      intro _ _
      simp [coareaVolSum, coareaCutSum]
    | cons b bs ih =>
      intro hnd hl0
      have ha0 : 0 ≤ a := hl0 a (by simp)
      have hStep := cheegerCoareaStep hNonneg hhNonneg hhSmall ha0 hnd.1
      have hTail := ih b hnd.2 fun z hz => hl0 z (List.mem_cons_of_mem a hz)
      unfold coareaVolSum coareaCutSum
      linarith

theorem coareaVolLowerBound {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {h : V → ℝ} (hhNonneg : ∀ u, 0 ≤ h u)
    (hhSmall : vol W (Finset.univ.filter fun u => 0 < h u) ≤ vol W Finset.univ / 2) :
    2 * cheegerConstant W * volNormSq W h ≤
      ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| := by
  let ts := sortedSqList h
  have hnd : isNondec ts := sortedSqListNondec h
  have hts0 : ∀ z ∈ ts, 0 ≤ z := sortedSqListNonneg h
  have hVolEq : coareaVolSum W h ts = volNormSq W h := by
    rw [coareaVolSumEq]
    unfold volNormSq
    refine Finset.sum_congr rfl fun u _ => ?_
    have hMem := memSortedSqList h u
    have hInd := indSumEqSub ((h u) ^ 2) 0
      (((Finset.univ : Finset V).toList.map fun u => (h u) ^ 2).foldr insertSorted []) hnd hMem
    dsimp only [ts, sortedSqList]
    rw [hInd]
    ring
  have hCutEq : 2 * coareaCutSum W h ts =
      ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| := by
    have h1 := coareaCutSumEq W h ts
    have h2 : coareaCutSum W h ts =
        ∑ u : V, ∑ v : V, W u v * pairIndSum ((h v) ^ 2) ((h u) ^ 2) ts := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hSymm u v]
    have hAdd : 2 * coareaCutSum W h ts =
        (∑ u : V, ∑ v : V, W u v * pairIndSum ((h u) ^ 2) ((h v) ^ 2) ts) +
          (∑ u : V, ∑ v : V, W u v * pairIndSum ((h v) ^ 2) ((h u) ^ 2) ts) := by
      linarith
    rw [hAdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hPair := pairIndSumAddSymm ((h u) ^ 2) ((h v) ^ 2) 0
      (((Finset.univ : Finset V).toList.map fun u => (h u) ^ 2).foldr insertSorted [])
      hnd (memSortedSqList h u) (memSortedSqList h v)
    dsimp only [ts, sortedSqList]
    rw [← mul_add, hPair]
  have hLe := cheegerCoareaLe hNonneg hhNonneg hhSmall ts hnd hts0
  rw [hVolEq] at hLe
  linarith

/-- Quadratic Cheeger bound for non-negative half-supported functions:
`(1 / 2) * cheegerConstant W ^ 2 * volNormSq W h ≤ dirichletEnergy W h`. -/
theorem cheegerNonnegHalfSqLeDirichlet {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {h : V → ℝ} (hhNonneg : ∀ u, 0 ≤ h u)
    (hhSmall : vol W (Finset.univ.filter fun u => 0 < h u) ≤ vol W Finset.univ / 2) :
    (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W h ≤ dirichletEnergy W h := by
  by_cases hNorm0 : volNormSq W h = 0
  · rw [hNorm0, mul_zero]
    exact dirichletEnergyNonneg hNonneg h
  · have hNormPos : 0 < volNormSq W h :=
      lt_of_le_of_ne (volNormSqNonneg hNonneg h) (Ne.symm hNorm0)
    let N : ℝ := ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2|
    have hLower : 2 * cheegerConstant W * volNormSq W h ≤ N :=
      coareaVolLowerBound hSymm hNonneg hhNonneg hhSmall
    have hLNonneg : 0 ≤ 2 * cheegerConstant W * volNormSq W h :=
      mul_nonneg (mul_nonneg (by norm_num) (cheegerConstantNonneg hNonneg)) hNormPos.le
    let A : V × V → ℝ := fun p => Real.sqrt (W p.1 p.2) * |h p.1 - h p.2|
    let B : V × V → ℝ := fun p => Real.sqrt (W p.1 p.2) * (h p.1 + h p.2)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) A B
    have hProdEq : ∑ p : V × V, A p * B p = N := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      dsimp only [A, B]
      have hSqSub : |(h u) ^ 2 - (h v) ^ 2| = |h u - h v| * (h u + h v) := by
        have hFac : (h u) ^ 2 - (h v) ^ 2 = (h u - h v) * (h u + h v) := by ring
        rw [hFac, abs_mul, abs_of_nonneg (add_nonneg (hhNonneg u) (hhNonneg v))]
      rw [hSqSub]
      calc
        (Real.sqrt (W u v) * |h u - h v|) * (Real.sqrt (W u v) * (h u + h v))
            = (Real.sqrt (W u v) * Real.sqrt (W u v)) * (|h u - h v| * (h u + h v)) := by ring
        _ = W u v * (|h u - h v| * (h u + h v)) := by
              rw [Real.mul_self_sqrt (hNonneg u v)]
    have hASq : ∑ p : V × V, (A p) ^ 2 = 2 * dirichletEnergy W h := by
      rw [Fintype.sum_prod_type]
      unfold dirichletEnergy
      have hSumEq : ∑ u : V, ∑ v : V, (A (u, v)) ^ 2 =
          ∑ u : V, ∑ v : V, W u v * (h u - h v) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        dsimp only [A]
        rw [mul_pow, Real.sq_sqrt (hNonneg u v), sq_abs]
      rw [hSumEq]
      ring
    have hBSq : ∑ p : V × V, (B p) ^ 2 ≤ 4 * volNormSq W h := by
      rw [Fintype.sum_prod_type]
      have hLePair : ∑ u : V, ∑ v : V, (B (u, v)) ^ 2 ≤
          ∑ u : V, ∑ v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        dsimp only [B]
        rw [mul_pow, Real.sq_sqrt (hNonneg u v)]
        refine mul_le_mul_of_nonneg_left ?_ (hNonneg u v)
        nlinarith [sq_nonneg (h u - h v)]
      have hSumB : ∑ u : V, ∑ v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) =
          4 * volNormSq W h := by
        have hSplit :
            ∑ u : V, ∑ v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) =
              2 * (∑ u : V, ∑ v : V, W u v * (h u) ^ 2) +
                2 * (∑ u : V, ∑ v : V, W u v * (h v) ^ 2) := by
          have hDist : ∀ u v : V,
              W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) =
                2 * (W u v * (h u) ^ 2) + 2 * (W u v * (h v) ^ 2) := fun u v => by ring
          simp_rw [hDist, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hFirst : ∑ u : V, ∑ v : V, W u v * (h u) ^ 2 = volNormSq W h := by
          unfold volNormSq deg
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
        have hSecond : ∑ u : V, ∑ v : V, W u v * (h v) ^ 2 = volNormSq W h := by
          rw [Finset.sum_comm]
          unfold volNormSq deg
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hSymm u v]
        rw [hSplit, hFirst, hSecond]
        ring
      linarith
    rw [hProdEq, hASq] at hCS
    have hNSq : N ^ 2 ≤ 8 * dirichletEnergy W h * volNormSq W h :=
      calc
        N ^ 2 ≤ (2 * dirichletEnergy W h) * ∑ p : V × V, (B p) ^ 2 := hCS
        _ ≤ (2 * dirichletEnergy W h) * (4 * volNormSq W h) :=
          mul_le_mul_of_nonneg_left hBSq (by linarith [dirichletEnergyNonneg hNonneg h])
        _ = 8 * dirichletEnergy W h * volNormSq W h := by ring
    have hSqLower : (2 * cheegerConstant W * volNormSq W h) ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ hLNonneg hLower 2
    have hSqId : (2 * cheegerConstant W * volNormSq W h) ^ 2 =
        (4 * cheegerConstant W ^ 2 * volNormSq W h) * volNormSq W h := by ring
    have hFact : (4 * cheegerConstant W ^ 2 * volNormSq W h) * volNormSq W h ≤
        (8 * dirichletEnergy W h) * volNormSq W h := by
      linarith [hSqLower, hNSq, hSqId]
    have hCancelled : 4 * cheegerConstant W ^ 2 * volNormSq W h ≤ 8 * dirichletEnergy W h :=
      le_of_mul_le_mul_right hFact hNormPos
    linarith

theorem dirichletEnergyPosNegSplitLe {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (g : V → ℝ) :
    dirichletEnergy W (fun u => max (g u) 0) + dirichletEnergy W (fun u => max (-g u) 0) ≤
      dirichletEnergy W g := by
  unfold dirichletEnergy
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by norm_num)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hDist :
      W u v * (max (g u) 0 - max (g v) 0) ^ 2 + W u v * (max (-g u) 0 - max (-g v) 0) ^ 2 =
        W u v * ((max (g u) 0 - max (g v) 0) ^ 2 + (max (-g u) 0 - max (-g v) 0) ^ 2) := by
    ring
  rw [hDist]
  refine mul_le_mul_of_nonneg_left ?_ (hNonneg u v)
  rcases le_total 0 (g u) with hu | hu <;> rcases le_total 0 (g v) with hv | hv
  · have hu' : -g u ≤ 0 := by linarith
    have hv' : -g v ≤ 0 := by linarith
    rw [max_eq_left hu, max_eq_left hv, max_eq_right hu', max_eq_right hv']
    nlinarith
  · have hu' : -g u ≤ 0 := by linarith
    have hv' : 0 ≤ -g v := by linarith
    rw [max_eq_left hu, max_eq_right hv, max_eq_right hu', max_eq_left hv']
    nlinarith
  · have hu' : 0 ≤ -g u := by linarith
    have hv' : -g v ≤ 0 := by linarith
    rw [max_eq_right hu, max_eq_left hv, max_eq_left hu', max_eq_right hv']
    nlinarith
  · have hu' : 0 ≤ -g u := by linarith
    have hv' : 0 ≤ -g v := by linarith
    rw [max_eq_right hu, max_eq_right hv, max_eq_left hu', max_eq_left hv']
    nlinarith

theorem volNormSqPosNegSplitEq {V : Type*} [Fintype V] (W : V → V → ℝ) (g : V → ℝ) :
    volNormSq W (fun u => max (g u) 0) + volNormSq W (fun u => max (-g u) 0) =
      volNormSq W g := by
  unfold volNormSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases le_total 0 (g u) with hu | hu
  · have hu' : -g u ≤ 0 := by linarith
    dsimp only
    rw [max_eq_left hu, max_eq_right hu']
    ring
  · have hu' : 0 ≤ -g u := by linarith
    dsimp only
    rw [max_eq_right hu, max_eq_left hu']
    ring

theorem volNormSqSubConstGe {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) (m : ℝ) :
    volNormSq W f ≤ volNormSq W (fun u => f u - m) := by
  unfold volNormSq
  have hExp : ∑ u : V, deg W u * (f u - m) ^ 2 =
      (∑ u : V, deg W u * (f u) ^ 2) - 2 * m * (∑ u : V, deg W u * f u) +
        m ^ 2 * vol W Finset.univ := by
    have hTerm : ∀ u : V, deg W u * (f u - m) ^ 2 =
        deg W u * (f u) ^ 2 + (-(2 * m * (deg W u * f u)) + m ^ 2 * deg W u) := fun u => by ring
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    unfold vol
    ring
  rw [hExp, hOrth]
  have hNonnegTerm : 0 ≤ m ^ 2 * vol W Finset.univ :=
    mul_nonneg (sq_nonneg m) (volNonneg hNonneg Finset.univ)
  linarith

/-- Hard quadratic discrete Cheeger lower bound: for every `vol`-mean-zero non-zero vector `f`,
`(1 / 2) * cheegerConstant W ^ 2 ≤ rayleighQuotient W f`. -/
theorem cheegerLowerBound {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) (hNorm : 0 < volNormSq W f) :
    (1 / 2 : ℝ) * cheegerConstant W ^ 2 ≤ rayleighQuotient W f := by
  have hUnivNe : (Finset.univ : Finset V).Nonempty := by
    rcases (Finset.univ : Finset V).eq_empty_or_nonempty with hEmp | hNe
    · unfold volNormSq at hNorm
      rw [hEmp, Finset.sum_empty] at hNorm
      exact absurd hNorm (lt_irrefl 0)
    · exact hNe
  obtain ⟨m, hmGt, hmLt⟩ := existsVolMedian hNonneg hUnivNe f
  let g : V → ℝ := fun u => f u - m
  let gPlus : V → ℝ := fun u => max (g u) 0
  let gMinus : V → ℝ := fun u => max (-g u) 0
  have hgPlusNonneg : ∀ u, 0 ≤ gPlus u := fun u => le_max_right _ _
  have hgMinusNonneg : ∀ u, 0 ≤ gMinus u := fun u => le_max_right _ _
  have hgPlusSmall : vol W (Finset.univ.filter fun u => 0 < gPlus u) ≤ vol W Finset.univ / 2 := by
    have hEq : (Finset.univ.filter fun u => 0 < gPlus u) =
        Finset.univ.filter fun u => m < f u := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gPlus, g, lt_max_iff,
        lt_irrefl, or_false]
      constructor <;> intro h <;> linarith
    rw [hEq]
    exact hmGt
  have hgMinusSmall : vol W (Finset.univ.filter fun u => 0 < gMinus u) ≤ vol W Finset.univ / 2 := by
    have hEq : (Finset.univ.filter fun u => 0 < gMinus u) =
        Finset.univ.filter fun u => f u < m := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gMinus, g, lt_max_iff,
        lt_irrefl, or_false]
      constructor <;> intro h <;> linarith
    rw [hEq]
    exact hmLt
  have hPlus := cheegerNonnegHalfSqLeDirichlet hSymm hNonneg hgPlusNonneg hgPlusSmall
  have hMinus := cheegerNonnegHalfSqLeDirichlet hSymm hNonneg hgMinusNonneg hgMinusSmall
  have hDirG : dirichletEnergy W g = dirichletEnergy W f := by
    unfold dirichletEnergy
    refine congrArg _ (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
    have hDiff : g u - g v = f u - f v := by dsimp [g]; ring
    rw [hDiff]
  have hDirSplit : dirichletEnergy W gPlus + dirichletEnergy W gMinus ≤ dirichletEnergy W f := by
    rw [← hDirG]
    exact dirichletEnergyPosNegSplitLe hNonneg g
  have hNormGe : volNormSq W f ≤ volNormSq W gPlus + volNormSq W gMinus := by
    rw [volNormSqPosNegSplitEq W g]
    exact volNormSqSubConstGe hNonneg hOrth m
  have hCheegerSqNonneg : 0 ≤ (1 / 2 : ℝ) * cheegerConstant W ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hMain : (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W f ≤ dirichletEnergy W f := by
    calc
      (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W f
          ≤ (1 / 2 : ℝ) * cheegerConstant W ^ 2 * (volNormSq W gPlus + volNormSq W gMinus) :=
            mul_le_mul_of_nonneg_left hNormGe hCheegerSqNonneg
      _ = (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W gPlus +
            (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W gMinus := by ring
      _ ≤ dirichletEnergy W gPlus + dirichletEnergy W gMinus := add_le_add hPlus hMinus
      _ ≤ dirichletEnergy W f := hDirSplit
  unfold rayleighQuotient
  exact (le_div_iff₀ hNorm).mpr hMain

/-- Full two-sided discrete Cheeger inequality:
`(1 / 2) * cheegerConstant W ^ 2 ≤ spectralGap W ≤ 2 * cheegerConstant W`. -/
theorem twoSidedDiscreteCheeger {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (hNe : (validCuts V W).Nonempty) :
    (1 / 2 : ℝ) * cheegerConstant W ^ 2 ≤ spectralGap W ∧
      spectralGap W ≤ 2 * cheegerConstant W := by
  have hUpper := spectralGapLeTwoMulCheegerConstant hSymm hNonneg hNe
  have hLower : (1 / 2 : ℝ) * cheegerConstant W ^ 2 ≤ spectralGap W := by
    refine le_csInf hUpper.1 ?_
    rintro r ⟨f, hOrth, hNorm, rfl⟩
    exact cheegerLowerBound hSymm hNonneg hOrth hNorm
  exact ⟨hLower, hUpper.2⟩

end CheegerInequality

/-! ## Section 4: Multi-Step Lazy Markov Variance Contraction, Trapping, & Erasure Walls -/

section LazyMarkovAndWalls

/-- Lazy reversible Markov step `(1 / 2) * x + (1 / 2) * markovStep W x`. -/
noncomputable def lazyStep {V : Type*} [Fintype V] (W : V → V → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  (1 / 2 : ℝ) * x u + (1 / 2 : ℝ) * markovStep W x u

/-- `t`-step iteration of `lazyStep W`. -/
noncomputable def lazyIter {V : Type*} [Fintype V] (W : V → V → ℝ) :
    ℕ → (V → ℝ) → (V → ℝ)
  | 0, x => x
  | t + 1, x => lazyStep W (lazyIter W t x)

/-- Volume-weighted inner product `∑ u, deg W u * x u * y u`. -/
def volInner {V : Type*} [Fintype V] (W : V → V → ℝ) (x y : V → ℝ) : ℝ :=
  ∑ u : V, deg W u * x u * y u

/-- Positive semidefinite lazy Markov bilinear form. -/
noncomputable def lazyBilinear {V : Type*} [Fintype V] (W : V → V → ℝ) (x y : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u + x v) * (y u + y v)

theorem volInnerSelfEqVolNormSq {V : Type*} [Fintype V] (W : V → V → ℝ) (x : V → ℝ) :
    volInner W x x = volNormSq W x := by
  unfold volInner volNormSq
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

theorem lazyBilinearEqVolInnerLazyStep {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v) (x y : V → ℝ) :
    lazyBilinear W x y = volInner W x (lazyStep W y) := by
  unfold volInner lazyStep
  have hRHS :
      ∑ u : V, deg W u * x u * ((1 / 2 : ℝ) * y u + (1 / 2 : ℝ) * markovStep W y u) =
        (1 / 2 : ℝ) * (∑ u : V, deg W u * x u * y u) +
          (1 / 2 : ℝ) * (∑ u : V, x u * (deg W u * markovStep W y u)) := by
    have hTerm : ∀ u : V,
        deg W u * x u * ((1 / 2 : ℝ) * y u + (1 / 2 : ℝ) * markovStep W y u) =
          (1 / 2 : ℝ) * (deg W u * x u * y u) +
            (1 / 2 : ℝ) * (x u * (deg W u * markovStep W y u)) := fun u => by ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hDiag :
      ∑ u : V, deg W u * x u * y u =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v) := by
    have h1 : ∑ u : V, deg W u * x u * y u = ∑ u : V, ∑ v : V, W u v * (x u * y u) := by
      unfold deg
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    have h2 : ∑ u : V, deg W u * x u * y u = ∑ u : V, ∑ v : V, W u v * (x v * y v) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hSymm v u]
    have hAdd : 2 * ∑ u : V, deg W u * x u * y u =
        ∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v) := by
      calc
        2 * ∑ u : V, deg W u * x u * y u
            = (∑ u : V, ∑ v : V, W u v * (x u * y u)) +
                (∑ u : V, ∑ v : V, W u v * (x v * y v)) := by linarith [h1, h2]
        _ = ∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hCross :
      ∑ u : V, x u * (deg W u * markovStep W y u) =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u) := by
    have h1 : ∑ u : V, x u * (deg W u * markovStep W y u) =
        ∑ u : V, ∑ v : V, W u v * (x u * y v) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [degMulMarkovStep hNonneg y u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    have h2 : ∑ u : V, x u * (deg W u * markovStep W y u) =
        ∑ u : V, ∑ v : V, W u v * (x v * y u) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hSymm v u]
    have hAdd : 2 * ∑ u : V, x u * (deg W u * markovStep W y u) =
        ∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u) := by
      calc
        2 * ∑ u : V, x u * (deg W u * markovStep W y u)
            = (∑ u : V, ∑ v : V, W u v * (x u * y v)) +
                (∑ u : V, ∑ v : V, W u v * (x v * y u)) := by linarith [h1, h2]
        _ = ∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  rw [hRHS, hDiag, hCross]
  unfold lazyBilinear
  have hSumComb :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v)) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u)) =
        (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u + x v) * (y u + y v) := by
    have hJoin :
        (∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v)) +
          (∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u)) =
          ∑ u : V, ∑ v : V, W u v * (x u + x v) * (y u + y v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  exact hSumComb.symm

theorem lazyBilinearSelfEq {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (x : V → ℝ) :
    lazyBilinear W x x = volNormSq W x - (1 / 2 : ℝ) * dirichletEnergy W x := by
  unfold lazyBilinear dirichletEnergy
  have hVol : volNormSq W x = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * ((x u) ^ 2 + (x v) ^ 2) := by
    have h1 : volNormSq W x = ∑ u : V, ∑ v : V, W u v * (x u) ^ 2 := by
      unfold volNormSq deg
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
    have h2 : volNormSq W x = ∑ u : V, ∑ v : V, W u v * (x v) ^ 2 := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hSymm v u]
    have hAdd : 2 * volNormSq W x = ∑ u : V, ∑ v : V, W u v * ((x u) ^ 2 + (x v) ^ 2) := by
      calc
        2 * volNormSq W x = (∑ u : V, ∑ v : V, W u v * (x u) ^ 2) +
            (∑ u : V, ∑ v : V, W u v * (x v) ^ 2) := by linarith [h1, h2]
        _ = ∑ u : V, ∑ v : V, W u v * ((x u) ^ 2 + (x v) ^ 2) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  rw [hVol]
  have hId :
      ∑ u : V, ∑ v : V, W u v * (x u + x v) * (x u + x v) =
        2 * (∑ u : V, ∑ v : V, W u v * ((x u) ^ 2 + (x v) ^ 2)) -
          ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hId]
  ring

theorem lazyBilinearNonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (x : V → ℝ) :
    0 ≤ lazyBilinear W x x := by
  unfold lazyBilinear
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  have hSq : W u v * (x u + x v) * (x u + x v) = W u v * (x u + x v) ^ 2 := by ring
  rw [hSq]
  exact mul_nonneg (hNonneg u v) (sq_nonneg _)

theorem lazyBilinearSqLe {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (x y : V → ℝ) :
    (lazyBilinear W x y) ^ 2 ≤ lazyBilinear W x x * lazyBilinear W y y := by
  let A : V × V → ℝ := fun p => (1 / 2 : ℝ) * Real.sqrt (W p.1 p.2) * (x p.1 + x p.2)
  let B : V × V → ℝ := fun p => (1 / 2 : ℝ) * Real.sqrt (W p.1 p.2) * (y p.1 + y p.2)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) A B
  have hXY : ∑ p : V × V, A p * B p = lazyBilinear W x y := by
    rw [Fintype.sum_prod_type]
    unfold lazyBilinear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [A, B]
    have hSq : Real.sqrt (W u v) * Real.sqrt (W u v) = W u v := Real.mul_self_sqrt (hNonneg u v)
    calc
      ((1 / 2 : ℝ) * Real.sqrt (W u v) * (x u + x v)) *
          ((1 / 2 : ℝ) * Real.sqrt (W u v) * (y u + y v))
          = (1 / 4 : ℝ) * ((Real.sqrt (W u v) * Real.sqrt (W u v)) * (x u + x v) * (y u + y v)) := by
            ring
      _ = (1 / 4 : ℝ) * (W u v * (x u + x v) * (y u + y v)) := by rw [hSq]
  have hXX : ∑ p : V × V, (A p) ^ 2 = lazyBilinear W x x := by
    rw [Fintype.sum_prod_type]
    unfold lazyBilinear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [A]
    have hSq : Real.sqrt (W u v) * Real.sqrt (W u v) = W u v := Real.mul_self_sqrt (hNonneg u v)
    calc
      ((1 / 2 : ℝ) * Real.sqrt (W u v) * (x u + x v)) ^ 2
          = (1 / 4 : ℝ) * ((Real.sqrt (W u v) * Real.sqrt (W u v)) * (x u + x v) * (x u + x v)) := by
            ring
      _ = (1 / 4 : ℝ) * (W u v * (x u + x v) * (x u + x v)) := by rw [hSq]
  have hYY : ∑ p : V × V, (B p) ^ 2 = lazyBilinear W y y := by
    rw [Fintype.sum_prod_type]
    unfold lazyBilinear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [B]
    have hSq : Real.sqrt (W u v) * Real.sqrt (W u v) = W u v := Real.mul_self_sqrt (hNonneg u v)
    calc
      ((1 / 2 : ℝ) * Real.sqrt (W u v) * (y u + y v)) ^ 2
          = (1 / 4 : ℝ) * ((Real.sqrt (W u v) * Real.sqrt (W u v)) * (y u + y v) * (y u + y v)) := by
            ring
      _ = (1 / 4 : ℝ) * (W u v * (y u + y v) * (y u + y v)) := by rw [hSq]
  rw [hXY, hXX, hYY] at hCS
  exact hCS

theorem markovStepOrthogonal {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) :
    ∑ u : V, deg W u * markovStep W f u = 0 := by
  calc
    ∑ u : V, deg W u * markovStep W f u
        = ∑ u : V, ∑ v : V, W u v * f v :=
          Finset.sum_congr rfl fun u _ => degMulMarkovStep hNonneg f u
    _ = ∑ v : V, ∑ u : V, W v u * f v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hSymm u v]
    _ = ∑ v : V, deg W v * f v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          unfold deg
          rw [Finset.sum_mul]
    _ = 0 := hOrth

theorem lazyStepOrthogonal {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) :
    ∑ u : V, deg W u * lazyStep W f u = 0 := by
  unfold lazyStep
  have hDist : ∀ u : V, deg W u * ((1 / 2 : ℝ) * f u + (1 / 2 : ℝ) * markovStep W f u) =
      (1 / 2 : ℝ) * (deg W u * f u) + (1 / 2 : ℝ) * (deg W u * markovStep W f u) :=
    fun u => by ring
  simp_rw [hDist, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hOrth, markovStepOrthogonal hSymm hNonneg hOrth]
  ring

theorem lazyIterOrthogonal {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) (t : ℕ) :
    ∑ u : V, deg W u * lazyIter W t f u = 0 := by
  induction t with
  | zero => exact hOrth
  | succ k ih => exact lazyStepOrthogonal hSymm hNonneg ih

/-- One-step lazy Markov variance contraction under a spectral gap floor `lam₂`. -/
theorem lazyStepVolNormSqContraction {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {lam₂ : ℝ} (hGap : ∀ g : V → ℝ, (∑ u : V, deg W u * g u = 0) →
      lam₂ * volNormSq W g ≤ dirichletEnergy W g)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) :
    volNormSq W (lazyStep W f) ≤ (1 - lam₂ / 2) ^ 2 * volNormSq W f := by
  by_cases hZero : volNormSq W (lazyStep W f) = 0
  · rw [hZero]
    exact mul_nonneg (sq_nonneg _) (volNormSqNonneg hNonneg f)
  · have hPos : 0 < volNormSq W (lazyStep W f) :=
      lt_of_le_of_ne (volNormSqNonneg hNonneg _) (Ne.symm hZero)
    have hOrthStep : ∑ u : V, deg W u * lazyStep W f u = 0 :=
      lazyStepOrthogonal hSymm hNonneg hOrth
    have hBound : ∀ g : V → ℝ, (∑ u : V, deg W u * g u = 0) →
        lazyBilinear W g g ≤ (1 - lam₂ / 2) * volNormSq W g := by
      intro g hg
      rw [lazyBilinearSelfEq hSymm g]
      linarith [hGap g hg]
    have hB1 : lazyBilinear W f f ≤ (1 - lam₂ / 2) * volNormSq W f := hBound f hOrth
    have hB2 : lazyBilinear W (lazyStep W f) (lazyStep W f) ≤
        (1 - lam₂ / 2) * volNormSq W (lazyStep W f) := hBound (lazyStep W f) hOrthStep
    have hOneMinus : 0 ≤ 1 - lam₂ / 2 := by
      have hPosB : 0 ≤ lazyBilinear W (lazyStep W f) (lazyStep W f) :=
        lazyBilinearNonneg hNonneg _
      by_contra hNeg
      have hLt : 1 - lam₂ / 2 < 0 := lt_of_not_ge hNeg
      have hProdNeg : (1 - lam₂ / 2) * volNormSq W (lazyStep W f) < 0 :=
        mul_neg_of_neg_of_pos hLt hPos
      linarith
    have hCS := lazyBilinearSqLe hNonneg (lazyStep W f) f
    have hId : lazyBilinear W (lazyStep W f) f = volNormSq W (lazyStep W f) := by
      rw [lazyBilinearEqVolInnerLazyStep hSymm hNonneg, volInnerSelfEqVolNormSq]
    rw [hId] at hCS
    have hProd : (volNormSq W (lazyStep W f)) ^ 2 ≤
        ((1 - lam₂ / 2) * volNormSq W (lazyStep W f)) * ((1 - lam₂ / 2) * volNormSq W f) :=
      le_trans hCS (mul_le_mul hB2 hB1 (lazyBilinearNonneg hNonneg f)
        (mul_nonneg hOneMinus hPos.le))
    have hLhsEq : (volNormSq W (lazyStep W f)) ^ 2 =
        volNormSq W (lazyStep W f) * volNormSq W (lazyStep W f) := by ring
    have hRhsEq : ((1 - lam₂ / 2) * volNormSq W (lazyStep W f)) * ((1 - lam₂ / 2) * volNormSq W f) =
        ((1 - lam₂ / 2) ^ 2 * volNormSq W f) * volNormSq W (lazyStep W f) := by ring
    have hFact : volNormSq W (lazyStep W f) * volNormSq W (lazyStep W f) ≤
        ((1 - lam₂ / 2) ^ 2 * volNormSq W f) * volNormSq W (lazyStep W f) := by
      linarith [hProd, hLhsEq, hRhsEq]
    exact le_of_mul_le_mul_right hFact hPos

/-- `t`-step lazy Markov variance decay:
`volNormSq W (lazyIter W t f) ≤ (1 - lam₂ / 2) ^ (2 * t) * volNormSq W f`. -/
theorem lazyIterVolNormSqDecay {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {lam₂ : ℝ} (hGap : ∀ g : V → ℝ, (∑ u : V, deg W u * g u = 0) →
      lam₂ * volNormSq W g ≤ dirichletEnergy W g)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) (t : ℕ) :
    volNormSq W (lazyIter W t f) ≤ (1 - lam₂ / 2) ^ (2 * t) * volNormSq W f := by
  induction t with
  | zero => simp [lazyIter]
  | succ k ih =>
    have hOrthK : ∑ u : V, deg W u * lazyIter W k f u = 0 :=
      lazyIterOrthogonal hSymm hNonneg hOrth k
    have hStep := lazyStepVolNormSqContraction hSymm hNonneg hGap hOrthK
    have hMul : (1 - lam₂ / 2) ^ 2 * volNormSq W (lazyIter W k f) ≤
        (1 - lam₂ / 2) ^ 2 * ((1 - lam₂ / 2) ^ (2 * k) * volNormSq W f) :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    have hPow : (1 - lam₂ / 2) ^ 2 * ((1 - lam₂ / 2) ^ (2 * k) * volNormSq W f) =
        (1 - lam₂ / 2) ^ (2 * (k + 1)) * volNormSq W f := by
      have hMulPow : (1 - lam₂ / 2) ^ 2 * (1 - lam₂ / 2) ^ (2 * k) =
          (1 - lam₂ / 2) ^ (2 + 2 * k) := (pow_add _ 2 (2 * k)).symm
      have hExp : 2 + 2 * k = 2 * (k + 1) := by omega
      rw [← mul_assoc, hMulPow, hExp]
    calc
      volNormSq W (lazyIter W (k + 1) f)
          = volNormSq W (lazyStep W (lazyIter W k f)) := rfl
      _ ≤ (1 - lam₂ / 2) ^ 2 * volNormSq W (lazyIter W k f) := hStep
      _ ≤ (1 - lam₂ / 2) ^ 2 * ((1 - lam₂ / 2) ^ (2 * k) * volNormSq W f) := hMul
      _ = (1 - lam₂ / 2) ^ (2 * (k + 1)) * volNormSq W f := hPow

/-- Cheeger-driven exponential mixing whenever `0 < cheegerConstant W`. -/
theorem lazyIterCheegerExponentialMixing {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (hCheegerPos : 0 < cheegerConstant W)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) :
    (∀ t : ℕ, volNormSq W (lazyIter W t f) ≤
        (1 - cheegerConstant W ^ 2 / 4) ^ (2 * t) * volNormSq W f) ∧
      Filter.Tendsto (fun t => volNormSq W (lazyIter W t f)) Filter.atTop (nhds 0) := by
  have hGap : ∀ g : V → ℝ, (∑ u : V, deg W u * g u = 0) →
      ((1 / 2 : ℝ) * cheegerConstant W ^ 2) * volNormSq W g ≤ dirichletEnergy W g := by
    intro g hg
    by_cases hG0 : volNormSq W g = 0
    · rw [hG0, mul_zero]
      exact dirichletEnergyNonneg hNonneg g
    · have hGPos : 0 < volNormSq W g :=
        lt_of_le_of_ne (volNormSqNonneg hNonneg g) (Ne.symm hG0)
      have hLow := cheegerLowerBound hSymm hNonneg hg hGPos
      unfold rayleighQuotient at hLow
      exact (le_div_iff₀ hGPos).mp hLow
  have hDecay : ∀ t : ℕ, volNormSq W (lazyIter W t f) ≤
      (1 - cheegerConstant W ^ 2 / 4) ^ (2 * t) * volNormSq W f := by
    intro t
    have h := lazyIterVolNormSqDecay hSymm hNonneg hGap hOrth t
    have hEq : (1 : ℝ) - ((1 / 2 : ℝ) * cheegerConstant W ^ 2) / 2 =
        1 - cheegerConstant W ^ 2 / 4 := by ring
    rwa [hEq] at h
  have hCheegerLe1 : cheegerConstant W ≤ 1 := cheegerConstantLeOne hNonneg
  let r : ℝ := 1 - cheegerConstant W ^ 2 / 4
  have hr0 : 0 ≤ r := by dsimp [r]; nlinarith
  have hr1 : r < 1 := by dsimp [r]; nlinarith [sq_pos_of_pos hCheegerPos]
  have hrSq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hrSq1 : r ^ 2 < 1 := by nlinarith
  have hLimBase : Filter.Tendsto (fun t : ℕ => (r ^ 2) ^ t * volNormSq W f) Filter.atTop (nhds 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hrSq0 hrSq1).mul_const (volNormSq W f)
  have hLim : Filter.Tendsto (fun t : ℕ => r ^ (2 * t) * volNormSq W f) Filter.atTop (nhds 0) := by
    refine hLimBase.congr fun t => ?_
    rw [pow_mul]
  have hTend : Filter.Tendsto (fun t => volNormSq W (lazyIter W t f)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun t => volNormSqNonneg hNonneg _) hDecay
  exact ⟨hDecay, hTend⟩

theorem obsBLazyStepSubObsB {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (B : Finset V) (x : V → ℝ) :
    obsB W B (lazyStep W x) - obsB W B x =
      (1 / 2 : ℝ) * (obsB W B (markovStep W x) - obsB W B x) := by
  unfold obsB lazyStep
  have hSplit :
      ∑ u ∈ B, deg W u * ((1 / 2 : ℝ) * x u + (1 / 2 : ℝ) * markovStep W x u) =
        (1 / 2 : ℝ) * (∑ u ∈ B, deg W u * x u) +
          (1 / 2 : ℝ) * (∑ u ∈ B, deg W u * markovStep W x u) := by
    have hTerm : ∀ u : V, deg W u * ((1 / 2 : ℝ) * x u + (1 / 2 : ℝ) * markovStep W x u) =
        (1 / 2 : ℝ) * (deg W u * x u) + (1 / 2 : ℝ) * (deg W u * markovStep W x u) :=
      fun u => by ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hSplit]
  ring

theorem lazyStepBoundsUnit {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {x : V → ℝ} (hx : ∀ u, 0 ≤ x u ∧ x u ≤ 1) (u : V) :
    0 ≤ lazyStep W x u ∧ lazyStep W x u ≤ 1 := by
  unfold lazyStep markovStep
  by_cases hDeg : deg W u = 0
  · simp only [hDeg, ↓reduceIte, mul_zero, add_zero]
    exact ⟨mul_nonneg (by norm_num) (hx u).1, by linarith [(hx u).2]⟩
  · simp only [hDeg, ↓reduceIte]
    have hDegPos : 0 < deg W u := lt_of_le_of_ne (degNonneg hNonneg u) (Ne.symm hDeg)
    have hM0 : 0 ≤ (∑ v : V, W u v * x v) / deg W u :=
      div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hNonneg u v) (hx v).1) hDegPos.le
    have hM1 : (∑ v : V, W u v * x v) / deg W u ≤ 1 := by
      refine (div_le_one hDegPos).mpr ?_
      unfold deg
      exact Finset.sum_le_sum fun v _ => by
        calc
          W u v * x v ≤ W u v * 1 := mul_le_mul_of_nonneg_left (hx v).2 (hNonneg u v)
          _ = W u v := mul_one _
    exact ⟨by linarith [(hx u).1], by linarith [(hx u).2]⟩

theorem lazyIterIndSetBoundsUnit {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) (t : ℕ) (u : V) :
    0 ≤ lazyIter W t (indSet B) u ∧ lazyIter W t (indSet B) u ≤ 1 := by
  induction t generalizing u with
  | zero =>
    unfold lazyIter indSet
    split_ifs <;> norm_num
  | succ k ih =>
    exact lazyStepBoundsUnit hNonneg ih u

/-- Positive slow trapping: `obsB W B (lazyIter W t (indSet B))` drops by at most
`(t : ℝ) * (conductance W B / 2)`. -/
theorem lazyIterIndSetObsBLower {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVolB : 0 < vol W B) (t : ℕ) :
    1 - (t : ℝ) * (conductance W B / 2) ≤ obsB W B (lazyIter W t (indSet B)) := by
  induction t with
  | zero =>
    simp [lazyIter, obsBIndSetEqOne hVolB]
  | succ k ih =>
    have hUnit := lazyIterIndSetBoundsUnit hNonneg B k
    have hOsc : ∀ u v : V, |lazyIter W k (indSet B) v - lazyIter W k (indSet B) u| ≤ 1 := by
      intro u v
      have hu := hUnit u
      have hv := hUnit v
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hDrift := obsBMarkovStepDriftLe hSymm hNonneg B (lazyIter W k (indSet B))
      (le_refl (conductance W B)) (by norm_num) hOsc
    have hStepEq := obsBLazyStepSubObsB (W := W) B (lazyIter W k (indSet B))
    have hStepBound : |obsB W B (lazyIter W (k + 1) (indSet B)) -
        obsB W B (lazyIter W k (indSet B))| ≤ conductance W B / 2 := by
      change |obsB W B (lazyStep W (lazyIter W k (indSet B))) -
        obsB W B (lazyIter W k (indSet B))| ≤ conductance W B / 2
      rw [hStepEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have hLow : obsB W B (lazyIter W k (indSet B)) - conductance W B / 2 ≤
        obsB W B (lazyIter W (k + 1) (indSet B)) := by
      linarith [(abs_le.mp hStepBound).1]
    push_cast
    linarith

theorem markovStepConst {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hDegPos : ∀ u : V, 0 < deg W u) (c : ℝ) (u : V) :
    markovStep W (fun _ => c) u = c := by
  unfold markovStep
  have hNe : deg W u ≠ 0 := (hDegPos u).ne'
  simp only [hNe, ↓reduceIte]
  have hSum : ∑ v : V, W u v * c = deg W u * c := by
    unfold deg
    rw [Finset.sum_mul]
  rw [hSum]
  exact mul_div_cancel_left₀ c hNe

theorem lazyStepSubConst {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hDegPos : ∀ u : V, 0 < deg W u) (x : V → ℝ) (c : ℝ) (u : V) :
    lazyStep W (fun v => x v - c) u = lazyStep W x u - c := by
  unfold lazyStep markovStep
  have hNe : deg W u ≠ 0 := (hDegPos u).ne'
  simp only [hNe, ↓reduceIte]
  have hSub : ∑ v : V, W u v * (x v - c) = (∑ v : V, W u v * x v) - deg W u * c := by
    have hTerm : ∀ v : V, W u v * (x v - c) = W u v * x v - W u v * c := fun v => by ring
    simp_rw [hTerm, Finset.sum_sub_distrib]
    unfold deg
    rw [Finset.sum_mul]
  rw [hSub, sub_div, mul_div_cancel_left₀ c hNe]
  ring

theorem lazyIterSubConst {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hDegPos : ∀ u : V, 0 < deg W u) (x : V → ℝ) (c : ℝ) (t : ℕ) (u : V) :
    lazyIter W t (fun v => x v - c) u = lazyIter W t x u - c := by
  induction t generalizing u with
  | zero => rfl
  | succ k ih =>
    have hEq : lazyIter W k (fun v => x v - c) = fun v => lazyIter W k x v - c := funext ih
    change lazyStep W (lazyIter W k (fun v => x v - c)) u =
      lazyStep W (lazyIter W k x) u - c
    rw [hEq]
    exact lazyStepSubConst hDegPos (lazyIter W k x) c u

theorem obsBSubConst {V : Type*} [Fintype V] {W : V → V → ℝ}
    {B : Finset V} (hVolB : 0 < vol W B) (x : V → ℝ) (c : ℝ) :
    obsB W B (fun u => x u - c) = obsB W B x - c := by
  unfold obsB
  have hSub : ∑ u ∈ B, deg W u * (x u - c) = (∑ u ∈ B, deg W u * x u) - vol W B * c := by
    have hTerm : ∀ u : V, deg W u * (x u - c) = deg W u * x u - deg W u * c := fun u => by ring
    simp_rw [hTerm, Finset.sum_sub_distrib]
    unfold vol
    rw [Finset.sum_mul]
  rw [hSub, sub_div, mul_div_cancel_left₀ c hVolB.ne']

theorem volMulObsBSqLeVolNormSq {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) (y : V → ℝ) :
    vol W B * (obsB W B y) ^ 2 ≤ volNormSq W y := by
  by_cases hVol0 : vol W B = 0
  · rw [hVol0, zero_mul]
    exact volNormSqNonneg hNonneg y
  · have hVolPos : 0 < vol W B := lt_of_le_of_ne (volNonneg hNonneg B) (Ne.symm hVol0)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq B
      (fun u => Real.sqrt (deg W u)) (fun u => Real.sqrt (deg W u) * y u)
    have hLHS : ∑ u ∈ B, Real.sqrt (deg W u) * (Real.sqrt (deg W u) * y u) =
        ∑ u ∈ B, deg W u * y u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      calc
        Real.sqrt (deg W u) * (Real.sqrt (deg W u) * y u)
            = (Real.sqrt (deg W u) * Real.sqrt (deg W u)) * y u := by ring
        _ = deg W u * y u := by rw [Real.mul_self_sqrt (degNonneg hNonneg u)]
    have hR1 : ∑ u ∈ B, (Real.sqrt (deg W u)) ^ 2 = vol W B := by
      unfold vol
      refine Finset.sum_congr rfl fun u _ => Real.sq_sqrt (degNonneg hNonneg u)
    have hR2 : ∑ u ∈ B, (Real.sqrt (deg W u) * y u) ^ 2 = ∑ u ∈ B, deg W u * (y u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_pow, Real.sq_sqrt (degNonneg hNonneg u)]
    rw [hLHS, hR1, hR2] at hCS
    have hBLe : ∑ u ∈ B, deg W u * (y u) ^ 2 ≤ volNormSq W y := by
      unfold volNormSq
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        fun u _ _ => mul_nonneg (degNonneg hNonneg u) (sq_nonneg _)
    unfold obsB
    rw [div_pow]
    have hMul : vol W B * ((∑ u ∈ B, deg W u * y u) ^ 2 / (vol W B) ^ 2) =
        (∑ u ∈ B, deg W u * y u) ^ 2 / vol W B := by
      field_simp [hVol0]
    rw [hMul, div_le_iff₀ hVolPos]
    linarith [mul_le_mul_of_nonneg_left hBLe hVolPos.le]

/-- Multi-step centered `L²` variance trapping when `conductance W B` is tiny. -/
theorem lazyIterCenteredTrappingVolNormSq {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (hDegPos : ∀ u : V, 0 < deg W u)
    {B : Finset V} (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) (t : ℕ)
    (hTime : (t : ℝ) * conductance W B ≤ vol W Bᶜ / vol W Finset.univ) :
    let c := vol W B / vol W Finset.univ
    let f₀ : V → ℝ := fun u => indSet B u - c
    (∑ u : V, deg W u * f₀ u = 0) ∧
      vol W B * (vol W Bᶜ / (2 * vol W Finset.univ)) ^ 2 ≤ volNormSq W (lazyIter W t f₀) := by
  intro c f₀
  have hTotPos : 0 < vol W Finset.univ := by linarith [volAddCompl W B]
  have hOrth : ∑ u : V, deg W u * f₀ u = 0 := by
    have hTerm : ∀ u : V, deg W u * f₀ u = deg W u * indSet B u - deg W u * c :=
      fun u => by dsimp [f₀]; ring
    simp_rw [hTerm, Finset.sum_sub_distrib]
    have h1 : ∑ u : V, deg W u * indSet B u = vol W B := by
      rw [← Finset.sum_add_sum_compl B]
      have hA : ∑ u ∈ B, deg W u * indSet B u = vol W B := by
        unfold vol
        exact Finset.sum_congr rfl fun u hu => by simp [indSet, hu]
      have hB : ∑ u ∈ Bᶜ, deg W u * indSet B u = 0 :=
        Finset.sum_eq_zero fun u hu => by
          have huNot : u ∉ B := Finset.mem_compl.mp hu
          simp [indSet, huNot]
      rw [hA, hB, add_zero]
    have h2 : ∑ u : V, deg W u * c = vol W Finset.univ * c := by
      unfold vol
      rw [Finset.sum_mul]
    rw [h1, h2]
    dsimp [c]
    field_simp [hTotPos.ne']
    ring
  have hObsLow : vol W Bᶜ / (2 * vol W Finset.univ) ≤ obsB W B (lazyIter W t f₀) := by
    have hIterEq : lazyIter W t f₀ = fun u => lazyIter W t (indSet B) u - c :=
      funext (lazyIterSubConst hDegPos (indSet B) c t)
    rw [hIterEq, obsBSubConst hVolB]
    have hIndLow := lazyIterIndSetObsBLower hSymm hNonneg hVolB t
    have hOneMinus : 1 - c = vol W Bᶜ / vol W Finset.univ := by
      dsimp [c]
      have hAdd := volAddCompl W B
      field_simp [hTotPos.ne']; linarith
    have hDiv2 : vol W Bᶜ / (2 * vol W Finset.univ) = (vol W Bᶜ / vol W Finset.univ) / 2 := by ring
    have hHalf : (t : ℝ) * (conductance W B / 2) ≤ vol W Bᶜ / (2 * vol W Finset.univ) := by
      have hEq1 : (t : ℝ) * (conductance W B / 2) = ((t : ℝ) * conductance W B) / 2 := by ring
      linarith [hTime, hDiv2, hEq1]
    linarith
  have hObsNonneg : 0 ≤ vol W Bᶜ / (2 * vol W Finset.univ) :=
    div_nonneg hVolC.le (by linarith)
  have hSqLe : (vol W Bᶜ / (2 * vol W Finset.univ)) ^ 2 ≤ (obsB W B (lazyIter W t f₀)) ^ 2 :=
    pow_le_pow_left₀ hObsNonneg hObsLow 2
  have hVar := volMulObsBSqLeVolNormSq hNonneg B (lazyIter W t f₀)
  refine ⟨hOrth, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left hSqLe hVolB.le) hVar

/-- Uniform Cheeger expansion on `V`: every proper nonempty subset `B` obeys `φ₀ ≤ conductance W B`. -/
def IsExpander {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (φ₀ : ℝ) : Prop :=
  ∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty → φ₀ ≤ conductance W B

theorem isExpanderPermute {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (φ₀ : ℝ) (hExp : IsExpander W φ₀) :
    IsExpander (permuteKernel π W) φ₀ := by
  intro B' hB' hC'
  let B : Finset V := B'.map π.symm.toEmbedding
  have hB : B.Nonempty := by
    obtain ⟨y, hy⟩ := hB'
    exact ⟨π.symm y, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
  have hC : Bᶜ.Nonempty := by
    obtain ⟨y, hy⟩ := hC'
    refine ⟨π.symm y, Finset.mem_compl.mpr ?_⟩
    intro hMem
    rw [Finset.mem_map] at hMem
    obtain ⟨z, hz, hzEq⟩ := hMem
    have hEq : z = y := π.symm.injective hzEq
    exact (Finset.mem_compl.mp hy) (hEq ▸ hz)
  have hMapBack : B.map π.toEmbedding = B' := by
    ext y
    simp only [B, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨π.symm y, ⟨y, hy, rfl⟩, by simp⟩
  have hInv := conductancePermuteInvariant π W B
  rw [hMapBack] at hInv
  rw [hInv]
  exact hExp B hB hC

theorem cheegerConstantGeOfIsExpander {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {φ₀ : ℝ} (hNe : (validCuts V W).Nonempty) (hExp : IsExpander W φ₀) :
    φ₀ ≤ cheegerConstant W := by
  refine leCheegerConstant hNe fun B hB => ?_
  simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  have hBNe : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with rfl | hPos
    · unfold vol at hB
      simp at hB
    · exact hPos
  have hCNe : Bᶜ.Nonempty := by
    rcases Bᶜ.eq_empty_or_nonempty with hEmp | hPos
    · have hVolZero : vol W Bᶜ = 0 := by
        rw [hEmp]
        unfold vol
        simp
      linarith [hB.1, hB.2]
    · exact hPos
  exact hExp B hBNe hCNe

/-- Expander dispersion wall: no proper nonempty subset has conductance `< φ₀`. -/
theorem expanderNoLowConductanceCut {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {φ₀ : ℝ} (hExp : IsExpander W φ₀)
    (B : Finset V) (hB : B.Nonempty) (hC : Bᶜ.Nonempty) :
    ¬ conductance W B < φ₀ :=
  not_lt.mpr (hExp B hB hC)

/-- Expander no-low-leakage wall: every proper nonempty cut suffers leakage and Rayleigh quotient `≥ φ₀`. -/
theorem expanderNoLowLeakageBoundary {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {φ₀ : ℝ} (hExp : IsExpander W φ₀)
    (B : Finset V) (hB : B.Nonempty) (hC : Bᶜ.Nonempty) (hVol : 0 < vol W B) :
    φ₀ ≤ 1 - obsB W B (markovStep W (indSet B)) ∧
      φ₀ ≤ rayleighQuotient W (indSet B) := by
  have hCut : φ₀ ≤ conductance W B := hExp B hB hC
  rw [indSetLeakageEqConductance hSymm hNonneg hVol, rayleighQuotientIndSet hSymm B]
  exact ⟨hCut, hCut⟩

theorem expanderCenteredRayleighLowerBound {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u)
    {φ₀ : ℝ} (hExp : IsExpander W φ₀)
    (B : Finset V) (hB : B.Nonempty) (hC : Bᶜ.Nonempty)
    (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) :
    2 * φ₀ ≤ rayleighQuotient W (centeredMode W B) := by
  rw [(centeredModeRayleighEq hSymm hVolB hVolC).2]
  have h1 : φ₀ ≤ conductance W B := hExp B hB hC
  have h2 : φ₀ ≤ conductance W Bᶜ := hExp Bᶜ hC (by simpa using hB)
  linarith

theorem expanderSpectralGapLowerBound {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {φ₀ : ℝ} (hφ₀ : 0 ≤ φ₀) (hNe : (validCuts V W).Nonempty) (hExp : IsExpander W φ₀) :
    (1 / 2 : ℝ) * φ₀ ^ 2 ≤ spectralGap W := by
  have hC : φ₀ ≤ cheegerConstant W := cheegerConstantGeOfIsExpander hNe hExp
  have hTwo := (twoSidedDiscreteCheeger hSymm hNonneg hNe).1
  have hSq : φ₀ ^ 2 ≤ cheegerConstant W ^ 2 := pow_le_pow_left₀ hφ₀ hC 2
  linarith

/-- Mean coupling weight across all pairs `(u, v) : V × V`. -/
noncomputable def meanWeight {V : Type*} [Fintype V] (W : V → V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, W u v) / ((Fintype.card V : ℝ) ^ 2)

/-- Symmetric thermal homogenization step mixing `W` toward its conserved `meanWeight W`. -/
noncomputable def thermalHomogenizeStep {V : Type*} [Fintype V] (θ : ℝ)
    (W : V → V → ℝ) (u v : V) : ℝ :=
  (1 - θ) * W u v + θ * meanWeight W

/-- `t`-step iteration of `thermalHomogenizeStep θ`. -/
noncomputable def thermalHomogenizeIter {V : Type*} [Fintype V] (θ : ℝ)
    (W₀ : V → V → ℝ) : ℕ → (V → V → ℝ)
  | 0 => W₀
  | t + 1 => thermalHomogenizeStep θ (thermalHomogenizeIter θ W₀ t)

theorem meanWeightNonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) :
    0 ≤ meanWeight W :=
  div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hNonneg u v)
    (sq_nonneg _)

theorem meanWeightPermute {V : Type*} [Fintype V] (π : Equiv.Perm V) (W : V → V → ℝ) :
    meanWeight (permuteKernel π W) = meanWeight W := by
  unfold meanWeight permuteKernel
  congr 1
  refine Fintype.sum_equiv π.symm _ _ fun u => ?_
  exact Fintype.sum_equiv π.symm _ _ fun v => rfl

theorem thermalHomogenizeStepPermute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (θ : ℝ) (W : V → V → ℝ) :
    permuteKernel π (thermalHomogenizeStep θ W) =
      thermalHomogenizeStep θ (permuteKernel π W) := by
  funext u v
  change (1 - θ) * W (π.symm u) (π.symm v) + θ * meanWeight W =
    (1 - θ) * W (π.symm u) (π.symm v) + θ * meanWeight (permuteKernel π W)
  rw [meanWeightPermute]

theorem meanWeightThermalHomogenizeStep {V : Type*} [Fintype V] [Nonempty V]
    (θ : ℝ) (W : V → V → ℝ) :
    meanWeight (thermalHomogenizeStep θ W) = meanWeight W := by
  have hCardPos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hCardSqNe : ((Fintype.card V : ℝ) ^ 2) ≠ 0 := (pow_pos hCardPos 2).ne'
  unfold thermalHomogenizeStep meanWeight
  have hSum :
      ∑ u : V, ∑ v : V, ((1 - θ) * W u v + θ * ((∑ a : V, ∑ b : V, W a b) / (Fintype.card V : ℝ) ^ 2)) =
        (1 - θ) * (∑ u : V, ∑ v : V, W u v) +
          θ * (∑ u : V, ∑ v : V, W u v) := by
    have hDist : ∀ u : V,
        ∑ v : V, ((1 - θ) * W u v + θ * ((∑ a : V, ∑ b : V, W a b) / (Fintype.card V : ℝ) ^ 2)) =
          (1 - θ) * (∑ v : V, W u v) +
            (Fintype.card V : ℝ) * (θ * ((∑ a : V, ∑ b : V, W a b) / (Fintype.card V : ℝ) ^ 2)) := by
      intro u
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hDist, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hCardPos.ne']
  rw [hSum]
  field_simp [hCardSqNe]
  ring

theorem thermalHomogenizeIterClosedForm {V : Type*} [Fintype V] [Nonempty V]
    (θ : ℝ) (W₀ : V → V → ℝ) (t : ℕ) (u v : V) :
    thermalHomogenizeIter θ W₀ t u v =
      (1 - θ) ^ t * W₀ u v + (1 - (1 - θ) ^ t) * meanWeight W₀ := by
  induction t with
  | zero =>
    unfold thermalHomogenizeIter
    ring
  | succ k ih =>
    have hMean : meanWeight (thermalHomogenizeIter θ W₀ k) = meanWeight W₀ := by
      clear ih u v
      induction k with
      | zero => rfl
      | succ m ihm =>
        unfold thermalHomogenizeIter
        rw [meanWeightThermalHomogenizeStep, ihm]
    unfold thermalHomogenizeIter thermalHomogenizeStep
    rw [ih, hMean]
    ring

theorem thermalHomogenizeIterSymm {V : Type*} [Fintype V] [Nonempty V]
    (θ : ℝ) {W₀ : V → V → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (t : ℕ) :
    ∀ u v, thermalHomogenizeIter θ W₀ t u v = thermalHomogenizeIter θ W₀ t v u := by
  intro u v
  rw [thermalHomogenizeIterClosedForm, thermalHomogenizeIterClosedForm, hSymm u v]

theorem thermalHomogenizeIterNonneg {V : Type*} [Fintype V] [Nonempty V]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {W₀ : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W₀ u v) (t : ℕ) :
    ∀ u v, 0 ≤ thermalHomogenizeIter θ W₀ t u v := by
  intro u v
  rw [thermalHomogenizeIterClosedForm]
  have hPow0 : 0 ≤ (1 - θ) ^ t := pow_nonneg (by linarith) t
  have hPow1 : (1 - θ) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact add_nonneg (mul_nonneg hPow0 (hNonneg u v))
    (mul_nonneg (by linarith) (meanWeightNonneg hNonneg))

theorem thermalHomogenizeAsymmetryTendstoZero {V : Type*} [Fintype V] [Nonempty V]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (W₀ : V → V → ℝ) (u v : V) :
    Filter.Tendsto (fun t => |thermalHomogenizeIter θ W₀ t u v - meanWeight W₀|)
      Filter.atTop (nhds 0) := by
  have hEq : ∀ t : ℕ, |thermalHomogenizeIter θ W₀ t u v - meanWeight W₀| =
      (1 - θ) ^ t * |W₀ u v - meanWeight W₀| := by
    intro t
    rw [thermalHomogenizeIterClosedForm]
    have hSub : (1 - θ) ^ t * W₀ u v + (1 - (1 - θ) ^ t) * meanWeight W₀ - meanWeight W₀ =
        (1 - θ) ^ t * (W₀ u v - meanWeight W₀) := by ring
    rw [hSub, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) t)]
  have hLim : Filter.Tendsto (fun t : ℕ => (1 - θ) ^ t * |W₀ u v - meanWeight W₀|)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
        |W₀ u v - meanWeight W₀|
  exact hLim.congr fun t => (hEq t).symm

/-- Symmetric thermal homogenization wall: for any `0 < θ ≤ 1` and non-negative kernel `W₀` with
`0 < meanWeight W₀`, `thermalHomogenizeIter θ W₀ t` enters `IsExpander _ (1 / (4 * card V))` in
finite time, erasing every `< 1 / (4 * card V)` spectral boundary anywhere in `V`. -/
theorem thermalHomogenizeDestroysBlanketWall {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {W₀ : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W₀ u v) (hMeanPos : 0 < meanWeight W₀) :
    ∃ T : ℕ, ∀ t ≥ T,
      IsExpander (thermalHomogenizeIter θ W₀ t) (1 / (4 * (Fintype.card V : ℝ))) ∧
        (∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty →
          ¬ conductance (thermalHomogenizeIter θ W₀ t) B < 1 / (4 * (Fintype.card V : ℝ))) := by
  let M : ℝ := (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
    fun p => |W₀ p.1 p.2 - meanWeight W₀|
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hMNonneg : 0 ≤ M :=
    le_trans (abs_nonneg _) (Finset.le_sup'
      (fun p : V × V => |W₀ p.1 p.2 - meanWeight W₀|) (Finset.mem_univ (u₀, u₀)))
  have hLim : Filter.Tendsto (fun t : ℕ => (1 - θ) ^ t * M) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const M
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hLim (meanWeight W₀ / 2) (by linarith)
  refine ⟨T, fun t ht => ?_⟩
  have hClose : (1 - θ) ^ t * M < meanWeight W₀ / 2 := by
    have hDist := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) t) hMNonneg)]
      at hDist
    exact hDist
  have hBounds : ∀ u v : V,
      meanWeight W₀ / 2 ≤ thermalHomogenizeIter θ W₀ t u v ∧
        thermalHomogenizeIter θ W₀ t u v ≤ 2 * meanWeight W₀ := by
    intro u v
    have hDiff : |thermalHomogenizeIter θ W₀ t u v - meanWeight W₀| ≤ (1 - θ) ^ t * M := by
      rw [thermalHomogenizeIterClosedForm]
      have hSub : (1 - θ) ^ t * W₀ u v + (1 - (1 - θ) ^ t) * meanWeight W₀ - meanWeight W₀ =
          (1 - θ) ^ t * (W₀ u v - meanWeight W₀) := by ring
      rw [hSub, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) t)]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun p : V × V => |W₀ p.1 p.2 - meanWeight W₀|) (Finset.mem_univ (u, v)))
        (pow_nonneg (by linarith) t)
    have hAbs : |thermalHomogenizeIter θ W₀ t u v - meanWeight W₀| < meanWeight W₀ / 2 :=
      lt_of_le_of_lt hDiff hClose
    have hLR := abs_lt.mp hAbs
    exact ⟨by linarith, by linarith⟩
  have hExp : IsExpander (thermalHomogenizeIter θ W₀ t) (1 / (4 * (Fintype.card V : ℝ))) := by
    intro B hB hC
    have hCutLow : (meanWeight W₀ / 2) * (B.card : ℝ) * (Bᶜ.card : ℝ) ≤
        cutFlux (thermalHomogenizeIter θ W₀ t) B := by
      unfold cutFlux
      calc
        (meanWeight W₀ / 2) * (B.card : ℝ) * (Bᶜ.card : ℝ)
            = ∑ _u ∈ B, ∑ _v ∈ Bᶜ, (meanWeight W₀ / 2) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              ring
        _ ≤ ∑ u ∈ B, ∑ v ∈ Bᶜ, thermalHomogenizeIter θ W₀ t u v :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hBounds u v).1
    have hVolUp : vol (thermalHomogenizeIter θ W₀ t) B ≤
        (2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ) := by
      unfold vol deg
      calc
        ∑ u ∈ B, ∑ v : V, thermalHomogenizeIter θ W₀ t u v
            ≤ ∑ _u ∈ B, ∑ _v : V, (2 * meanWeight W₀) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hBounds u v).2
        _ = (2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
              ring
    have hVolPos : 0 < vol (thermalHomogenizeIter θ W₀ t) B := by
      unfold vol deg
      obtain ⟨u₀, hu₀⟩ := hB
      have hDegPos : 0 < ∑ v : V, thermalHomogenizeIter θ W₀ t u₀ v := by
        have hSingle : meanWeight W₀ / 2 ≤
            ∑ v : V, thermalHomogenizeIter θ W₀ t u₀ v :=
          le_trans (hBounds u₀ u₀).1
            (Finset.single_le_sum (fun v _ =>
              thermalHomogenizeIterNonneg hθ0.le hθ1 hNonneg t u₀ v) (Finset.mem_univ u₀))
        linarith
      have hSub : ∑ v : V, thermalHomogenizeIter θ W₀ t u₀ v ≤
          ∑ u ∈ B, ∑ v : V, thermalHomogenizeIter θ W₀ t u v :=
        Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ =>
          thermalHomogenizeIterNonneg hθ0.le hθ1 hNonneg t u v) hu₀
      linarith
    have hBPos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hCGe : (1 : ℝ) ≤ (Bᶜ.card : ℝ) := Nat.one_le_cast.mpr hC.card_pos
    have hCardPos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hVolUpPos : 0 < (2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ) :=
      mul_pos (mul_pos (by linarith) hBPos) hCardPos
    unfold conductance
    have hStep1 :
        ((meanWeight W₀ / 2) * (B.card : ℝ) * (Bᶜ.card : ℝ)) /
            ((2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ)) ≤
          cutFlux (thermalHomogenizeIter θ W₀ t) B /
            ((2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ)) :=
      div_le_div_of_nonneg_right hCutLow hVolUpPos.le
    have hStep2 :
        cutFlux (thermalHomogenizeIter θ W₀ t) B /
            ((2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ)) ≤
          cutFlux (thermalHomogenizeIter θ W₀ t) B / vol (thermalHomogenizeIter θ W₀ t) B :=
      div_le_div_of_nonneg_left
        (cutFluxNonneg (thermalHomogenizeIterNonneg hθ0.le hθ1 hNonneg t) B)
        hVolPos hVolUp
    have hSimp :
        ((meanWeight W₀ / 2) * (B.card : ℝ) * (Bᶜ.card : ℝ)) /
            ((2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ)) =
          (Bᶜ.card : ℝ) / (4 * (Fintype.card V : ℝ)) := by
      field_simp [hMeanPos.ne', hBPos.ne', hCardPos.ne']
      ring
    have hLow : 1 / (4 * (Fintype.card V : ℝ)) ≤ (Bᶜ.card : ℝ) / (4 * (Fintype.card V : ℝ)) :=
      div_le_div_of_nonneg_right hCGe (by linarith)
    linarith
  exact ⟨hExp, fun B hB hC => expanderNoLowConductanceCut hExp B hB hC⟩

end LazyMarkovAndWalls

/-! ## Section 5: Block-Free Permutation-Equivariant Local Hebbian Plasticity -/

section EquivariantHebbianPlasticity

/-- Block-free, coordinate-free local Hebbian kernel update driven solely by edge weight `W u v`
and pairwise endpoint activity mismatch `(act u - act v) ^ 2`. No preset partition `B` enters. -/
noncomputable def equivariantHebbianStep {V : Type*} (κ γ : ℝ)
    (W : V → V → ℝ) (act : V → ℝ) (u v : V) : ℝ :=
  (κ / (1 + γ * (act u - act v) ^ 2)) * W u v

/-- Time-indexed flow of `equivariantHebbianStep` along an upstream activity stream `actSeq`. -/
noncomputable def equivariantHebbianFlow {V : Type*} (κ γ : ℝ)
    (W₀ : V → V → ℝ) (actSeq : ℕ → V → ℝ) : ℕ → (V → V → ℝ)
  | 0 => W₀
  | t + 1 => equivariantHebbianStep κ γ (equivariantHebbianFlow κ γ W₀ actSeq t) (actSeq t)

/-- Stationary-activity specialization of `equivariantHebbianFlow`. -/
noncomputable def equivariantHebbianIter {V : Type*} (κ γ : ℝ)
    (W₀ : V → V → ℝ) (act : V → ℝ) (t : ℕ) : V → V → ℝ :=
  equivariantHebbianFlow κ γ W₀ (fun _ => act) t

theorem equivariantHebbianStepSymm {V : Type*} (κ γ : ℝ)
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (act : V → ℝ) :
    ∀ u v, equivariantHebbianStep κ γ W act u v = equivariantHebbianStep κ γ W act v u := by
  intro u v
  unfold equivariantHebbianStep
  have hSq : (act u - act v) ^ 2 = (act v - act u) ^ 2 := by ring
  rw [hSq, hSymm u v]

theorem equivariantHebbianStepNonneg {V : Type*} {κ γ : ℝ}
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) {W : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W u v) (act : V → ℝ) :
    ∀ u v, 0 ≤ equivariantHebbianStep κ γ W act u v := by
  intro u v
  unfold equivariantHebbianStep
  have hDen : 0 < 1 + γ * (act u - act v) ^ 2 := by
    have hProd : 0 ≤ γ * (act u - act v) ^ 2 := mul_nonneg hγ (sq_nonneg _)
    linarith
  exact mul_nonneg (div_nonneg hκ hDen.le) (hNonneg u v)

/-- Exact `Equiv.Perm V`-equivariance of `equivariantHebbianStep` for every vertex permutation `π`. -/
theorem equivariantHebbianStepPermute {V : Type*} (π : Equiv.Perm V)
    (κ γ : ℝ) (W : V → V → ℝ) (act : V → ℝ) :
    permuteKernel π (equivariantHebbianStep κ γ W act) =
      equivariantHebbianStep κ γ (permuteKernel π W) (act ∘ π.symm) := by
  funext u v
  rfl

/-- Exact `Equiv.Perm V`-equivariance of `equivariantHebbianFlow` at every time step `t`. -/
theorem equivariantHebbianFlowPermute {V : Type*} (π : Equiv.Perm V)
    (κ γ : ℝ) (W₀ : V → V → ℝ) (actSeq : ℕ → V → ℝ) (t : ℕ) :
    permuteKernel π (equivariantHebbianFlow κ γ W₀ actSeq t) =
      equivariantHebbianFlow κ γ (permuteKernel π W₀) (fun s => actSeq s ∘ π.symm) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    unfold equivariantHebbianFlow
    rw [equivariantHebbianStepPermute, ih]

theorem equivariantHebbianStepShiftInvariant {V : Type*} (κ γ c : ℝ)
    (W : V → V → ℝ) (act : V → ℝ) :
    equivariantHebbianStep κ γ W (fun u => act u + c) = equivariantHebbianStep κ γ W act := by
  funext u v
  unfold equivariantHebbianStep
  have hDiff : (act u + c) - (act v + c) = act u - act v := by ring
  rw [hDiff]

theorem equivariantHebbianFlowSymm {V : Type*} (κ γ : ℝ)
    {W₀ : V → V → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (actSeq : ℕ → V → ℝ) (t : ℕ) :
    ∀ u v, equivariantHebbianFlow κ γ W₀ actSeq t u v =
      equivariantHebbianFlow κ γ W₀ actSeq t v u := by
  induction t with
  | zero => exact hSymm
  | succ k ih => exact equivariantHebbianStepSymm κ γ ih (actSeq k)

theorem equivariantHebbianFlowNonneg {V : Type*} {κ γ : ℝ}
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    (actSeq : ℕ → V → ℝ) (t : ℕ) :
    ∀ u v, 0 ≤ equivariantHebbianFlow κ γ W₀ actSeq t u v := by
  induction t with
  | zero => exact hNonneg
  | succ k ih => exact equivariantHebbianStepNonneg hκ hγ ih (actSeq k)

theorem equivariantHebbianIterClosedForm {V : Type*} (κ γ : ℝ)
    (W₀ : V → V → ℝ) (act : V → ℝ) (t : ℕ) (u v : V) :
    equivariantHebbianIter κ γ W₀ act t u v =
      (κ / (1 + γ * (act u - act v) ^ 2)) ^ t * W₀ u v := by
  induction t with
  | zero =>
    unfold equivariantHebbianIter equivariantHebbianFlow
    ring
  | succ k ih =>
    change equivariantHebbianStep κ γ (equivariantHebbianIter κ γ W₀ act k) act u v = _
    unfold equivariantHebbianStep
    rw [ih]
    ring

theorem equivariantHebbianFlowConstClosedForm {V : Type*} (κ γ : ℝ)
    (W₀ : V → V → ℝ) {actSeq : ℕ → V → ℝ}
    (hConst : ∀ s u v, actSeq s u = actSeq s v) (t : ℕ) (u v : V) :
    equivariantHebbianFlow κ γ W₀ actSeq t u v = κ ^ t * W₀ u v := by
  induction t with
  | zero =>
    unfold equivariantHebbianFlow
    ring
  | succ k ih =>
    unfold equivariantHebbianFlow equivariantHebbianStep
    rw [ih, hConst k u v]
    ring

/-- Negative necessity (Curie principle): under constant (unbroken) activity, the equivariant
Hebbian flow strictly preserves global `Equiv.Perm V`-invariance for all `t`. -/
theorem equivariantHebbianFlowConstPreservesPermSymm {V : Type*} (κ γ : ℝ)
    {W₀ : V → V → ℝ} (hPermSymm : ∀ π : Equiv.Perm V, permuteKernel π W₀ = W₀)
    {actSeq : ℕ → V → ℝ} (hConst : ∀ s u v, actSeq s u = actSeq s v) (t : ℕ) :
    ∀ π : Equiv.Perm V,
      permuteKernel π (equivariantHebbianFlow κ γ W₀ actSeq t) =
        equivariantHebbianFlow κ γ W₀ actSeq t := by
  intro π
  rw [equivariantHebbianFlowPermute, hPermSymm π]
  have hActEq : (fun s => actSeq s ∘ π.symm) = actSeq := by
    funext s u
    exact hConst s (π.symm u) u
  rw [hActEq]

/-- Under constant activity (`0 < κ`), the equivariant Hebbian flow preserves every subset
conductance identically: no spectral blanket can condense without broken activity symmetry. -/
theorem equivariantHebbianFlowConstPreservesConductance {V : Type*} [Fintype V] [DecidableEq V]
    {κ γ : ℝ} (hκ : 0 < κ) (W₀ : V → V → ℝ) {actSeq : ℕ → V → ℝ}
    (hConst : ∀ s u v, actSeq s u = actSeq s v) (t : ℕ) (B : Finset V) :
    conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B = conductance W₀ B := by
  have hScale : equivariantHebbianFlow κ γ W₀ actSeq t = fun u v => κ ^ t * W₀ u v := by
    funext u v
    exact equivariantHebbianFlowConstClosedForm κ γ W₀ hConst t u v
  rw [hScale]
  exact conductanceScaleInvariant (pow_pos hκ t).ne' W₀ B

/-- Under constant activity (`0 < κ`), any `φ₀`-expander remains a `φ₀`-expander forever. -/
theorem equivariantHebbianFlowConstPreservesExpander {V : Type*} [Fintype V] [DecidableEq V]
    {κ γ φ₀ : ℝ} (hκ : 0 < κ) {W₀ : V → V → ℝ} (hExp : IsExpander W₀ φ₀)
    {actSeq : ℕ → V → ℝ} (hConst : ∀ s u v, actSeq s u = actSeq s v) (t : ℕ) :
    IsExpander (equivariantHebbianFlow κ γ W₀ actSeq t) φ₀ := by
  intro B hB hC
  rw [equivariantHebbianFlowConstPreservesConductance hκ W₀ hConst t B]
  exact hExp B hB hC

/-- Pointwise upper bound on `equivariantHebbianFlow`: since every local Hebbian attenuation
factor is at most `κ`, weights grow by at most `κ ^ T`. -/
theorem equivariantHebbianFlowUpper {V : Type*} {κ γH : ℝ}
    (hκ : 0 ≤ κ) (hγH : 0 ≤ γH) {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    (actSeq : ℕ → V → ℝ) (T : ℕ) (u v : V) :
    equivariantHebbianFlow κ γH W₀ actSeq T u v ≤ κ ^ T * W₀ u v := by
  induction T with
  | zero =>
    unfold equivariantHebbianFlow
    simp
  | succ k ih =>
    unfold equivariantHebbianFlow equivariantHebbianStep
    have hDenGe : 1 ≤ 1 + γH * (actSeq k u - actSeq k v) ^ 2 := by
      have hProd : 0 ≤ γH * (actSeq k u - actSeq k v) ^ 2 := mul_nonneg hγH (sq_nonneg _)
      linarith
    have hFacLe : κ / (1 + γH * (actSeq k u - actSeq k v) ^ 2) ≤ κ :=
      div_le_self hκ hDenGe
    have hPrevNonneg : 0 ≤ equivariantHebbianFlow κ γH W₀ actSeq k u v :=
      equivariantHebbianFlowNonneg hκ hγH hNonneg actSeq k u v
    calc
      (κ / (1 + γH * (actSeq k u - actSeq k v) ^ 2)) *
          equivariantHebbianFlow κ γH W₀ actSeq k u v
          ≤ κ * equivariantHebbianFlow κ γH W₀ actSeq k u v :=
            mul_le_mul_of_nonneg_right hFacLe hPrevNonneg
      _ ≤ κ * (κ ^ k * W₀ u v) := mul_le_mul_of_nonneg_left ih hκ
      _ = κ ^ (k + 1) * W₀ u v := by rw [pow_succ']; ring

/-- Pointwise exponential lower bound on `equivariantHebbianFlow`: if the pairwise squared
activity spread at step `t` is bounded uniformly by `b t`, then every weight stays above
`κ ^ T * exp (-(γH * ∑ t < T, b t)) * W₀ u v`. -/
theorem equivariantHebbianFlowLowerExp {V : Type*} {κ γH : ℝ}
    (hκ : 0 < κ) (hγH : 0 ≤ γH) {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    (actSeq : ℕ → V → ℝ) (b : ℕ → ℝ)
    (hb : ∀ t u v, (actSeq t u - actSeq t v) ^ 2 ≤ b t) (T : ℕ) (u v : V) :
    κ ^ T * Real.exp (-(γH * ∑ t ∈ Finset.range T, b t)) * W₀ u v ≤
      equivariantHebbianFlow κ γH W₀ actSeq T u v := by
  induction T with
  | zero =>
    unfold equivariantHebbianFlow
    simp
  | succ k ih =>
    unfold equivariantHebbianFlow equivariantHebbianStep
    have hDenPos : 0 < 1 + γH * (actSeq k u - actSeq k v) ^ 2 := by
      have hP : 0 ≤ γH * (actSeq k u - actSeq k v) ^ 2 := mul_nonneg hγH (sq_nonneg _)
      linarith
    have hDenLeExp : 1 + γH * (actSeq k u - actSeq k v) ^ 2 ≤ Real.exp (γH * b k) := by
      have h1 : 1 + γH * (actSeq k u - actSeq k v) ^ 2 ≤ 1 + γH * b k := by
        linarith [mul_le_mul_of_nonneg_left (hb k u v) hγH]
      have h2 : 1 + γH * b k ≤ Real.exp (γH * b k) := by
        linarith [Real.add_one_le_exp (γH * b k)]
      exact le_trans h1 h2
    have hFacGe : κ * Real.exp (-(γH * b k)) ≤
        κ / (1 + γH * (actSeq k u - actSeq k v) ^ 2) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hκ.le hDenPos hDenLeExp
    have hPrevNonneg :
        0 ≤ κ ^ k * Real.exp (-(γH * ∑ t ∈ Finset.range k, b t)) * W₀ u v :=
      mul_nonneg (mul_nonneg (pow_nonneg hκ.le k) (Real.exp_pos _).le) (hNonneg u v)
    have hProd := mul_le_mul hFacGe ih hPrevNonneg
      (div_nonneg hκ.le hDenPos.le)
    have hLhsEq :
        κ ^ (k + 1) * Real.exp (-(γH * ∑ t ∈ Finset.range (k + 1), b t)) * W₀ u v =
        (κ * Real.exp (-(γH * b k))) *
          (κ ^ k * Real.exp (-(γH * ∑ t ∈ Finset.range k, b t)) * W₀ u v) := by
      rw [Finset.sum_range_succ, mul_add, neg_add, Real.exp_add, pow_succ']
      ring
    rw [hLhsEq]
    exact hProd

/-- **Geometrically decaying activity spread preserves a uniform expander floor forever:**
for any finite vertex type `V`, any non-negative initial expander `IsExpander W₀ φ₀` (`φ₀ > 0`),
and any activity stream `actSeq : ℕ → V → ℝ` whose pairwise squared spread decays as
`(actSeq t u - actSeq t v) ^ 2 ≤ (r ^ 2) ^ t * D` (`0 ≤ r < 1`, `0 ≤ D`), the cumulative
Hebbian attenuation across all steps `T : ℕ` is bounded by `exp (γH * D / (1 - r ^ 2))`.
Consequently, `equivariantHebbianFlow κ γH W₀ actSeq T` remains a strict `c * φ₀`-expander
for all `T`, with `c = exp (-(γH * D / (1 - r ^ 2))) > 0`, and never condenses a low-leakage
spectral blanket. Partition-free and index-map-free, suitable for direct reuse by
`WorldCoupledGenesisBridge` and other coupled dynamics. -/
theorem equivariantHebbianFlowDecayExpanderFloor {V : Type*} [Fintype V] [DecidableEq V]
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀) (hExp : IsExpander W₀ φ₀)
    {κ γH r D : ℝ} (hκ : 0 < κ) (hγH : 0 ≤ γH)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hD : 0 ≤ D)
    {actSeq : ℕ → V → ℝ}
    (hDecay : ∀ t u v, (actSeq t u - actSeq t v) ^ 2 ≤ (r ^ 2) ^ t * D) :
    let c := Real.exp (-(γH * D / (1 - r ^ 2)))
    0 < c ∧
    ∀ T : ℕ, IsExpander (equivariantHebbianFlow κ γH W₀ actSeq T) (c * φ₀) := by
  intro c
  have hr2Nonneg : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have h1mr2_pos : 0 < 1 - r ^ 2 := by linarith
  have hcPos : 0 < c := Real.exp_pos _
  refine ⟨hcPos, fun T S hS hSc => ?_⟩
  let b : ℕ → ℝ := fun t => (r ^ 2) ^ t * D
  have hGeomLe : ∑ t ∈ Finset.range T, b t ≤ D / (1 - r ^ 2) := by
    have hFactor : ∑ t ∈ Finset.range T, b t =
        (∑ t ∈ Finset.range T, (r ^ 2) ^ t) * D := by
      dsimp only [b]
      rw [Finset.sum_mul]
    rw [hFactor, geom_sum_eq (ne_of_lt hr2_lt1)]
    have hFrac : ((r ^ 2) ^ T - 1) / (r ^ 2 - 1) ≤ 1 / (1 - r ^ 2) := by
      have hRew : ((r ^ 2) ^ T - 1) / (r ^ 2 - 1) = (1 - (r ^ 2) ^ T) / (1 - r ^ 2) := by
        have hNe1 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr2_lt1)
        have hNe2 : 1 - r ^ 2 ≠ 0 := h1mr2_pos.ne'
        field_simp [hNe1, hNe2]
        ring
      rw [hRew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr2Nonneg T]) h1mr2_pos.le
    calc
      ((r ^ 2) ^ T - 1) / (r ^ 2 - 1) * D
          ≤ (1 / (1 - r ^ 2)) * D := mul_le_mul_of_nonneg_right hFrac hD
      _ = D / (1 - r ^ 2) := by ring
  have hcLeExp : c ≤ Real.exp (-(γH * ∑ t ∈ Finset.range T, b t)) := by
    apply Real.exp_le_exp.mpr
    have hMul : γH * ∑ t ∈ Finset.range T, b t ≤ γH * (D / (1 - r ^ 2)) :=
      mul_le_mul_of_nonneg_left hGeomLe hγH
    have hEq : γH * (D / (1 - r ^ 2)) = γH * D / (1 - r ^ 2) := by ring
    linarith
  have hPointLow : ∀ u v : V,
      c * κ ^ T * W₀ u v ≤ equivariantHebbianFlow κ γH W₀ actSeq T u v := by
    intro u v
    have hL := equivariantHebbianFlowLowerExp hκ hγH hNonneg actSeq b hDecay T u v
    have hM : c * κ ^ T * W₀ u v ≤
        κ ^ T * Real.exp (-(γH * ∑ t ∈ Finset.range T, b t)) * W₀ u v := by
      have h1 : c * κ ^ T ≤ κ ^ T * Real.exp (-(γH * ∑ t ∈ Finset.range T, b t)) := by
        rw [mul_comm (κ ^ T)]
        exact mul_le_mul_of_nonneg_right hcLeExp (pow_nonneg hκ.le T)
      exact mul_le_mul_of_nonneg_right h1 (hNonneg u v)
    exact le_trans hM hL
  have hPointUp : ∀ u v : V,
      equivariantHebbianFlow κ γH W₀ actSeq T u v ≤ κ ^ T * W₀ u v :=
    equivariantHebbianFlowUpper hκ.le hγH hNonneg actSeq T
  have hCutLow : c * κ ^ T * cutFlux W₀ S ≤
      cutFlux (equivariantHebbianFlow κ γH W₀ actSeq T) S := by
    unfold cutFlux
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hPointLow u v
  have hVolUp : vol (equivariantHebbianFlow κ γH W₀ actSeq T) S ≤ κ ^ T * vol W₀ S := by
    unfold vol deg
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hPointUp u v
  have hVolLow : c * κ ^ T * vol W₀ S ≤ vol (equivariantHebbianFlow κ γH W₀ actSeq T) S := by
    unfold vol deg
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hPointLow u v
  have hCond0 : φ₀ ≤ conductance W₀ S := hExp S hS hSc
  have hVol0Pos : 0 < vol W₀ S := by
    by_contra hLe
    have hNonnegVol : 0 ≤ vol W₀ S :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hNonneg u v
    have hZero : vol W₀ S = 0 := le_antisymm (not_lt.mp hLe) hNonnegVol
    unfold conductance at hCond0
    rw [hZero, div_zero] at hCond0
    linarith
  have hκTPos : 0 < κ ^ T := pow_pos hκ T
  have hVolTPos : 0 < vol (equivariantHebbianFlow κ γH W₀ actSeq T) S := by
    have hP : 0 < c * κ ^ T * vol W₀ S := mul_pos (mul_pos hcPos hκTPos) hVol0Pos
    linarith
  have hCutTNonneg : 0 ≤ cutFlux (equivariantHebbianFlow κ γH W₀ actSeq T) S :=
    cutFluxNonneg (equivariantHebbianFlowNonneg hκ.le hγH hNonneg actSeq T) S
  have hStep1 :
      (c * κ ^ T * cutFlux W₀ S) / (κ ^ T * vol W₀ S) ≤
        cutFlux (equivariantHebbianFlow κ γH W₀ actSeq T) S / (κ ^ T * vol W₀ S) :=
    div_le_div_of_nonneg_right hCutLow (mul_pos hκTPos hVol0Pos).le
  have hStep2 :
      cutFlux (equivariantHebbianFlow κ γH W₀ actSeq T) S / (κ ^ T * vol W₀ S) ≤
        cutFlux (equivariantHebbianFlow κ γH W₀ actSeq T) S /
          vol (equivariantHebbianFlow κ γH W₀ actSeq T) S :=
    div_le_div_of_nonneg_left hCutTNonneg hVolTPos hVolUp
  have hSimp : (c * κ ^ T * cutFlux W₀ S) / (κ ^ T * vol W₀ S) = c * conductance W₀ S := by
    unfold conductance
    field_simp [hκTPos.ne', hVol0Pos.ne']
  have hMulCond : c * φ₀ ≤ c * conductance W₀ S :=
    mul_le_mul_of_nonneg_left hCond0 hcPos.le
  unfold conductance
  linarith

/-- Cluster-separation predicate on an upstream activity profile `act : V → ℝ`:
within-cluster spread is at most `ε` on both `B` and `Bᶜ`, while cross-cluster separation is at
least `δ`. Note that `B` describes the geometry of `act` and is never passed to the updater. -/
def ActivityClusterSeparated {V : Type*} [Fintype V] [DecidableEq V]
    (act : V → ℝ) (B : Finset V) (ε δ : ℝ) : Prop :=
  (∀ u ∈ B, ∀ v ∈ B, |act u - act v| ≤ ε) ∧
  (∀ u ∈ Bᶜ, ∀ v ∈ Bᶜ, |act u - act v| ≤ ε) ∧
  (∀ u ∈ B, ∀ v ∈ Bᶜ, δ ≤ |act u - act v|)

theorem activityClusterSeparatedCompl {V : Type*} [Fintype V] [DecidableEq V]
    {act : V → ℝ} {B : Finset V} {ε δ : ℝ}
    (hSep : ActivityClusterSeparated act B ε δ) :
    ActivityClusterSeparated act Bᶜ ε δ := by
  refine ⟨hSep.2.1, ?_, ?_⟩
  · simpa using hSep.1
  · intro u hu v hv
    have hvB : v ∈ B := by simpa using hv
    have hDist := hSep.2.2 v hvB u hu
    rwa [abs_sub_comm] at hDist

theorem equivariantHebbianFlowIntraLower {V : Type*} [Fintype V] [DecidableEq V]
    {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ)
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} {actSeq : ℕ → V → ℝ}
    (hSep : ∀ s, ActivityClusterSeparated (actSeq s) B ε δ) (t : ℕ) :
    (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B ≤
      intraVol (equivariantHebbianFlow κ γ W₀ actSeq t) B := by
  have hPoint : ∀ u ∈ B, ∀ v ∈ B,
      (κ / (1 + γ * ε ^ 2)) ^ t * W₀ u v ≤ equivariantHebbianFlow κ γ W₀ actSeq t u v := by
    induction t with
    | zero =>
      intro u _ v _
      unfold equivariantHebbianFlow
      linarith
    | succ k ih =>
      intro u hu v hv
      unfold equivariantHebbianFlow equivariantHebbianStep
      have hAbsLe : |actSeq k u - actSeq k v| ≤ ε := (hSep k).1 u hu v hv
      have hSqLe : (actSeq k u - actSeq k v) ^ 2 ≤ ε ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hAbsLe 2
        simpa [sq_abs] using h
      have hDenPos : 0 < 1 + γ * (actSeq k u - actSeq k v) ^ 2 := by
        have hP : 0 ≤ γ * (actSeq k u - actSeq k v) ^ 2 := mul_nonneg hγ (sq_nonneg _)
        linarith
      have hDenLe : 1 + γ * (actSeq k u - actSeq k v) ^ 2 ≤ 1 + γ * ε ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hSqLe hγ]
      have hFacLe : κ / (1 + γ * ε ^ 2) ≤ κ / (1 + γ * (actSeq k u - actSeq k v) ^ 2) :=
        div_le_div_of_nonneg_left hκ.le hDenPos hDenLe
      have hFacPos : 0 ≤ κ / (1 + γ * ε ^ 2) :=
        div_nonneg hκ.le (by nlinarith [sq_nonneg ε])
      have hPrev := ih u hu v hv
      have hPrevNonneg : 0 ≤ (κ / (1 + γ * ε ^ 2)) ^ k * W₀ u v :=
        mul_nonneg (pow_nonneg hFacPos k) (hNonneg u v)
      have hStep1 :
          (κ / (1 + γ * ε ^ 2)) * ((κ / (1 + γ * ε ^ 2)) ^ k * W₀ u v) ≤
            (κ / (1 + γ * (actSeq k u - actSeq k v) ^ 2)) *
              equivariantHebbianFlow κ γ W₀ actSeq k u v :=
        mul_le_mul hFacLe hPrev hPrevNonneg (div_nonneg hκ.le hDenPos.le)
      have hPowEq : (κ / (1 + γ * ε ^ 2)) ^ (k + 1) * W₀ u v =
          (κ / (1 + γ * ε ^ 2)) * ((κ / (1 + γ * ε ^ 2)) ^ k * W₀ u v) := by
        rw [pow_succ']
        ring
      linarith
  unfold intraVol
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => hPoint u hu v hv

theorem equivariantHebbianFlowCutUpper {V : Type*} [Fintype V] [DecidableEq V]
    {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} {actSeq : ℕ → V → ℝ}
    (hSep : ∀ s, ActivityClusterSeparated (actSeq s) B ε δ) (t : ℕ) :
    cutFlux (equivariantHebbianFlow κ γ W₀ actSeq t) B ≤
      (κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ B := by
  have hPoint : ∀ u ∈ B, ∀ v ∈ Bᶜ,
      equivariantHebbianFlow κ γ W₀ actSeq t u v ≤ (κ / (1 + γ * δ ^ 2)) ^ t * W₀ u v := by
    induction t with
    | zero =>
      intro u _ v _
      unfold equivariantHebbianFlow
      linarith
    | succ k ih =>
      intro u hu v hv
      unfold equivariantHebbianFlow equivariantHebbianStep
      have hAbsGe : δ ≤ |actSeq k u - actSeq k v| := (hSep k).2.2 u hu v hv
      have hSqGe : δ ^ 2 ≤ (actSeq k u - actSeq k v) ^ 2 := by
        have h := pow_le_pow_left₀ hδ hAbsGe 2
        simpa [sq_abs] using h
      have hDenPos : 0 < 1 + γ * δ ^ 2 := by
        have hP : 0 ≤ γ * δ ^ 2 := mul_nonneg hγ (sq_nonneg δ)
        linarith
      have hDenGe : 1 + γ * δ ^ 2 ≤ 1 + γ * (actSeq k u - actSeq k v) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hSqGe hγ]
      have hFacLe : κ / (1 + γ * (actSeq k u - actSeq k v) ^ 2) ≤ κ / (1 + γ * δ ^ 2) :=
        div_le_div_of_nonneg_left hκ.le hDenPos hDenGe
      have hFacPos : 0 ≤ κ / (1 + γ * δ ^ 2) := div_nonneg hκ.le hDenPos.le
      have hPrev := ih u hu v hv
      have hPrevNonneg : 0 ≤ equivariantHebbianFlow κ γ W₀ actSeq k u v :=
        equivariantHebbianFlowNonneg hκ.le hγ hNonneg actSeq k u v
      have hStep1 :
          (κ / (1 + γ * (actSeq k u - actSeq k v) ^ 2)) *
              equivariantHebbianFlow κ γ W₀ actSeq k u v ≤
            (κ / (1 + γ * δ ^ 2)) * ((κ / (1 + γ * δ ^ 2)) ^ k * W₀ u v) :=
        mul_le_mul hFacLe hPrev hPrevNonneg hFacPos
      have hPowEq : (κ / (1 + γ * δ ^ 2)) ^ (k + 1) * W₀ u v =
          (κ / (1 + γ * δ ^ 2)) * ((κ / (1 + γ * δ ^ 2)) ^ k * W₀ u v) := by
        rw [pow_succ']
        ring
      linarith
  unfold cutFlux
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => hPoint u hu v hv

theorem conductanceEquivariantHebbianFlowLe {V : Type*} [Fintype V] [DecidableEq V]
    {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} (hIntra : 0 < intraVol W₀ B)
    {actSeq : ℕ → V → ℝ} (hSep : ∀ s, ActivityClusterSeparated (actSeq s) B ε δ) (t : ℕ) :
    conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B ≤
      (cutFlux W₀ B / intraVol W₀ B) * ((1 + γ * ε ^ 2) / (1 + γ * δ ^ 2)) ^ t := by
  let Wt := equivariantHebbianFlow κ γ W₀ actSeq t
  have hNonnegT : ∀ u v, 0 ≤ Wt u v := equivariantHebbianFlowNonneg hκ.le hγ hNonneg actSeq t
  have hDenεPos : 0 < 1 + γ * ε ^ 2 := by nlinarith [mul_nonneg hγ (sq_nonneg ε)]
  have hDenδPos : 0 < 1 + γ * δ ^ 2 := by nlinarith [mul_nonneg hγ (sq_nonneg δ)]
  have hrIntraPos : 0 < κ / (1 + γ * ε ^ 2) := div_pos hκ hDenεPos
  have hIntraLow : (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B ≤ intraVol Wt B :=
    equivariantHebbianFlowIntraLower hκ hγ hNonneg hSep t
  have hCutUp : cutFlux Wt B ≤ (κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ B :=
    equivariantHebbianFlowCutUpper hκ hγ hδ hNonneg hSep t
  have hVolLow : (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B ≤ vol Wt B := by
    rw [volEqIntraVolAddCutFlux]
    linarith [cutFluxNonneg hNonnegT B]
  have hBasePos : 0 < (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B :=
    mul_pos (pow_pos hrIntraPos t) hIntra
  unfold conductance
  have hDiv1 : cutFlux Wt B / vol Wt B ≤
      cutFlux Wt B / ((κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B) :=
    div_le_div_of_nonneg_left (cutFluxNonneg hNonnegT B) hBasePos hVolLow
  have hDiv2 : cutFlux Wt B / ((κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B) ≤
      ((κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ B) /
        ((κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B) :=
    div_le_div_of_nonneg_right hCutUp hBasePos.le
  have hRatioEq :
      ((κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ B) /
        ((κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B) =
      (cutFlux W₀ B / intraVol W₀ B) * ((1 + γ * ε ^ 2) / (1 + γ * δ ^ 2)) ^ t := by
    rw [div_pow, div_pow, div_pow]
    field_simp [(pow_pos hκ t).ne', (pow_pos hDenεPos t).ne', (pow_pos hDenδPos t).ne', hIntra.ne']
  linarith

/-- Positive conditional condensation: given a separated upstream activity stream
`ActivityClusterSeparated (actSeq s) B ε δ` (`0 ≤ ε < δ`) and symmetric non-negative `W₀` with
`0 < intraVol W₀ B` and `0 < intraVol W₀ Bᶜ`, the block-free `Equiv.Perm V`-equivariant local
Hebbian flow drives `conductance (W_t) B`, `conductance (W_t) Bᶜ`, `cheegerConstant (W_t)`,
`spectralGap (W_t)`, and `rayleighQuotient (W_t) (centeredMode (W_t) B)` exponentially to `0`. -/
theorem equivariantHebbianFlowCondensation {V : Type*} [Fintype V] [DecidableEq V]
    {W₀ : V → V → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} (hIntraB : 0 < intraVol W₀ B) (hIntraC : 0 < intraVol W₀ Bᶜ)
    {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hε : 0 ≤ ε) (hGap : ε < δ)
    {actSeq : ℕ → V → ℝ} (hSep : ∀ s, ActivityClusterSeparated (actSeq s) B ε δ) :
    let ρ := (1 + γ * ε ^ 2) / (1 + γ * δ ^ 2)
    ρ < 1 ∧
    (∀ t, conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B ≤
      (cutFlux W₀ B / intraVol W₀ B) * ρ ^ t) ∧
    Filter.Tendsto (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) Bᶜ)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => cheegerConstant (equivariantHebbianFlow κ γ W₀ actSeq t))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => spectralGap (equivariantHebbianFlow κ γ W₀ actSeq t))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => rayleighQuotient (equivariantHebbianFlow κ γ W₀ actSeq t)
      (centeredMode (equivariantHebbianFlow κ γ W₀ actSeq t) B)) Filter.atTop (nhds 0) ∧
    (∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ t ≥ T,
      conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B ≤ η ∧
        rayleighQuotient (equivariantHebbianFlow κ γ W₀ actSeq t)
          (centeredMode (equivariantHebbianFlow κ γ W₀ actSeq t) B) ≤ 2 * η) := by
  intro ρ
  have hδ : 0 ≤ δ := le_trans hε hGap.le
  have hDenεPos : 0 < 1 + γ * ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hDenδPos : 0 < 1 + γ * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hSqLt : ε ^ 2 < δ ^ 2 := by nlinarith
  have hρNonneg : 0 ≤ ρ := div_nonneg hDenεPos.le hDenδPos.le
  have hρLtOne : ρ < 1 := (div_lt_one hDenδPos).mpr (by nlinarith)
  have hBoundB : ∀ t, conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B ≤
      (cutFlux W₀ B / intraVol W₀ B) * ρ ^ t :=
    fun t => conductanceEquivariantHebbianFlowLe hκ hγ.le hδ hNonneg hIntraB hSep t
  have hSepC : ∀ s, ActivityClusterSeparated (actSeq s) Bᶜ ε δ :=
    fun s => activityClusterSeparatedCompl (hSep s)
  have hBoundC : ∀ t, conductance (equivariantHebbianFlow κ γ W₀ actSeq t) Bᶜ ≤
      (cutFlux W₀ Bᶜ / intraVol W₀ Bᶜ) * ρ ^ t :=
    fun t => conductanceEquivariantHebbianFlowLe hκ hγ.le hδ hNonneg hIntraC hSepC t
  have hTendB : Filter.Tendsto
      (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B) Filter.atTop (nhds 0) := by
    have hLim : Filter.Tendsto (fun t => (cutFlux W₀ B / intraVol W₀ B) * ρ ^ t)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρNonneg hρLtOne).const_mul
          (cutFlux W₀ B / intraVol W₀ B)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun t => conductanceNonneg (equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t) B)
      hBoundB
  have hTendC : Filter.Tendsto
      (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) Bᶜ) Filter.atTop (nhds 0) := by
    have hLim : Filter.Tendsto (fun t => (cutFlux W₀ Bᶜ / intraVol W₀ Bᶜ) * ρ ^ t)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρNonneg hρLtOne).const_mul
          (cutFlux W₀ Bᶜ / intraVol W₀ Bᶜ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun t => conductanceNonneg (equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t) Bᶜ)
      hBoundC
  have hVolBPos : ∀ t, 0 < vol (equivariantHebbianFlow κ γ W₀ actSeq t) B := by
    intro t
    have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
    have hIntraLow := equivariantHebbianFlowIntraLower hκ hγ.le hNonneg hSep t
    have hPos : 0 < (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B :=
      mul_pos (pow_pos (div_pos hκ hDenεPos) t) hIntraB
    rw [volEqIntraVolAddCutFlux]
    linarith [cutFluxNonneg hNonnegT B]
  have hVolCPos : ∀ t, 0 < vol (equivariantHebbianFlow κ γ W₀ actSeq t) Bᶜ := by
    intro t
    have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
    have hIntraLow := equivariantHebbianFlowIntraLower hκ hγ.le hNonneg hSepC t
    have hPos : 0 < (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ Bᶜ :=
      mul_pos (pow_pos (div_pos hκ hDenεPos) t) hIntraC
    rw [volEqIntraVolAddCutFlux]
    linarith [cutFluxNonneg hNonnegT Bᶜ]
  have hTendSum : Filter.Tendsto
      (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B +
        conductance (equivariantHebbianFlow κ γ W₀ actSeq t) Bᶜ) Filter.atTop (nhds 0) := by
    simpa [add_zero] using hTendB.add hTendC
  have hTendCheeger : Filter.Tendsto
      (fun t => cheegerConstant (equivariantHebbianFlow κ γ W₀ actSeq t)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTendSum
      (fun t => cheegerConstantNonneg (equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t))
      (fun t => ?_)
    have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
    have hMax := cheegerConstantLeMaxConductance (hVolBPos t) (hVolCPos t)
    have hMaxLe : max (conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B)
        (conductance (equivariantHebbianFlow κ γ W₀ actSeq t) Bᶜ) ≤
        conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B +
        conductance (equivariantHebbianFlow κ γ W₀ actSeq t) Bᶜ :=
      max_le (by linarith [conductanceNonneg hNonnegT Bᶜ])
        (by linarith [conductanceNonneg hNonnegT B])
    exact le_trans hMax hMaxLe
  have hTendGap : Filter.Tendsto
      (fun t => spectralGap (equivariantHebbianFlow κ γ W₀ actSeq t)) Filter.atTop (nhds 0) := by
    have hLim2 : Filter.Tendsto
        (fun t => 2 * cheegerConstant (equivariantHebbianFlow κ γ W₀ actSeq t))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using hTendCheeger.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim2 ?_ ?_
    · intro t
      have hSymmT := equivariantHebbianFlowSymm κ γ hSymm actSeq t
      have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
      have hNeT := validCutsNonemptyOfPosVolSides (hVolBPos t) (hVolCPos t)
      exact spectralGapNonneg hNonnegT
        (spectralGapLeTwoMulCheegerConstant hSymmT hNonnegT hNeT).1
    · intro t
      have hSymmT := equivariantHebbianFlowSymm κ γ hSymm actSeq t
      have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
      have hNeT := validCutsNonemptyOfPosVolSides (hVolBPos t) (hVolCPos t)
      exact (twoSidedDiscreteCheeger hSymmT hNonnegT hNeT).2
  have hRayEq : ∀ t : ℕ,
      rayleighQuotient (equivariantHebbianFlow κ γ W₀ actSeq t)
        (centeredMode (equivariantHebbianFlow κ γ W₀ actSeq t) B) =
        conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B +
          conductance (equivariantHebbianFlow κ γ W₀ actSeq t) Bᶜ := by
    intro t
    exact (centeredModeRayleighEq
      (equivariantHebbianFlowSymm κ γ hSymm actSeq t) (hVolBPos t) (hVolCPos t)).2
  have hTendRay : Filter.Tendsto
      (fun t => rayleighQuotient (equivariantHebbianFlow κ γ W₀ actSeq t)
        (centeredMode (equivariantHebbianFlow κ γ W₀ actSeq t) B)) Filter.atTop (nhds 0) :=
    hTendSum.congr fun t => (hRayEq t).symm
  have hEvt : ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ t ≥ T,
      conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B ≤ η ∧
        rayleighQuotient (equivariantHebbianFlow κ γ W₀ actSeq t)
          (centeredMode (equivariantHebbianFlow κ γ W₀ actSeq t) B) ≤ 2 * η := by
    intro η hη
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hTendB η hη
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hTendRay (2 * η) (by linarith)
    refine ⟨max T₁ T₂, fun t ht => ?_⟩
    have h1 := hT₁ t (le_trans (le_max_left T₁ T₂) ht)
    have h2 := hT₂ t (le_trans (le_max_right T₁ T₂) ht)
    rw [Real.dist_eq, sub_zero] at h1 h2
    exact ⟨(abs_lt.mp h1).2.le, (abs_lt.mp h2).2.le⟩
  exact ⟨hρLtOne, hBoundB, hTendB, hTendC, hTendCheeger, hTendGap, hTendRay, hEvt⟩

/-- Activity-induced level set `B = {u | act u = a}`: determined purely by `act` with zero preset
block parameter passed to `equivariantHebbianIter`. -/
noncomputable def activityLevelSet {V : Type*} [Fintype V] (act : V → ℝ) (a : ℝ) : Finset V :=
  letI := Classical.decEq ℝ
  Finset.univ.filter fun u => act u = a

/-- Corollary for a two-valued symmetry-broken activity profile `act : V → {a, b}` (`a ≠ b`):
the block-free equivariant Hebbian iteration condenses `W_t` onto the activity-induced level set
`activityLevelSet act a` at exact rate `(1 / (1 + γ * (a - b) ^ 2)) ^ t`. -/
theorem equivariantHebbianIterTwoValuedCondensation {V : Type*} [Fintype V] [DecidableEq V]
    {W₀ : V → V → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {act : V → ℝ} {a b : ℝ} (hab : a ≠ b) (hTwo : ∀ u, act u = a ∨ act u = b)
    (hIntraA : 0 < intraVol W₀ (activityLevelSet act a))
    (hIntraB : 0 < intraVol W₀ (activityLevelSet act a)ᶜ)
    {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) :
    let B := activityLevelSet act a
    (∀ t, conductance (equivariantHebbianIter κ γ W₀ act t) B ≤
      (cutFlux W₀ B / intraVol W₀ B) * (1 / (1 + γ * (a - b) ^ 2)) ^ t) ∧
    Filter.Tendsto (fun t => conductance (equivariantHebbianIter κ γ W₀ act t) B)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => cheegerConstant (equivariantHebbianIter κ γ W₀ act t))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => spectralGap (equivariantHebbianIter κ γ W₀ act t))
      Filter.atTop (nhds 0) := by
  classical
  let B := activityLevelSet act a
  have hSep : ActivityClusterSeparated act B 0 |a - b| := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv
      have hua : act u = a := (Finset.mem_filter.mp hu).2
      have hva : act v = a := (Finset.mem_filter.mp hv).2
      simp [hua, hva]
    · intro u hu v hv
      have huNot : act u ≠ a := by
        intro hEq
        exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hEq⟩)
      have hvNot : act v ≠ a := by
        intro hEq
        exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq⟩)
      have hub : act u = b := (hTwo u).resolve_left huNot
      have hvb : act v = b := (hTwo v).resolve_left hvNot
      simp [hub, hvb]
    · intro u hu v hv
      have hua : act u = a := (Finset.mem_filter.mp hu).2
      have hvNot : act v ≠ a := by
        intro hEq
        exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq⟩)
      have hvb : act v = b := (hTwo v).resolve_left hvNot
      simp [hua, hvb]
  have hGapPos : (0 : ℝ) < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hMain := equivariantHebbianFlowCondensation hSymm hNonneg hIntraA hIntraB hκ hγ
    (le_refl 0) hGapPos (actSeq := fun _ => act) (fun _ => hSep)
  have hRateEq : (1 + γ * (0 : ℝ) ^ 2) / (1 + γ * |a - b| ^ 2) =
      1 / (1 + γ * (a - b) ^ 2) := by
    rw [sq_abs]
    ring
  refine ⟨?_, hMain.2.2.1, hMain.2.2.2.2.1, hMain.2.2.2.2.2.1⟩
  intro t
  have h := hMain.2.1 t
  simpa [equivariantHebbianIter, hRateEq] using h

end EquivariantHebbianPlasticity

/-! ## Section 6: Concrete `Fin 4` Witnesses & Dual Permanent Boundaries (`Observation`, `FiniteLog`, `Boundaries`) -/

section ConcreteAndDualBoundaries

/-- Positive-conductance `FiberSplit`: whenever `0 < vol W B` and `0 < conductance W B`, the
macro-observable `obsB W B` merges `fun _ => 1` and `indSet B` while one Markov step splits their
macro-persistence `obsB W B (markovStep W x) = 1`. Note that `degMulMarkovStep` avoids any
vertex-level division-by-zero degeneracy whenever `0 < vol W B`. -/
theorem obsBFiberSplitOfPosConductance {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVolB : 0 < vol W B) (hCondPos : 0 < conductance W B) :
    let P : (V → ℝ) → Prop := fun x => obsB W B (markovStep W x) = 1
    FiberSplit (obsB W B) P ∧
      (¬ Exists fun d : ℝ → Prop => ∀ x, P x ↔ d (obsB W B x)) ∧
      (∀ cert : (V → ℝ) → Prop, Closed (fun x y => obsB W B x = obsB W B y) cert →
        ¬ ((∀ x, P x → cert x) ∧ (∀ x, cert x → P x))) := by
  intro P
  let xConst : V → ℝ := fun _ => 1
  let xInd : V → ℝ := indSet B
  have hObsEq : obsB W B xConst = obsB W B xInd := by
    rw [obsBConstEq hVolB 1, obsBIndSetEqOne hVolB]
  have hPxConst : P xConst := by
    dsimp only [P]
    have hDiff := obsBMarkovStepSubObsB hSymm hNonneg B xConst
    have hZero : ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (xConst v - xConst u) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      simp [xConst]
    rw [hZero, zero_div, obsBConstEq hVolB 1] at hDiff
    linarith
  have hNotPxInd : ¬ P xInd := by
    dsimp only [P, xInd]
    intro hEq
    have hLeak := indSetLeakageEqConductance hSymm hNonneg hVolB
    linarith
  have hSplit : FiberSplit (obsB W B) P := ⟨xConst, xInd, hObsEq, hPxConst, hNotPxInd⟩
  exact ⟨hSplit, fiberSplitRefutesReadsOff hSplit, fiberSplitRefutesClosedCert hSplit⟩

/-- Converse sharpness: when `0 < vol W B` and `conductance W B = 0`, `obsB W B` is strictly
invariant under `markovStep W` for every `x : V → ℝ`, so no one-step `FiberSplit` exists. -/
theorem obsBNoFiberSplitOfZeroConductance {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVolB : 0 < vol W B) (hCondZero : conductance W B = 0) :
    (∀ x : V → ℝ, obsB W B (markovStep W x) = obsB W B x) ∧
      ¬ FiberSplit (obsB W B) (fun x => obsB W B (markovStep W x) = 1) := by
  have hCutZero : cutFlux W B = 0 := by
    unfold conductance at hCondZero
    exact (div_eq_zero_iff.mp hCondZero).resolve_right hVolB.ne'
  have hEachCutZero : ∀ u ∈ B, ∀ v ∈ Bᶜ, W u v = 0 := by
    unfold cutFlux at hCutZero
    have hOuter := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => hNonneg u v).mp hCutZero
    intro u hu v hv
    exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hNonneg u w).mp (hOuter u hu) v hv
  have hInv : ∀ x : V → ℝ, obsB W B (markovStep W x) = obsB W B x := by
    intro x
    have hDiff := obsBMarkovStepSubObsB hSymm hNonneg B x
    have hSumZero : ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
        rw [hEachCutZero u hu v hv, zero_mul]
    rw [hSumZero, zero_div] at hDiff
    linarith
  refine ⟨hInv, ?_⟩
  rintro ⟨x, y, hEq, hx, hny⟩
  dsimp only at hx hny
  rw [hInv x] at hx
  rw [hInv y] at hny
  exact hny (hEq.symm.trans hx)

/-- Exact biconditional: on any positive-volume cut `B`, positive conductance is necessary and
sufficient for a one-step `Observation.FiberSplit` of `obsB W B` on macro-persistence. -/
theorem obsBFiberSplitIffPosConductance {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVolB : 0 < vol W B) :
    FiberSplit (obsB W B) (fun x => obsB W B (markovStep W x) = 1) ↔
      0 < conductance W B := by
  constructor
  · intro hSplit
    by_contra hNotPos
    have hCondZero : conductance W B = 0 :=
      le_antisymm (le_of_not_gt hNotPos) (conductanceNonneg hNonneg B)
    exact (obsBNoFiberSplitOfZeroConductance hSymm hNonneg hVolB hCondZero).2 hSplit
  · intro hPos
    exact (obsBFiberSplitOfPosConductance hSymm hNonneg hVolB hPos).1

/-- Uniform complete coupling kernel on `Fin 4`. -/
def uniformKernel (_u _v : Fin 4) : ℝ := 1

/-- Constant (unbroken-symmetry) activity on `Fin 4`. -/
def fin4ConstAct (_u : Fin 4) : ℝ := 0

/-- Symmetry-broken two-valued activity profile on `Fin 4`. -/
def fin4PolarizedAct (u : Fin 4) : ℝ :=
  if u.val < 2 then 1 else 0

/-- Activity-induced level set `{u : Fin 4 | fin4PolarizedAct u = 1}` (`= {0, 1}`). -/
def fin4UpperBlock : Finset (Fin 4) :=
  Finset.univ.filter fun u : Fin 4 => u.val < 2

theorem uniformKernelSymm : ∀ u v : Fin 4, uniformKernel u v = uniformKernel v u :=
  fun _ _ => rfl

theorem uniformKernelNonneg : ∀ u v : Fin 4, 0 ≤ uniformKernel u v :=
  fun _ _ => by norm_num [uniformKernel]

theorem uniformKernelPermInvariant (π : Equiv.Perm (Fin 4)) :
    permuteKernel π uniformKernel = uniformKernel := by
  funext u v
  rfl

theorem uniformKernelMeanWeight :
    meanWeight uniformKernel = 1 := by
  unfold meanWeight uniformKernel
  simp
  norm_num

theorem uniformKernelIsExpander : IsExpander uniformKernel (1 / 4) := by
  intro B hB hC
  have hDeg : ∀ u : Fin 4, deg uniformKernel u = 4 := fun _ => by
    unfold deg uniformKernel
    rw [Fin.sum_univ_four]
    norm_num
  have hVol : vol uniformKernel B = (B.card : ℝ) * 4 := by
    unfold vol
    simp [hDeg]
  have hCut : cutFlux uniformKernel B = (B.card : ℝ) * (Bᶜ.card : ℝ) := by
    unfold cutFlux uniformKernel
    simp [Finset.sum_const, nsmul_eq_mul]
  have hBPos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hCGe : (1 : ℝ) ≤ (Bᶜ.card : ℝ) := Nat.one_le_cast.mpr hC.card_pos
  unfold conductance
  rw [hCut, hVol]
  have hEq : ((B.card : ℝ) * (Bᶜ.card : ℝ)) / ((B.card : ℝ) * 4) = (Bᶜ.card : ℝ) / 4 := by
    field_simp [hBPos.ne']
  rw [hEq]
  exact div_le_div_of_nonneg_right hCGe (by norm_num)

theorem uniformKernelUpperBlockConductance :
    conductance uniformKernel fin4UpperBlock = 1 / 2 := by
  have hCompl : fin4UpperBlockᶜ = Finset.univ.filter fun u : Fin 4 => ¬ u.val < 2 := by
    ext u
    simp [fin4UpperBlock]
  have hDeg : ∀ u : Fin 4, deg uniformKernel u = 4 := fun _ => by
    unfold deg uniformKernel
    rw [Fin.sum_univ_four]
    norm_num
  have hVolB : vol uniformKernel fin4UpperBlock = 8 := by
    unfold vol fin4UpperBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [hDeg]
    norm_num
  have hCut : cutFlux uniformKernel fin4UpperBlock = 4 := by
    unfold cutFlux
    rw [hCompl]
    unfold fin4UpperBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four, uniformKernel]
    norm_num
  unfold conductance
  rw [hCut, hVolB]
  norm_num

theorem uniformKernelCheegerConstant :
    cheegerConstant uniformKernel = 1 / 2 := by
  have hCompl : fin4UpperBlockᶜ = Finset.univ.filter fun u : Fin 4 => ¬ u.val < 2 := by
    ext u
    simp [fin4UpperBlock]
  have hVolB2 : 0 < vol uniformKernel fin4UpperBlock := by
    unfold vol deg uniformKernel fin4UpperBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hSmall2 : vol uniformKernel fin4UpperBlock ≤ vol uniformKernel fin4UpperBlockᶜ := by
    unfold vol deg uniformKernel
    rw [hCompl]
    unfold fin4UpperBlock
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hUpper : cheegerConstant uniformKernel ≤ 1 / 2 := by
    rw [← uniformKernelUpperBlockConductance]
    exact cheegerConstantLeConductance hVolB2 hSmall2
  have hNe : (validCuts (Fin 4) uniformKernel).Nonempty := by
    refine ⟨fin4UpperBlock, ?_⟩
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hVolB2, hSmall2⟩
  have hLower : 1 / 2 ≤ cheegerConstant uniformKernel := by
    refine leCheegerConstant hNe fun B hB => ?_
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    have hDeg : ∀ u : Fin 4, deg uniformKernel u = 4 := fun _ => by
      unfold deg uniformKernel
      rw [Fin.sum_univ_four]
      norm_num
    have hVol : vol uniformKernel B = (B.card : ℝ) * 4 := by
      unfold vol
      simp [hDeg]
    have hVolC : vol uniformKernel Bᶜ = (Bᶜ.card : ℝ) * 4 := by
      unfold vol
      simp [hDeg]
    have hCut : cutFlux uniformKernel B = (B.card : ℝ) * (Bᶜ.card : ℝ) := by
      unfold cutFlux uniformKernel
      simp [Finset.sum_const, nsmul_eq_mul]
    have hBPos : (0 : ℝ) < (B.card : ℝ) := by
      rw [hVol] at hB
      linarith [hB.1]
    have hLeCard : B.card ≤ Bᶜ.card := by
      have hMulLe : (B.card : ℝ) * 4 ≤ (Bᶜ.card : ℝ) * 4 := by
        rw [← hVol, ← hVolC]
        exact hB.2
      have hCast : (B.card : ℝ) ≤ (Bᶜ.card : ℝ) := by linarith
      exact Nat.cast_le.mp hCast
    have hCardSum : B.card + Bᶜ.card = 4 := Finset.card_add_card_compl B
    have hCGe2 : (2 : ℝ) ≤ (Bᶜ.card : ℝ) := by
      have hNat : 2 ≤ Bᶜ.card := by omega
      exact_mod_cast hNat
    unfold conductance
    rw [hCut, hVol]
    have hEq : ((B.card : ℝ) * (Bᶜ.card : ℝ)) / ((B.card : ℝ) * 4) = (Bᶜ.card : ℝ) / 4 := by
      field_simp [hBPos.ne']
    rw [hEq]
    linarith
  exact le_antisymm hUpper hLower

theorem fin4ActivityLevelSetEq :
    activityLevelSet fin4PolarizedAct 1 = fin4UpperBlock := by
  ext u
  simp only [activityLevelSet, fin4UpperBlock, fin4PolarizedAct, Finset.mem_filter,
    Finset.mem_univ, true_and]
  split_ifs with h <;> norm_num [h]

theorem fin4UniformBlockMetrics :
    intraVol uniformKernel fin4UpperBlock = 4 ∧
      intraVol uniformKernel fin4UpperBlockᶜ = 4 ∧
      cutFlux uniformKernel fin4UpperBlock = 4 := by
  have hCompl : fin4UpperBlockᶜ = Finset.univ.filter fun u : Fin 4 => ¬ u.val < 2 := by
    ext u
    simp [fin4UpperBlock]
  have hIntraB : intraVol uniformKernel fin4UpperBlock = 4 := by
    unfold intraVol fin4UpperBlock uniformKernel
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hIntraC : intraVol uniformKernel fin4UpperBlockᶜ = 4 := by
    unfold intraVol uniformKernel
    rw [hCompl, Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hCut : cutFlux uniformKernel fin4UpperBlock = 4 := by
    unfold cutFlux uniformKernel
    rw [hCompl]
    unfold fin4UpperBlock
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  exact ⟨hIntraB, hIntraC, hCut⟩

theorem fin4EquivariantHebbianStep4Conductance :
    conductance (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct 4) fin4UpperBlock =
      1 / 17 := by
  have hCompl : fin4UpperBlockᶜ = Finset.univ.filter fun u : Fin 4 => ¬ u.val < 2 := by
    ext u
    simp [fin4UpperBlock]
  have hIntra : intraVol (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct 4)
      fin4UpperBlock = 4 := by
    unfold intraVol fin4UpperBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four, equivariantHebbianIterClosedForm,
      fin4PolarizedAct, uniformKernel]
    norm_num
  have hCut : cutFlux (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct 4)
      fin4UpperBlock = 1 / 4 := by
    unfold cutFlux
    rw [hCompl]
    unfold fin4UpperBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four, equivariantHebbianIterClosedForm,
      fin4PolarizedAct, uniformKernel]
    norm_num
  unfold conductance
  rw [volEqIntraVolAddCutFlux, hIntra, hCut]
  norm_num

/-- Concrete `Fin 4` contrast between unbroken-symmetry expansion and emergent spectral blanket
under the exact same block-free `equivariantHebbianIter 1 1` rule. -/
theorem fin4ExpanderVsEmergentBlanket :
    (∀ t π, permuteKernel π (equivariantHebbianIter 1 1 uniformKernel fin4ConstAct t) =
        equivariantHebbianIter 1 1 uniformKernel fin4ConstAct t) ∧
    (∀ t, IsExpander (equivariantHebbianIter 1 1 uniformKernel fin4ConstAct t) (1 / 4) ∧
      conductance (equivariantHebbianIter 1 1 uniformKernel fin4ConstAct t) fin4UpperBlock = 1 / 2) ∧
    conductance (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct 4) fin4UpperBlock =
      1 / 17 ∧
    Filter.Tendsto
      (fun t => conductance (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct t)
        fin4UpperBlock) Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun t => spectralGap (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct t))
      Filter.atTop (nhds 0) := by
  have hConst : ∀ (s : ℕ) (u v : Fin 4), fin4ConstAct u = fin4ConstAct v := fun _ _ _ => rfl
  have hM := fin4UniformBlockMetrics
  have hTwo : ∀ u : Fin 4, fin4PolarizedAct u = 1 ∨ fin4PolarizedAct u = 0 := by
    intro u
    unfold fin4PolarizedAct
    split_ifs <;> simp
  have hCond := equivariantHebbianIterTwoValuedCondensation
    uniformKernelSymm uniformKernelNonneg (by norm_num : (1 : ℝ) ≠ 0) hTwo
    (by rw [fin4ActivityLevelSetEq]; linarith [hM.1])
    (by rw [fin4ActivityLevelSetEq]; linarith [hM.2.1])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  refine ⟨?_, ?_, fin4EquivariantHebbianStep4Conductance, ?_, hCond.2.2.2⟩
  · intro t π
    exact equivariantHebbianFlowConstPreservesPermSymm 1 1 uniformKernelPermInvariant hConst t π
  · intro t
    refine ⟨equivariantHebbianFlowConstPreservesExpander (by norm_num : (0 : ℝ) < 1)
      uniformKernelIsExpander hConst t, ?_⟩
    unfold equivariantHebbianIter
    rw [equivariantHebbianFlowConstPreservesConductance (by norm_num : (0 : ℝ) < 1)
      uniformKernel hConst t fin4UpperBlock]
    exact uniformKernelUpperBlockConductance
  · simpa [fin4ActivityLevelSetEq] using hCond.2.1

/-- Finite kernel-trajectory prefix over time steps `0 .. T`. -/
def kernelPrefix {V : Type*} (T : ℕ) (tr : ℕ → V → V → ℝ) : List (V → V → ℝ) :=
  (List.range (T + 1)).map tr

/-- Eternal low-conductance spectral blanket property for subset `B` at threshold `η`. -/
def eternalLowConductance {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (η : ℝ) (tr : ℕ → V → V → ℝ) : Prop :=
  ∀ t : ℕ, 0 < vol (tr t) B ∧ conductance (tr t) B ≤ η

/-- Emergent equivariant Hebbian trajectory starting at step `4` (`conductance ≤ 1 / 17 ≤ 1 / 10`). -/
noncomputable def emergentEquivariantTrace (t : ℕ) : Fin 4 → Fin 4 → ℝ :=
  equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct (t + 4)

/-- Counter-trajectory matching `emergentEquivariantTrace` through horizon `T`, then thermally
dispersing to `uniformKernel`. -/
noncomputable def postHorizonDispersionTrace (T t : ℕ) : Fin 4 → Fin 4 → ℝ :=
  if t ≤ T then emergentEquivariantTrace t else uniformKernel

theorem spectralBlanketPrefixSplit (T : ℕ) :
    PrefixSplit kernelPrefix (fun _ => True) (eternalLowConductance fin4UpperBlock (1 / 10)) T := by
  have hAgree :
      kernelPrefix T emergentEquivariantTrace = kernelPrefix T (postHorizonDispersionTrace T) := by
    unfold kernelPrefix
    apply List.map_congr_left
    intro t ht
    have hLe : t ≤ T := Nat.le_of_lt_succ (List.mem_range.mp ht)
    simp [postHorizonDispersionTrace, hLe]
  have hM := fin4UniformBlockMetrics
  have hTwo : ∀ u : Fin 4, fin4PolarizedAct u = 1 ∨ fin4PolarizedAct u = 0 := by
    intro u
    unfold fin4PolarizedAct
    split_ifs <;> simp
  have hCond := equivariantHebbianIterTwoValuedCondensation
    uniformKernelSymm uniformKernelNonneg (by norm_num : (1 : ℝ) ≠ 0) hTwo
    (by rw [fin4ActivityLevelSetEq]; linarith [hM.1])
    (by rw [fin4ActivityLevelSetEq]; linarith [hM.2.1])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have hYes : eternalLowConductance fin4UpperBlock (1 / 10) emergentEquivariantTrace := by
    intro t
    unfold emergentEquivariantTrace
    have hNonnegT := equivariantHebbianFlowNonneg (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) uniformKernelNonneg (fun _ => fin4PolarizedAct) (t + 4)
    have hVol : 0 < vol (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct (t + 4))
        fin4UpperBlock := by
      have hSep : ActivityClusterSeparated fin4PolarizedAct fin4UpperBlock 0 1 := by
        refine ⟨?_, ?_, ?_⟩
        · intro u hu v hv
          have hu' : u.val < 2 := (Finset.mem_filter.mp hu).2
          have hv' : v.val < 2 := (Finset.mem_filter.mp hv).2
          simp [fin4PolarizedAct, hu', hv']
        · intro u hu v hv
          have hu' : ¬ u.val < 2 := by
            intro hlt
            exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
          have hv' : ¬ v.val < 2 := by
            intro hlt
            exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
          simp [fin4PolarizedAct, hu', hv']
        · intro u hu v hv
          have hu' : u.val < 2 := (Finset.mem_filter.mp hu).2
          have hv' : ¬ v.val < 2 := by
            intro hlt
            exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
          simp [fin4PolarizedAct, hu', hv']
      have hLow := equivariantHebbianFlowIntraLower (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) ≤ 1) uniformKernelNonneg
        (actSeq := fun _ => fin4PolarizedAct) (fun _ => hSep) (t + 4)
      rw [volEqIntraVolAddCutFlux]
      have hOne : ((1 : ℝ) / (1 + 1 * 0 ^ 2)) ^ (t + 4) * intraVol uniformKernel fin4UpperBlock =
          4 := by
        rw [hM.1]
        norm_num
      rw [hOne] at hLow
      have hLowIter : 4 ≤ intraVol (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct (t + 4))
          fin4UpperBlock := hLow
      have hCutNonneg : 0 ≤ cutFlux
          (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct (t + 4)) fin4UpperBlock :=
        cutFluxNonneg hNonnegT fin4UpperBlock
      linarith [hLowIter, hCutNonneg]
    have hLe : conductance (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct (t + 4))
        fin4UpperBlock ≤ 1 / 10 := by
      have hBound := hCond.1 (t + 4)
      rw [fin4ActivityLevelSetEq, hM.1, hM.2.2] at hBound
      have hPow : ((1 : ℝ) / 2) ^ (t + 4) ≤ ((1 : ℝ) / 2) ^ 4 := by
        have hExp : t + 4 = 4 + t := by omega
        rw [hExp, pow_add]
        have hLeOne : ((1 : ℝ) / 2) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4]
      have hSimp : (4 : ℝ) / 4 * (1 / (1 + 1 * (1 - 0) ^ 2)) ^ (t + 4) =
          ((1 : ℝ) / 2) ^ (t + 4) := by
        have hBase : (1 : ℝ) / (1 + 1 * (1 - 0) ^ 2) = 1 / 2 := by norm_num
        rw [hBase]
        ring
      have hFourth : ((1 : ℝ) / 2) ^ (4 : ℕ) = 1 / 16 := by norm_num
      linarith
    exact ⟨hVol, hLe⟩
  have hNo : ¬ eternalLowConductance fin4UpperBlock (1 / 10) (postHorizonDispersionTrace T) := by
    intro hAll
    have hAfter := (hAll (T + 1)).2
    have hUnif : postHorizonDispersionTrace T (T + 1) = uniformKernel := by
      simp [postHorizonDispersionTrace]
    rw [hUnif, uniformKernelUpperBlockConductance] at hAfter
    norm_num at hAfter
  exact ⟨emergentEquivariantTrace, postHorizonDispersionTrace T, trivial, trivial, hAgree, hYes, hNo⟩

/-- Finite-log boundary (`Dao.Core.Kernel.FiniteLog`): at every horizon `T`, every sound Boolean
alarm on `T`-prefixes stays silent on an admitted trajectory that thermally disperses after `T`,
no exact `T`-prefix decoder exists, and no `T`-prefix-closed certificate is both complete and sound. -/
theorem spectralBlanketFiniteLogWall (T : ℕ) :
    (∀ alarm : List (Fin 4 → Fin 4 → ℝ) → Bool,
      SoundAlarm kernelPrefix (fun _ => True)
        (eternalLowConductance fin4UpperBlock (1 / 10)) T alarm →
      ∃ b, ¬ eternalLowConductance fin4UpperBlock (1 / 10) b ∧
        alarm (kernelPrefix T b) = false) ∧
    ¬ ExactPrefixCert kernelPrefix (fun _ => True)
        (eternalLowConductance fin4UpperBlock (1 / 10)) T ∧
    (∀ cert : (ℕ → Fin 4 → Fin 4 → ℝ) → Prop,
      Closed (fun a b => kernelPrefix T a = kernelPrefix T b) cert →
      ¬ ((∀ tr, eternalLowConductance fin4UpperBlock (1 / 10) tr → cert tr) ∧
          (∀ tr, cert tr → eternalLowConductance fin4UpperBlock (1 / 10) tr))) := by
  have hNever := neverCertified spectralBlanketPrefixSplit T
  refine ⟨?_, hNever.2, ?_⟩
  · intro alarm hSound
    obtain ⟨b, _, hBad, hSilent⟩ := hNever.1 alarm hSound
    exact ⟨b, hBad, hSilent⟩
  · intro cert hClosed ⟨hComp, hSound⟩
    exact splitRefutesClosedCert (spectralBlanketPrefixSplit T) cert hClosed
      ⟨fun x _ hx => hComp x hx, fun x _ hx => hSound x hx⟩

/-- Evaluative parameter independence (`Dao.Core.Kernel.Boundaries.ParamIndep`): descriptive
two-sided Cheeger inequalities and block-free equivariant Hebbian condensation cannot entail any
normative stance `Target : Bool → Prop` that admits a counter-stance. -/
theorem spectralBlanketEvaluativeNonEntailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d : Dyn) (Target : Bool → Prop),
      ParamIndep dynLaw ∧
        dynLaw d false ∧
        ¬ Target false ∧
        Target true ∧
        (∀ stance, dynLaw d stance →
          (1 / 2 : ℝ) * cheegerConstant uniformKernel ^ 2 ≤ spectralGap uniformKernel ∧
            spectralGap uniformKernel ≤ 2 * cheegerConstant uniformKernel ∧
            Filter.Tendsto
              (fun t => conductance (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct t)
                fin4UpperBlock) Filter.atTop (nhds 0)) ∧
        ¬ (∀ d' stance, dynLaw d' stance → Target stance) ∧
        (¬ ((∀ p : Dyn × Bool, Target p.2 → dynLaw p.1 p.2) ∧
            (∀ p : Dyn × Bool, dynLaw p.1 p.2 → Target p.2))) := by
  let Dyn := (Fin 4 → Fin 4 → ℝ) × (Fin 4 → ℝ) × ℝ × ℝ
  let dynLaw : Dyn → Bool → Prop := fun (W, act, κ, γ) _ =>
    (∀ u v, W u v = W v u) ∧ (∀ u v, 0 ≤ W u v) ∧
      0 < κ ∧ 0 < γ ∧
      (∀ f : Fin 4 → ℝ, (∑ u : Fin 4, deg W u * f u = 0) → 0 < volNormSq W f →
        (1 / 2 : ℝ) * cheegerConstant W ^ 2 ≤ rayleighQuotient W f) ∧
      (∀ π : Equiv.Perm (Fin 4),
        permuteKernel π (equivariantHebbianStep κ γ W act) =
          equivariantHebbianStep κ γ (permuteKernel π W) (act ∘ π.symm))
  let d0 : Dyn := (uniformKernel, fin4PolarizedAct, 1, 1)
  let Target : Bool → Prop := fun stance => stance = true
  have hd0 : dynLaw d0 false :=
    ⟨uniformKernelSymm, uniformKernelNonneg,
      by norm_num, by norm_num,
      fun _ hOrth hNorm => cheegerLowerBound uniformKernelSymm uniformKernelNonneg hOrth hNorm,
      fun π => equivariantHebbianStepPermute π 1 1 uniformKernel fin4PolarizedAct⟩
  have hInd : ParamIndep dynLaw := fun _ _ _ h => h
  have hSpec : ∀ stance, dynLaw d0 stance →
      (1 / 2 : ℝ) * cheegerConstant uniformKernel ^ 2 ≤ spectralGap uniformKernel ∧
        spectralGap uniformKernel ≤ 2 * cheegerConstant uniformKernel ∧
        Filter.Tendsto
          (fun t => conductance (equivariantHebbianIter 1 1 uniformKernel fin4PolarizedAct t)
            fin4UpperBlock) Filter.atTop (nhds 0) := by
    intro _ _
    have hNe : (validCuts (Fin 4) uniformKernel).Nonempty := by
      refine validCutsNonemptyOfTwoPosDeg uniformKernelNonneg
        (by decide : (0 : Fin 4) ≠ 1) ?_ ?_
      · unfold deg uniformKernel; rw [Fin.sum_univ_four]; norm_num
      · unfold deg uniformKernel; rw [Fin.sum_univ_four]; norm_num
    have hTwo := twoSidedDiscreteCheeger uniformKernelSymm uniformKernelNonneg hNe
    exact ⟨hTwo.1, hTwo.2, fin4ExpanderVsEmergentBlanket.2.2.2.1⟩
  have hNoEnt : ¬ (∀ d' stance, dynLaw d' stance → Target stance) :=
    ParamIndep.cannotEntail (law := dynLaw) hInd (d := d0) (v := false) hd0
      (v₀ := false) Bool.noConfusion
  have hRefuteCert :=
    (paramIndepRefutesClosedCert hInd (d := d0) (v := true) (v₀ := false)
      (Target := Target) rfl Bool.noConfusion).2.2
  exact ⟨Dyn, dynLaw, d0, Target, hInd, hd0, Bool.noConfusion, rfl, hSpec, hNoEnt, hRefuteCert⟩

/-- Master witness packaging permutation invariance, two-sided Cheeger bounds, lazy Markov
contraction vs. slow trapping, block-free equivariant Hebbian condensation vs. constant-activity
expander preservation, thermal homogenization erasure, and dual permanent boundaries. -/
structure SpectralBlanketCheegerWitness
    (V : Type*) [Fintype V] [DecidableEq V]
    (W₀ : V → V → ℝ) (B : Finset V) (actConst actSep : V → ℝ) (κ γ φ₀ θ : ℝ) : Prop where
  conductancePermInv : ∀ π : Equiv.Perm V,
    conductance (permuteKernel π W₀) (B.map π.toEmbedding) = conductance W₀ B
  cheegerTwoSided : (1 / 2 : ℝ) * cheegerConstant W₀ ^ 2 ≤ spectralGap W₀ ∧
    spectralGap W₀ ≤ 2 * cheegerConstant W₀
  lazyMixing : ∀ (f : V → ℝ) (t : ℕ), (∑ u : V, deg W₀ u * f u = 0) →
    volNormSq W₀ (lazyIter W₀ t f) ≤
      (1 - cheegerConstant W₀ ^ 2 / 4) ^ (2 * t) * volNormSq W₀ f
  lazyTrapping : ∀ t : ℕ,
    1 - (t : ℝ) * (conductance W₀ B / 2) ≤ obsB W₀ B (lazyIter W₀ t (indSet B))
  hebbianPermEquivariant : ∀ (π : Equiv.Perm V) (act : V → ℝ),
    permuteKernel π (equivariantHebbianStep κ γ W₀ act) =
      equivariantHebbianStep κ γ (permuteKernel π W₀) (act ∘ π.symm)
  constActPreservesExpander : ∀ t : ℕ,
    IsExpander (equivariantHebbianIter κ γ W₀ actConst t) φ₀
  separatedActCondenses : Filter.Tendsto
    (fun t => conductance (equivariantHebbianIter κ γ W₀ actSep t) B) Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun t => spectralGap (equivariantHebbianIter κ γ W₀ actSep t)) Filter.atTop (nhds 0)
  thermalHomogenizationWall : ∃ T : ℕ, ∀ t ≥ T,
    IsExpander (thermalHomogenizeIter θ W₀ t) (1 / (4 * (Fintype.card V : ℝ)))
  obsBFiberSplitIff :
    FiberSplit (obsB W₀ B) (fun x => obsB W₀ B (markovStep W₀ x) = 1) ↔ 0 < conductance W₀ B
  finiteLogWall : ∀ T : ℕ,
    ¬ ExactPrefixCert kernelPrefix (fun _ => True)
      (eternalLowConductance fin4UpperBlock (1 / 10)) T
  evaluativeNonEntailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d : Dyn) (Target : Bool → Prop),
      ParamIndep dynLaw ∧ dynLaw d false ∧ ¬ Target false ∧ Target true ∧
        ¬ (∀ d' stance, dynLaw d' stance → Target stance)

/-- General master constructor for `SpectralBlanketCheegerWitness`. -/
theorem spectralBlanketCheegerMaster
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W₀ : V → V → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    (hNe : (validCuts V W₀).Nonempty) (hCheegerPos : 0 < cheegerConstant W₀)
    {φ₀ : ℝ} (hExp : IsExpander W₀ φ₀)
    {B : Finset V} (hVolB : 0 < vol W₀ B)
    (hIntraB : 0 < intraVol W₀ B) (hIntraC : 0 < intraVol W₀ Bᶜ)
    {actConst actSep : V → ℝ} (hConst : ∀ u v, actConst u = actConst v)
    {ε δ κ γ θ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hε : 0 ≤ ε) (hGap : ε < δ)
    (hSep : ActivityClusterSeparated actSep B ε δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hMeanPos : 0 < meanWeight W₀) :
    SpectralBlanketCheegerWitness V W₀ B actConst actSep κ γ φ₀ θ where
  conductancePermInv := fun π => conductancePermuteInvariant π W₀ B
  cheegerTwoSided := twoSidedDiscreteCheeger hSymm hNonneg hNe
  lazyMixing := fun f t hOrth =>
    (lazyIterCheegerExponentialMixing hSymm hNonneg hCheegerPos hOrth).1 t
  lazyTrapping := fun t => lazyIterIndSetObsBLower hSymm hNonneg hVolB t
  hebbianPermEquivariant := fun π act => equivariantHebbianStepPermute π κ γ W₀ act
  constActPreservesExpander := fun t =>
    equivariantHebbianFlowConstPreservesExpander hκ hExp (fun _ => hConst) t
  separatedActCondenses :=
    let hC := equivariantHebbianFlowCondensation hSymm hNonneg hIntraB hIntraC hκ hγ hε hGap
      (actSeq := fun _ => actSep) (fun _ => hSep)
    ⟨hC.2.2.1, hC.2.2.2.2.2.1⟩
  thermalHomogenizationWall := by
    obtain ⟨T, hT⟩ := thermalHomogenizeDestroysBlanketWall hθ0 hθ1 hNonneg hMeanPos
    exact ⟨T, fun t ht => (hT t ht).1⟩
  obsBFiberSplitIff := obsBFiberSplitIffPosConductance hSymm hNonneg hVolB
  finiteLogWall := fun T => (spectralBlanketFiniteLogWall T).2.1
  evaluativeNonEntailment := by
    obtain ⟨Dyn, dynLaw, d, Target, hInd, hd, hF, hT, _, hNoEnt, _⟩ :=
      spectralBlanketEvaluativeNonEntailment
    exact ⟨Dyn, dynLaw, d, Target, hInd, hd, hF, hT, hNoEnt⟩

/-- Non-vacuous concrete `Fin 4` instantiation of `SpectralBlanketCheegerWitness`. -/
theorem fin4SpectralBlanketCheegerWitness :
    SpectralBlanketCheegerWitness (Fin 4) uniformKernel fin4UpperBlock
      fin4ConstAct fin4PolarizedAct 1 1 (1 / 4) (1 / 2) := by
  have hM := fin4UniformBlockMetrics
  have hNe : (validCuts (Fin 4) uniformKernel).Nonempty := by
    refine validCutsNonemptyOfTwoPosDeg uniformKernelNonneg
      (by decide : (0 : Fin 4) ≠ 1) ?_ ?_
    · unfold deg uniformKernel; rw [Fin.sum_univ_four]; norm_num
    · unfold deg uniformKernel; rw [Fin.sum_univ_four]; norm_num
  have hCheegerPos : 0 < cheegerConstant uniformKernel := by
    rw [uniformKernelCheegerConstant]
    norm_num
  have hVolB : 0 < vol uniformKernel fin4UpperBlock := by
    rw [volEqIntraVolAddCutFlux, hM.1, hM.2.2]
    norm_num
  have hMeanPos : 0 < meanWeight uniformKernel := by
    rw [uniformKernelMeanWeight]
    norm_num
  have hSep : ActivityClusterSeparated fin4PolarizedAct fin4UpperBlock 0 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv
      have hu' : u.val < 2 := (Finset.mem_filter.mp hu).2
      have hv' : v.val < 2 := (Finset.mem_filter.mp hv).2
      simp [fin4PolarizedAct, hu', hv']
    · intro u hu v hv
      have hu' : ¬ u.val < 2 := by
        intro hlt
        exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
      have hv' : ¬ v.val < 2 := by
        intro hlt
        exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
      simp [fin4PolarizedAct, hu', hv']
    · intro u hu v hv
      have hu' : u.val < 2 := (Finset.mem_filter.mp hu).2
      have hv' : ¬ v.val < 2 := by
        intro hlt
        exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
      simp [fin4PolarizedAct, hu', hv']
  exact spectralBlanketCheegerMaster
    uniformKernelSymm uniformKernelNonneg hNe hCheegerPos uniformKernelIsExpander hVolB
    (by linarith [hM.1]) (by linarith [hM.2.1]) (fun _ _ => rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hSep
    (by norm_num) (by norm_num) hMeanPos

end ConcreteAndDualBoundaries

end Dao.Analysis.Dynamics.SpectralBlanketCheeger
