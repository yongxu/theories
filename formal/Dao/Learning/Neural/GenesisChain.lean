import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Analysis.Dynamics.SpectralBlanketCheeger
import Dao.Learning.Neural.SymmetrySplittingDynamics
import Dao.Learning.Neural.NonlinearSpectralDiscovery
import Dao.Learning.Neural.CompressionAndGrokking
import Mathlib.Tactic

/-!
# Unified Genesis Mechanism Chain: Symmetry Breaking, Spectral Discovery, and Cheeger Blanket Condensation

Connects endogenous nonlinear symmetry breaking (`Dao.Learning.Neural.SymmetrySplittingDynamics`),
coordinate-free second-order spectral discovery and finite-sample tracking
(`Dao.Learning.Neural.NonlinearSpectralDiscovery`), weight-decay margin retention
(`Dao.Learning.Neural.CompressionAndGrokking`), and block-free equivariant Hebbian spectral
blanket condensation (`Dao.Analysis.Dynamics.SpectralBlanketCheeger`) with
`Dao.Core.Kernel.{Observation,FiniteLog,Boundaries,Openness}` and
`Dao.Core.Structure.OpenCarrierDynamics`.

**Main theorem.** `symmetryBreakDrivesEquivariantBlanketCondensation`: feeds the exact nonlinear
two-unit symmetry-breaking trajectory `nlTraj` directly into the block-free equivariant Hebbian
updater on a four-vertex symmetric coupling graph, proving a sharp phase transition between
sub-threshold endogenous spectral blanket condensation (driven quantitatively by the upstream
separation `ε`) and perpetual expander locking under either unbroken diagonal symmetry or
super-threshold decay (`γ > 1`).

**Main theorem.** `spectralDiscoveryToTrackingChain`: chains coordinate-free isotropic bilinear
Stein recovery (`secondOrderSteinBilinearOfIsotropic4`), Chebyshev finite-sample concentration
(`finiteSampleChebyshevNCrit`) into perturbed Rayleigh-gap survival
(`rayleighGapSurvivesOfTwoMulPerturbLt`), moving-target tracking viability
(`feasibleTrackingCorridorHalfMargin`), weight-decay margin retention, and vocabulary/probe
split resolution (`refinementResolvesSplitIff`, `openByProbeHealsSplit`).

**Main theorem.** `tripleNoFreeGenesisWalls`: unifies the three quantitative ceilings against
free genesis—(1) diagonal symmetry and zero-curvature walls, (2) finite-order cubic blindness,
exponential hypercube Le Cam sample floor, and moving-target drift/reserve squeeze, and
(3) expander and thermal homogenization walls—together with the permanent finite-prefix and
normative non-entailment boundaries.

**Main theorem.** `genesisChainConcreteWitness`: exhibits a non-vacuous concrete instantiation on
`Fin 4` uniform coupling, exact nonlinear two-unit dynamics, the 9-point 2D isotropic Gaussian
cubature, and the 8-point 3D Rademacher separation and degree-3 wall.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Inputs (explicit degrees of freedom):** private symmetry-breaking perturbation `w₀ 0 ≠ w₀ 1`
  together with sub-threshold nonlinear curvature (`0 ≤ γ < 1`), or 4th-order isotropic sampling
  above the Chebyshev sample floor `N ≥ N_crit` with bounded drift `v * k ≤ gapMargin / 2`. Note that
  `hpriv : w₀ 0 ≠ w₀ 1` already separates `NonzeroInput` qualitatively at `t = 0` (`unitSpread w₀`);
  the substantive contribution of `nlTraj` is quantitative amplitude amplification to `≥ ε`.
- **Readout coupling transparency (narrowed):** `pairIdx : Fin 4 → Fin 2` is a fixed
  two-unit-to-four-vertex activity readout map that hardcodes the 2-block partition
  `fin4UpperBlock = {0, 1}` (mapping `{0, 1} ↦ 0`, `{2, 3} ↦ 1`) into the readout feeding the
  Hebbian rule. While `equivariantHebbianStep` and `equivariantHebbianFlow` themselves take no
  block parameter, commute with every permutation in `Equiv.Perm (Fin 4)`, and lock every diagonal
  trajectory at its initial expander lower bound, the partition structure itself enters via `pairIdx`.
- **Costs and limits:** losing any single prerequisite hits the corresponding ceiling in
  `tripleNoFreeGenesisWalls`. Finite prefixes never certify eternal persistence, dynamics alone
  never entails normative choices, and these formal models do not close empirical genesis on
  external worlds.
-/

namespace Dao.Learning.Neural.GenesisChain

open scoped BigOperators Topology
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Dynamics.ContractionAndTracking
open Dao.Analysis.Dynamics.SpectralBlanketCheeger
open Dao.Learning.Neural.SymmetrySplitting
open Dao.Learning.Neural.SymmetrySplittingDynamics
open Dao.Learning.Neural.NonlinearSpectralDiscovery
open Dao.Learning.Neural.CompressionAndGrokking

/-! ## 1. Direct Activity Readout Coupling from Nonlinear 2-Unit Dynamics to `Fin 4` Hebbian Flow -/

/-- Fixed two-unit-to-four-vertex readout index mapping `{0, 1} ↦ 0` and `{2, 3} ↦ 1`.
This hardcodes the 2-block partition `fin4UpperBlock = {0, 1}` into the activity readout coupling
the two symmetric neural units to the four-vertex graph, even though `equivariantHebbianStep` and
`equivariantHebbianFlow` themselves accept no explicit block parameter `B`. -/
def pairIdx (v : Fin 4) : Fin 2 :=
  if v.val < 2 then 0 else 1

/-- Vertex activity profile on `Fin 4` induced by a 2-unit neural weight vector `w : Fin 2 → ℝ`. -/
def unitActivity (w : Fin 2 → ℝ) (v : Fin 4) : ℝ :=
  w (pairIdx v)

theorem unitActivityConstOfOnDiagonal {w : Fin 2 → ℝ} (hDiag : OnDiagonal w) :
    ∀ u v : Fin 4, unitActivity w u = unitActivity w v := by
  intro u v
  exact hDiag (pairIdx u) (pairIdx v)

theorem unitActivityTwoValued (w : Fin 2 → ℝ) (u : Fin 4) :
    unitActivity w u = w 0 ∨ unitActivity w u = w 1 := by
  unfold unitActivity pairIdx
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem unitActivityLevelSetEq {w : Fin 2 → ℝ} (hNe : w 0 ≠ w 1) :
    activityLevelSet (unitActivity w) (w 0) = fin4UpperBlock := by
  ext u
  simp only [activityLevelSet, fin4UpperBlock, unitActivity, pairIdx, Finset.mem_filter,
    Finset.mem_univ, true_and]
  split_ifs with h
  · simp [h]
  · simp [h, hNe.symm]

theorem unitActivityClusterSeparated {w : Fin 2 → ℝ} {ε : ℝ} (hSep : ε ≤ |w 0 - w 1|) :
    ActivityClusterSeparated (unitActivity w) fin4UpperBlock 0 ε := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    have hu' : u.val < 2 := (Finset.mem_filter.mp hu).2
    have hv' : v.val < 2 := (Finset.mem_filter.mp hv).2
    simp [unitActivity, pairIdx, hu', hv']
  · intro u hu v hv
    have hu' : ¬ u.val < 2 := by
      intro hlt
      exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
    have hv' : ¬ v.val < 2 := by
      intro hlt
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
    simp [unitActivity, pairIdx, hu', hv']
  · intro u hu v hv
    have hu' : u.val < 2 := (Finset.mem_filter.mp hu).2
    have hv' : ¬ v.val < 2 := by
      intro hlt
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
    simpa [unitActivity, pairIdx, hu', hv'] using hSep

theorem unitActivityDiffSqLe (w : Fin 2 → ℝ) (u v : Fin 4) :
    (unitActivity w u - unitActivity w v) ^ 2 ≤ (w 0 - w 1) ^ 2 := by
  unfold unitActivity pairIdx
  split_ifs
  · simp [sq_nonneg]
  · exact le_refl _
  · have hEq : (w 1 - w 0) ^ 2 = (w 0 - w 1) ^ 2 := by ring
    rw [hEq]
  · simp [sq_nonneg]

/-! ## 2. Super-Threshold (`γ > 1`) Live Coupled Flow Preserves Uniform Expander Lower Bound -/

private theorem equivariantHebbianFlowUpper {V : Type*} {κ γH : ℝ}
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

private theorem equivariantHebbianFlowLowerExp {V : Type*} {κ γH : ℝ}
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
    have hStepNonneg : 0 ≤ κ * Real.exp (-(γH * b k)) :=
      mul_nonneg hκ.le (Real.exp_pos _).le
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

/-- **Super-threshold (`γ > 1`) live coupled flow remains a uniform expander forever:**
even with nonzero initial private perturbation `w₀ 0 ≠ w₀ 1`, once decay exceeds threshold
(`1 < γ`), `nlCollapseAboveThreshold` shrinks `(w_t 0 - w_t 1)^2` geometrically at rate
`r^2 = (1 - η * (γ - 1))^2 < 1`, so the cumulative cross-cut Hebbian attenuation is bounded
uniformly for all `T : ℕ` by `exp (γH * (w₀ 0 - w₀ 1)^2 / (1 - r^2))`. Consequently the live
coupled `equivariantHebbianFlow` remains a strict `c * φ₀`-expander forever and never condenses
a low-leakage spectral blanket. -/
theorem equivariantHebbianFlowCollapsingExpanderFloor
    {γ η B : ℝ} (hγ : 1 < γ) (hη : 0 < η) (hstab : η * (γ + 1 + B) ≤ 1)
    {w₀ : Fin 2 → ℝ} (hB : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ B)
    {W₀ : Fin 4 → Fin 4 → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀) (hExp : IsExpander W₀ φ₀)
    {κ γH : ℝ} (hκ : 0 < κ) (hγH : 0 ≤ γH) :
    let r := 1 - η * (γ - 1)
    let c := Real.exp (-(γH * (w₀ 0 - w₀ 1) ^ 2 / (1 - r ^ 2)))
    let actSeq : ℕ → Fin 4 → ℝ := fun t => unitActivity (nlTraj γ η w₀ t)
    0 < c ∧
    ∀ T : ℕ, IsExpander (equivariantHebbianFlow κ γH W₀ actSeq T) (c * φ₀) := by
  intro r c actSeq
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    nlinarith
  have hr1 : r < 1 := by
    dsimp only [r]
    nlinarith
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have h1mr2_pos : 0 < 1 - r ^ 2 := by linarith
  have hcPos : 0 < c := Real.exp_pos _
  refine ⟨hcPos, fun T S hS hSc => ?_⟩
  let b : ℕ → ℝ := fun t => (r ^ 2) ^ t * (w₀ 0 - w₀ 1) ^ 2
  have hb : ∀ t u v, (actSeq t u - actSeq t v) ^ 2 ≤ b t := by
    intro t u v
    have hDiff := (nlCollapseAboveThreshold hγ hη hstab hB t).2
    have hSq1 : (actSeq t u - actSeq t v) ^ 2 ≤ (nlTraj γ η w₀ t 0 - nlTraj γ η w₀ t 1) ^ 2 :=
      unitActivityDiffSqLe (nlTraj γ η w₀ t) u v
    have hSq2 : (nlTraj γ η w₀ t 0 - nlTraj γ η w₀ t 1) ^ 2 ≤
        (r ^ t * |w₀ 0 - w₀ 1|) ^ 2 := by
      rw [← sq_abs (nlTraj γ η w₀ t 0 - nlTraj γ η w₀ t 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hDiff 2
    have hEq : (r ^ t * |w₀ 0 - w₀ 1|) ^ 2 = b t := by
      dsimp only [b]
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm t 2, pow_mul]
    linarith
  have hGeomLe : ∑ t ∈ Finset.range T, b t ≤ (w₀ 0 - w₀ 1) ^ 2 / (1 - r ^ 2) := by
    have hFactor : ∑ t ∈ Finset.range T, b t =
        (∑ t ∈ Finset.range T, (r ^ 2) ^ t) * (w₀ 0 - w₀ 1) ^ 2 := by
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
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr2_nn T]) h1mr2_pos.le
    calc
      ((r ^ 2) ^ T - 1) / (r ^ 2 - 1) * (w₀ 0 - w₀ 1) ^ 2
          ≤ (1 / (1 - r ^ 2)) * (w₀ 0 - w₀ 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hFrac (sq_nonneg _)
      _ = (w₀ 0 - w₀ 1) ^ 2 / (1 - r ^ 2) := by ring
  have hcLeExp : c ≤ Real.exp (-(γH * ∑ t ∈ Finset.range T, b t)) := by
    apply Real.exp_le_exp.mpr
    have hMul : γH * ∑ t ∈ Finset.range T, b t ≤ γH * ((w₀ 0 - w₀ 1) ^ 2 / (1 - r ^ 2)) :=
      mul_le_mul_of_nonneg_left hGeomLe hγH
    have hEq : γH * ((w₀ 0 - w₀ 1) ^ 2 / (1 - r ^ 2)) = γH * (w₀ 0 - w₀ 1) ^ 2 / (1 - r ^ 2) := by
      ring
    linarith
  have hPointLow : ∀ u v : Fin 4,
      c * κ ^ T * W₀ u v ≤ equivariantHebbianFlow κ γH W₀ actSeq T u v := by
    intro u v
    have hL := equivariantHebbianFlowLowerExp hκ hγH hNonneg actSeq b hb T u v
    have hM : c * κ ^ T * W₀ u v ≤
        κ ^ T * Real.exp (-(γH * ∑ t ∈ Finset.range T, b t)) * W₀ u v := by
      have h1 : c * κ ^ T ≤ κ ^ T * Real.exp (-(γH * ∑ t ∈ Finset.range T, b t)) := by
        rw [mul_comm (κ ^ T)]
        exact mul_le_mul_of_nonneg_right hcLeExp (pow_nonneg hκ.le T)
      exact mul_le_mul_of_nonneg_right h1 (hNonneg u v)
    exact le_trans hM hL
  have hPointUp : ∀ u v : Fin 4,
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

/-! ## 3. End-to-End Cross-Module Phase Transition: Symmetry Breaking -> Equivariant Blanket Condensation -/

/-- **End-to-End Cross-Module Composition (`symmetryBreakDrivesEquivariantBlanketCondensation`):**
feeds the exact nonlinear 2-unit symmetry-breaking trajectory `nlTraj` directly into the
block-free permutation-equivariant Hebbian plasticity rule (`equivariantHebbianIter` and live
un-frozen `equivariantHebbianFlow`) on any symmetric non-negative `Fin 4` expander `W₀`:

1. **Positive branch (`0 ≤ γ < 1`, `0 < η ≤ 1/4`, basin + `w₀ 0 ≠ w₀ 1`):**
   - Exact nonlinear GD separates `|w_t 0 - w_t 1| ≥ ε` by `T_nl = nlEscapeSteps γ η ε |nlHalfDiff w₀|`,
     breaking `FiberSplit` of `unitSpread` across the entire diagonal into `Observation.Closed`
     separation of `NonzeroInput` (and supplying an explicit `OpenCarrierDynamics.VocabRefinement`
     with exact decoder);
   - Both the snapshot iteration `equivariantHebbianIter κ γH W₀ (unitActivity w_t)` (on its
     activity-induced level set `B_t = activityLevelSet (unitActivity w_t) (w_t 0)`) and the live
     un-frozen post-escape flow `equivariantHebbianFlow κ γH W₀ (fun s => unitActivity (nlTraj γ η w₀ (T_nl + s)))`
     condense `conductance`, `cheegerConstant`, and `spectralGap` exponentially to `0` at the
     upstream-governed rate `(1 / (1 + γH * ε^2))^s`.
2. **Negative branch A (zero private perturbation `OnDiagonal wDiag`, even when `0 ≤ γ < 1`):**
   - `nlTraj` remains trapped on the diagonal forever, `unitActivity` stays constant on `Fin 4`,
     and `equivariantHebbianFlow` preserves `IsExpander W₀ φ₀` forever (no blanket condensation).
3. **Negative branch B (super-threshold decay `1 < γ'`, even with `w₀ 0 ≠ w₀ 1`):**
   - `nlTraj` collapses back toward the diagonal exponentially, and the live coupled
     `equivariantHebbianFlow` obeys the uniform expander floor
     `IsExpander (W_T) (exp (-γH * (w₀ 0 - w₀ 1)^2 / (1 - (1 - η' * (γ' - 1))^2)) * φ₀)`
     for all `T : ℕ` (no blanket condensation). -/
theorem symmetryBreakDrivesEquivariantBlanketCondensation
    {W₀ : Fin 4 → Fin 4 → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀) (hExp : IsExpander W₀ φ₀)
    (hIntraA : 0 < intraVol W₀ fin4UpperBlock)
    (hIntraB : 0 < intraVol W₀ fin4UpperBlockᶜ)
    {κ γH : ℝ} (hκ : 0 < κ) (hγH : 0 < γH)
    {γ η ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    {w₀ : Fin 2 → ℝ} (hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) (hpriv : w₀ 0 ≠ w₀ 1)
    (hε : 0 < ε) (hε_lt : (ε / 2) ^ 2 < 1 - γ)
    {t : ℕ} (ht : nlEscapeSteps γ η ε |nlHalfDiff w₀| ≤ t)
    {wDiag : Fin 2 → ℝ} (hDiag : OnDiagonal wDiag) (hDiagBasin : nlMean wDiag ^ 2 ≤ 1 - γ)
    {γ' η' B : ℝ} (hγ' : 1 < γ') (hη' : 0 < η') (hstab' : η' * (γ' + 1 + B) ≤ 1)
    (hB : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ B) :
    let T_nl := nlEscapeSteps γ η ε |nlHalfDiff w₀|
    let w_t := nlTraj γ η w₀ t
    let act_t := unitActivity w_t
    let B_t := activityLevelSet act_t (w_t 0)
    let liveActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ η w₀ (T_nl + s))
    let diagActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ η wDiag s)
    let collapseActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ' η' w₀ s)
    let r' := 1 - η' * (γ' - 1)
    let c' := Real.exp (-(γH * (w₀ 0 - w₀ 1) ^ 2 / (1 - r' ^ 2)))
    -- Positive branch: nonlinear separation -> VocabRefinement + snapshot & live-flow condensation
    (ε ≤ |w_t 0 - w_t 1| ∧
     w_t 0 ≠ w_t 1 ∧
     B_t = fin4UpperBlock ∧
     (∀ wD : Fin 2 → ℝ, OnDiagonal wD → FiberSplit (unitSpread wD) NonzeroInput) ∧
     Closed (fun x y => unitSpread w_t x = unitSpread w_t y) NonzeroInput ∧
     (∃ v : VocabRefinement ℝ ℝ (ℝ × ℝ),
        v.qOld = unitSpread wDiag ∧
        v.qNew = (fun x => (unitSpread wDiag x, unitSpread w_t x)) ∧
        FiberSplit v.qOld NonzeroInput ∧
        ¬ FiberSplit v.qNew NonzeroInput ∧
        ∃ dec : ℝ × ℝ → Prop, ∀ x, NonzeroInput x ↔ dec (v.qNew x)) ∧
     (∀ s : ℕ,
        conductance (equivariantHebbianIter κ γH W₀ act_t s) B_t ≤
          (cutFlux W₀ B_t / intraVol W₀ B_t) * (1 / (1 + γH * ε ^ 2)) ^ s) ∧
     Filter.Tendsto (fun s => conductance (equivariantHebbianIter κ γH W₀ act_t s) B_t)
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun s => cheegerConstant (equivariantHebbianIter κ γH W₀ act_t s))
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun s => spectralGap (equivariantHebbianIter κ γH W₀ act_t s))
       Filter.atTop (nhds 0) ∧
     (∀ s : ℕ,
        conductance (equivariantHebbianFlow κ γH W₀ liveActSeq s) fin4UpperBlock ≤
          (cutFlux W₀ fin4UpperBlock / intraVol W₀ fin4UpperBlock) *
            (1 / (1 + γH * ε ^ 2)) ^ s) ∧
     Filter.Tendsto (fun s => conductance (equivariantHebbianFlow κ γH W₀ liveActSeq s) fin4UpperBlock)
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun s => cheegerConstant (equivariantHebbianFlow κ γH W₀ liveActSeq s))
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun s => spectralGap (equivariantHebbianFlow κ γH W₀ liveActSeq s))
       Filter.atTop (nhds 0)) ∧
    -- Negative branch A: diagonal symmetry locks expander forever
    ((∀ s : ℕ, OnDiagonal (nlTraj γ η wDiag s)) ∧
     (∀ s : ℕ, IsExpander (equivariantHebbianFlow κ γH W₀ diagActSeq s) φ₀)) ∧
    -- Negative branch B: super-threshold decay locks uniform expander floor forever
    (0 < c' ∧
     ∀ T : ℕ, IsExpander (equivariantHebbianFlow κ γH W₀ collapseActSeq T) (c' * φ₀)) := by
  dsimp only
  set T_nl := nlEscapeSteps γ η ε |nlHalfDiff w₀|
  set w_t := nlTraj γ η w₀ t
  set act_t := unitActivity w_t
  set B_t := activityLevelSet act_t (w_t 0)
  set liveActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ η w₀ (T_nl + s))
  set diagActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ η wDiag s)
  set collapseActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ' η' w₀ s)
  have hSep : ε ≤ |w_t 0 - w_t 1| :=
    nlBreakingFiniteSeparation hγ0 hγ1 hη0 hη1 hbasin hpriv hε hε_lt t ht
  have hNe : w_t 0 ≠ w_t 1 := by
    intro hEq
    rw [hEq, sub_self, abs_zero] at hSep
    linarith
  have hBtEq : B_t = fin4UpperBlock := unitActivityLevelSetEq hNe
  have hBreak := nlSplittingBreaksClosedInputIntrinsic hγ0 hγ1 hη0 hη1 hbasin hpriv hε hε_lt ht
  have hClosedWt : Closed (fun x y => unitSpread w_t x = unitSpread w_t y) NonzeroInput :=
    hBreak.2.2.2.2.1
  have hVocab :
      ∃ v : VocabRefinement ℝ ℝ (ℝ × ℝ),
        v.qOld = unitSpread wDiag ∧
        v.qNew = (fun x => (unitSpread wDiag x, unitSpread w_t x)) ∧
        FiberSplit v.qOld NonzeroInput ∧
        ¬ FiberSplit v.qNew NonzeroInput ∧
        ∃ dec : ℝ × ℝ → Prop, ∀ x, NonzeroInput x ↔ dec (v.qNew x) := by
    let v : VocabRefinement ℝ ℝ (ℝ × ℝ) :=
      { qOld := unitSpread wDiag
        qNew := fun x => (unitSpread wDiag x, unitSpread w_t x)
        coarsen := Prod.fst
        factor := fun _ => rfl }
    have hOldSplit : FiberSplit v.qOld NonzeroInput := (hBreak.2.2.1 wDiag hDiag).1
    have hNewNoSplit : ¬ FiberSplit v.qNew NonzeroInput := by
      rintro ⟨x, y, hPairEq, hx, hny⟩
      have hSnd : unitSpread w_t x = unitSpread w_t y := congrArg Prod.snd hPairEq
      exact hny (hClosedWt x hx y hSnd)
    have hDec := (refinementResolvesSplitIff v NonzeroInput (fun _ h => Classical.byContradiction h)).mp
      hNewNoSplit
    exact ⟨v, rfl, rfl, hOldSplit, hNewNoSplit, hDec⟩
  have hSnapCond := equivariantHebbianIterTwoValuedCondensation hSymm hNonneg hNe
    (unitActivityTwoValued w_t)
    (by rw [unitActivityLevelSetEq hNe]; exact hIntraA)
    (by rw [unitActivityLevelSetEq hNe]; exact hIntraB)
    hκ hγH
  have hSnapRate : ∀ s : ℕ,
      conductance (equivariantHebbianIter κ γH W₀ act_t s) B_t ≤
        (cutFlux W₀ B_t / intraVol W₀ B_t) * (1 / (1 + γH * ε ^ 2)) ^ s := by
    intro s
    have h1 := hSnapCond.1 s
    have hSqLe : ε ^ 2 ≤ (w_t 0 - w_t 1) ^ 2 := by
      rw [← sq_abs (w_t 0 - w_t 1)]
      exact pow_le_pow_left₀ hε.le hSep 2
    have hDenPos : 0 < 1 + γH * ε ^ 2 := by nlinarith [sq_nonneg ε]
    have hBaseLe : 1 / (1 + γH * (w_t 0 - w_t 1) ^ 2) ≤ 1 / (1 + γH * ε ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one hDenPos (by nlinarith)
    have hBaseNN : 0 ≤ 1 / (1 + γH * (w_t 0 - w_t 1) ^ 2) := by
      have hP : 0 < 1 + γH * (w_t 0 - w_t 1) ^ 2 := by nlinarith [sq_nonneg (w_t 0 - w_t 1)]
      exact div_nonneg zero_le_one hP.le
    have hPowLe : (1 / (1 + γH * (w_t 0 - w_t 1) ^ 2)) ^ s ≤ (1 / (1 + γH * ε ^ 2)) ^ s :=
      pow_le_pow_left₀ hBaseNN hBaseLe s
    have hCoeffNN : 0 ≤ cutFlux W₀ B_t / intraVol W₀ B_t := by
      have hIntraPos : 0 < intraVol W₀ B_t := by rw [hBtEq]; exact hIntraA
      exact div_nonneg (cutFluxNonneg hNonneg B_t) hIntraPos.le
    exact le_trans h1 (mul_le_mul_of_nonneg_left hPowLe hCoeffNN)
  have hLiveSep : ∀ s : ℕ, ActivityClusterSeparated (liveActSeq s) fin4UpperBlock 0 ε := by
    intro s
    exact unitActivityClusterSeparated
      (nlBreakingFiniteSeparation hγ0 hγ1 hη0 hη1 hbasin hpriv hε hε_lt (T_nl + s)
        (Nat.le_add_right T_nl s))
  have hLiveCond := equivariantHebbianFlowCondensation hSymm hNonneg hIntraA hIntraB
    hκ hγH (le_refl 0) hε hLiveSep
  have hLiveRate : ∀ s : ℕ,
      conductance (equivariantHebbianFlow κ γH W₀ liveActSeq s) fin4UpperBlock ≤
        (cutFlux W₀ fin4UpperBlock / intraVol W₀ fin4UpperBlock) *
          (1 / (1 + γH * ε ^ 2)) ^ s := by
    intro s
    have h := hLiveCond.2.1 s
    have hSimp : (1 + γH * (0 : ℝ) ^ 2) / (1 + γH * ε ^ 2) = 1 / (1 + γH * ε ^ 2) := by ring
    simpa [hSimp] using h
  have hDiagAll : ∀ s : ℕ, OnDiagonal (nlTraj γ η wDiag s) :=
    fun s => (nlDiagonalTrapsEvenBelowThreshold hγ0 hγ1 hη0 hη1 hDiag hDiagBasin s).1
  have hDiagConst : ∀ s u v, diagActSeq s u = diagActSeq s v :=
    fun s u v => unitActivityConstOfOnDiagonal (hDiagAll s) u v
  have hDiagExp : ∀ s : ℕ, IsExpander (equivariantHebbianFlow κ γH W₀ diagActSeq s) φ₀ :=
    fun s => equivariantHebbianFlowConstPreservesExpander hκ hExp hDiagConst s
  have hCollapse := equivariantHebbianFlowCollapsingExpanderFloor
    hγ' hη' hstab' hB hNonneg hφ₀ hExp hκ hγH.le
  refine ⟨⟨hSep, hNe, hBtEq, fun wD hD => (hBreak.2.2.1 wD hD).1, hClosedWt, hVocab,
    hSnapRate, hSnapCond.2.1, hSnapCond.2.2.1, hSnapCond.2.2.2,
    hLiveRate, hLiveCond.2.2.1, hLiveCond.2.2.2.2.1, hLiveCond.2.2.2.2.2.1⟩,
    ⟨hDiagAll, hDiagExp⟩, hCollapse⟩

/-! ## 4. Rotation-Invariant Spectral Discovery -> Sample Concentration -> Tracking & Probe Healing -/

/-- **Spectral Discovery to Feasible Tracking Chain (`spectralDiscoveryToTrackingChain`):**
unifies the positive spectral discovery, finite-sample concentration, moving-target tracking,
weight-decay margin retention, and open-probe split-healing chain:
1. On any 4th-order isotropic law `L` (`IsIsotropic4Law L`), `secondOrderStein` recovers the
   exact coordinate-free rank-2 operator `steinRank2Op γ (wPlusOf u₁ u₂) (wMinusOf u₁ u₂)` for
   arbitrary directions `(u₁, u₂)` with zero axis menu.
2. When finite samples satisfy `nCritFrob sigmaSq gap delta ≤ N` (`delta < 1`), Chebyshev
   concentration (`finiteSampleChebyshevNCrit`) guarantees a positive-weight realization `ω`
   with `2 * ‖errN ω‖_F < gap`, which directly feeds `rayleighGapSurvivesOfTwoMulPerturbLt`
   to preserve the population Rayleigh ordering `(u, v)` with margin `≥ gap - 2 * ‖errN ω‖_F`.
3. Under `v * k ≤ gapMargin / 2`, `nCritTrack η σEst gapMargin ≤ NTrack`, and
   `contractRate μ L_s η ≤ 1 / 4`, `feasibleTrackingCorridorHalfMargin` certifies eternal
   `ViabilityKernel` and `Gfp` invariance for moving-target tracking.
4. Under decoupled weight decay (`weightDecayThreeFactsGivenQuotient`), zero-gradient spurious
   weights decay geometrically while persistently supported signal directions keep their margin.
5. Any `DynamicFiberSplit` healed by `openByProbe` closes the split on the flagged class
   (`openByProbeHealsSplit`) and breaks `SealingConstraint` (`openByProbeBreaksSealing`). -/
theorem spectralDiscoveryToTrackingChain
    {ΩS : Type} [Fintype ΩS] {d : ℕ}
    {L : SymmetricLaw ΩS d} (hIso : IsIsotropic4Law L)
    (γS : ℝ) (u₁ u₂ : Fin d → ℝ)
    {ΩE : Type*} [Fintype ΩE]
    (μDist : FinDist ΩE) (errN : ΩE → Fin d → Fin d → ℝ)
    {sigmaSq gap delta : ℝ} {NS : ℕ}
    (hGap : 0 < gap) (hDelta0 : 0 < delta) (hDelta1 : delta < 1) (hNS : 0 < NS)
    (hVarBound : expectVal μDist (fun ω => frobSqNorm (errN ω)) ≤ sigmaSq / (NS : ℝ))
    (hSampleGe : nCritFrob sigmaSq gap delta ≤ (NS : ℝ))
    (M : Fin d → Fin d → ℝ) {uTop vBot : Fin d → ℝ}
    (huTop : eucSqNorm uTop = 1) (hvBot : eucSqNorm vBot = 1)
    (hPopSep : rayleighForm M vBot + gap ≤ rayleighForm M uTop)
    {μS Ls ηT σEst gapMargin vDrift : ℝ} {NTrack kTrack : ℕ}
    (hμL : μS ≤ Ls) (hηT : 0 ≤ ηT) (hσEst : 0 ≤ σEst) (hMargin : 0 < gapMargin)
    (hRate : contractRate μS Ls ηT ≤ 1 / 4)
    (hNTrackPos : 1 ≤ NTrack) (hNTrackCrit : nCritTrack ηT σEst gapMargin ≤ (NTrack : ℝ))
    (hDrift : vDrift * (kTrack : ℝ) ≤ gapMargin / 2)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, IsStarCocoercive μS Ls (gradAt wStar) wStar)
    {ηWD lamWD qMin : ℝ} (hηWD : 0 < ηWD) (hlamWD : 0 < lamWD) (hProdWD : ηWD * lamWD < 1)
    (wSpur0 wSym0 u_q : Fin d → ℝ)
    (hInitWD : qMin / lamWD ≤ vecDot u_q wSym0)
    (gSym : ℕ → Fin d → ℝ) (hgWD : ∀ t : ℕ, qMin ≤ vecDot u_q (gSym t))
    {O : OntologyStage} (split : DynamicFiberSplit O)
    (inSplitClass : O.Obs → Bool) (hIn : inSplitClass (O.obs split.stateA) = true) :
    -- (1) Coordinate-free 2nd-order bilinear recovery
    secondOrderStein L (bilinearInteraction γS u₁ u₂) =
      steinRank2Op γS (wPlusOf u₁ u₂) (wMinusOf u₁ u₂) ∧
    -- (2) Finite-sample Chebyshev tail -> perturbed Rayleigh gap survival on a good realization
    (probOf μDist (fun ω => gap / 2 ≤ frobNorm (errN ω)) ≤ delta ∧
     ∃ ω : ΩE, 0 < μDist.w ω ∧ 2 * frobNorm (errN ω) < gap ∧
       rayleighForm (matAdd M (errN ω)) vBot < rayleighForm (matAdd M (errN ω)) uTop ∧
       gap - 2 * frobNorm (errN ω) ≤
         rayleighForm (matAdd M (errN ω)) uTop - rayleighForm (matAdd M (errN ω)) vBot) ∧
    -- (3) Feasible moving-target tracking corridor
    TrackingCorridorWitness gradAt ηT σEst gapMargin vDrift NTrack kTrack ∧
    -- (4) Weight-decay spurious stripping and signal margin viability
    (Filter.Tendsto (fun t => vecSqNorm (wdTraj ηWD lamWD wSpur0 (fun _ => 0) t))
       Filter.atTop (nhds 0) ∧
     ∀ t : ℕ, qMin / lamWD ≤ vecDot u_q (wdTraj ηWD lamWD wSym0 gSym t)) ∧
    -- (5) Open-probe dimension extension heals split and breaks sealing
    (¬ SealingConstraint (openByProbe split inSplitClass hIn).base ∧
     ∀ s₁ s₂ : O.State,
       inSplitClass (O.obs s₁) = true → inSplitClass (O.obs s₂) = true →
       (probeStage O inSplitClass).obs ((openByProbe split inSplitClass hIn).embedState s₁) =
         (probeStage O inSplitClass).obs ((openByProbe split inSplitClass hIn).embedState s₂) →
       (O.live split.splitCtx s₁ ↔ O.live split.splitCtx s₂)) := by
  have hStein := secondOrderSteinBilinearOfIsotropic4 hIso γS u₁ u₂
  have hCheb := finiteSampleChebyshevNCrit μDist errN hGap hDelta0 hNS hVarBound hSampleGe
  obtain ⟨ω, hωPos, hωPert⟩ := hCheb.goodRealizationExists hDelta1
  have hRay := rayleighGapSurvivesOfTwoMulPerturbLt M (errN ω) huTop hvBot hPopSep hωPert
  have hTrack := feasibleTrackingCorridorHalfMargin hμL hηT hσEst hMargin hRate
    hNTrackPos hNTrackCrit hDrift gradAt hcoco
  have hWD := weightDecayThreeFactsGivenQuotient hηWD hlamWD hProdWD
    wSpur0 wSpur0 wSym0 u_q hInitWD gSym hgWD
    (fun _ : Bool => ()) (fun b => b = true)
    ⟨true, false, rfl, rfl, Bool.noConfusion⟩ (fun _ => True)
  refine ⟨hStein, ⟨hCheb.chebyshevTailLeDelta, ⟨ω, hωPos, hωPert, hRay.1, hRay.2⟩⟩, hTrack,
    ⟨hWD.2.2.1.2.1, hWD.2.2.1.2.2.1⟩,
    ⟨openByProbeBreaksSealing split inSplitClass hIn,
     fun s₁ s₂ h₁ h₂ hEq => openByProbeHealsSplit split inSplitClass hIn h₁ h₂ hEq⟩⟩

/-! ## 5. Triple No-Free-Genesis Walls and Permanent Dual Boundaries -/

/-- Unified witness of the three quantitative ceilings against free genesis plus the permanent
finite-log (`FiniteLog`) and descriptive-normative (`Boundaries.ParamIndep`) boundaries. -/
structure TripleNoFreeGenesisWalls
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m dH : ℕ}
    (B_op R_op : V →ₗ[ℝ] V) (γC ηC : ℝ) (u_star : V) (w₀C : Fin m → V)
    (γN ηN : ℝ) (wDiag : Fin 2 → ℝ)
    (obs : Finset (Fin dH → Bool)) (δH εH : ℝ)
    (vDrift gapMargin inflow maintDraw probeDraw reserve₀ floor : ℝ)
    {VG : Type*} [Fintype VG] [DecidableEq VG]
    (W₀ : VG → VG → ℝ) (φ₀ θ : ℝ) : Prop where
  -- Wall 1: No private symmetry breaking / no curvature
  diagonalTrapsEvenBelowThreshold :
    ∀ t : ℕ, OnDiagonal (nlTraj γN ηN wDiag t) ∧
      |nlTraj γN ηN wDiag t 0 - nlTraj γN ηN wDiag t 1| = 0
  noCurvatureNoBreak :
    ¬ Breaks (0 : LinearMap.BilinForm ℝ V) (toBilin R_op) γC ∧
    ∀ (i j : Fin m) (t : ℕ),
      ‖traj (gdStepQuad B_op B_op R_op γC ηC u_star) w₀C t i -
        traj (gdStepQuad B_op B_op R_op γC ηC u_star) w₀C t j‖ ≤ ‖w₀C i - w₀C j‖
  -- Wall 2: Finite-order blindness, exponential hypercube sample floor, and drift/reserve squeeze
  cubicOrder2Blind :
    ∀ (γ₃ : ℝ) (a b c : Fin 3 → ℝ),
      secondOrderStein rademacher3Law (cubicInteraction γ₃ a b c) = 0 ∧
      frobSqNorm (secondOrderStein rademacher3Law (cubicInteraction γ₃ a b c)) = 0
  hypercubeLeCamFloor : HypercubeLeCamFloorWitness dH obs δH εH
  probeDriftSqueeze :
    ∀ k : ℕ,
      (∃ t : ℕ, cycleReserve reserve₀ inflow maintDraw probeDraw k t < floor) ∨
      (gapMargin < vDrift * (k : ℝ) ∧ DriftOutrunWitness vDrift gapMargin k)
  -- Wall 3: Expander no-low-leakage wall and thermal homogenization blanket erasure
  expanderNoLowLeakage :
    ∀ B : Finset VG, B.Nonempty → Bᶜ.Nonempty → ¬ conductance W₀ B < φ₀
  thermalHomogenizationWall :
    ∃ T : ℕ, ∀ t ≥ T,
      IsExpander (thermalHomogenizeIter θ W₀ t) (1 / (4 * (Fintype.card VG : ℝ))) ∧
      (∀ B : Finset VG, B.Nonempty → Bᶜ.Nonempty →
        ¬ conductance (thermalHomogenizeIter θ W₀ t) B < 1 / (4 * (Fintype.card VG : ℝ)))
  -- Permanent dual boundaries (finite-prefix blindness and evaluative non-entailment)
  finiteLogNeverCertifies :
    (∀ T : ℕ, ¬ ExactPrefixCert streamPrefix (AdmittedNLStream (1 / 2) (1 / 4) 1) NeverAlarm T) ∧
    (∀ T : ℕ, ¬ ExactPrefixCert kernelPrefix (fun _ => True)
      (eternalLowConductance fin4UpperBlock (1 / 10)) T) ∧
    (∀ T : ℕ, ¬ ExactPrefixCert (fun _ => order2SpectralSummary) (fun _ => True)
      IsZeroInteraction T)
  normativeNonEntailment :
    ∀ {Eval : Type*} {Target : Eval → Prop} (v v₀ : Eval),
      Target v → ¬ Target v₀ →
      ¬ (∀ (w : ℕ → Fin 2 → ℝ) (v' : Eval),
          (∃ T : ℕ, ∀ t ≥ T,
            (1 : ℝ) ≤ |w t 0 - w t 1| ∧
            Closed (fun x y => unitSpread (w t) x = unitSpread (w t) y) NonzeroInput) →
          Target v')

/-- **Triple No-Free-Genesis Walls (`tripleNoFreeGenesisWalls`):**
proves all three hard ceilings and the permanent dual boundaries simultaneously under their
explicit mathematical hypotheses. -/
theorem tripleNoFreeGenesisWalls
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m dH : ℕ} (hdH : 1 ≤ dH)
    (B_op R_op : V →ₗ[ℝ] V) {L_R : ℝ} (hBR : SpectralBounds R_op 0 L_R)
    {γC ηC : ℝ} (hγC : 0 ≤ γC) (hηC : 0 < ηC) (hstabC : ηC * (γC * L_R) ≤ 2)
    (u_star : V) (w₀C : Fin m → V)
    {γN ηN : ℝ} (hγN0 : 0 ≤ γN) (hγN1 : γN < 1) (hηN0 : 0 < ηN) (hηN1 : ηN ≤ 1 / 4)
    {wDiag : Fin 2 → ℝ} (hDiag : OnDiagonal wDiag) (hDiagBasin : nlMean wDiag ^ 2 ≤ 1 - γN)
    (obs : Finset (Fin dH → Bool)) (hCard : obs.card < 2 ^ (dH - 1))
    {δH εH : ℝ} (hδH0 : 0 < δH) (hδH1 : δH < 1 / 2) (hεH : εH ≤ 1)
    {vDrift gapMargin inflow maintDraw probeDraw reserve₀ floor : ℝ}
    (hvDrift : 0 < vDrift) (hMargin : 0 ≤ gapMargin) (hNet : maintDraw < inflow)
    (hSqueeze : (inflow - maintDraw) * gapMargin < vDrift * probeDraw)
    {VG : Type*} [Fintype VG] [DecidableEq VG] [Nonempty VG]
    {W₀ : VG → VG → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {φ₀ θ : ℝ} (hExp : IsExpander W₀ φ₀)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hMeanPos : 0 < meanWeight W₀) :
    TripleNoFreeGenesisWalls B_op R_op γC ηC u_star w₀C γN ηN wDiag
      obs δH εH vDrift gapMargin inflow maintDraw probeDraw reserve₀ floor W₀ φ₀ θ where
  diagonalTrapsEvenBelowThreshold := fun t =>
    let h := nlDiagonalTrapsEvenBelowThreshold hγN0 hγN1 hηN0 hηN1 hDiag hDiagBasin t
    ⟨h.1, h.2.1⟩
  noCurvatureNoBreak :=
    ⟨(noAmplificationWithoutCurvature (m := 1) B_op R_op hBR hγC hηC hstabC u_star
        (fun _ => u_star) 0 0).1,
     fun i j t => (noAmplificationWithoutCurvature B_op R_op hBR hγC hηC hstabC u_star w₀C i j).2 t⟩
  cubicOrder2Blind := fun γ₃ a b c => cubicSecondOrderSteinBlind rademacher3Law γ₃ a b c
  hypercubeLeCamFloor := degreeDHypercubeLeCamSampleFloor hdH obs hCard hδH0 hδH1 hεH
  probeDriftSqueeze :=
    probeDrawVsDriftSqueezeBoundary hvDrift hMargin hNet hSqueeze
  expanderNoLowLeakage := fun B hB hC => expanderNoLowConductanceCut hExp B hB hC
  thermalHomogenizationWall := thermalHomogenizeDestroysBlanketWall hθ0 hθ1 hNonneg hMeanPos
  finiteLogNeverCertifies :=
    ⟨fun T => (finiteLogCannotCertifyNoBreak (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) T).2.2,
     fun T => (spectralBlanketFiniteLogWall T).2.1,
     fun T => (order2SpectralPrefixSplit (γ₃ := 1) one_ne_zero T).2.2.1⟩
  normativeNonEntailment := fun v v₀ hYes hNo =>
    (symmetryDynamicsDoesNotEntailNorm v v₀ hYes hNo).2.2.1

/-! ## 6. Concrete Non-Vacuous End-to-End Instantiation -/

/-- **Concrete Non-Vacuous Genesis Chain Witness (`genesisChainConcreteWitness`):**
instantiates `symmetryBreakDrivesEquivariantBlanketCondensation` on `Fin 4` `uniformKernel`
(`φ₀ = 1/4`, `κ = 1`, `γH = 1`, `γ = 1/2`, `η = 1/4`, `w₀ = ![1/10, -(1/10)]`, `ε = 1`,
`wDiag = ![0, 0]`, super-threshold `γ' = 2`, `η' = 1/4`, `B = 1`), paired with the 9-point
2D isotropic Gaussian cubature (`gaussianCubature2LawIsIsotropic4`) and the 8-point 3D
Rademacher separation and degree-3 blindness wall (`rademacher3SeparationAndDegree3Wall`). -/
theorem genesisChainConcreteWitness :
    let w₀ : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
    let wDiag : Fin 2 → ℝ := fun _ => 0
    let T_nl := nlEscapeSteps (1 / 2) (1 / 4) 1 |nlHalfDiff w₀|
    let liveActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj (1 / 2) (1 / 4) w₀ (T_nl + s))
    let diagActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj (1 / 2) (1 / 4) wDiag s)
    let collapseActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj 2 (1 / 4) w₀ s)
    let c' := Real.exp (-((1 : ℝ) * (w₀ 0 - w₀ 1) ^ 2 / (1 - (1 - (1 / 4 : ℝ) * (2 - 1)) ^ 2)))
    -- (1) Sub-threshold live coupled flow condenses blanket to conductance/cheeger/gap 0 at rate (1/2)^s
    ((∀ s : ℕ,
        conductance (equivariantHebbianFlow 1 1 uniformKernel liveActSeq s) fin4UpperBlock ≤
          ((1 : ℝ) / 2) ^ s) ∧
     Filter.Tendsto
       (fun s => conductance (equivariantHebbianFlow 1 1 uniformKernel liveActSeq s) fin4UpperBlock)
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun s => cheegerConstant (equivariantHebbianFlow 1 1 uniformKernel liveActSeq s))
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun s => spectralGap (equivariantHebbianFlow 1 1 uniformKernel liveActSeq s))
       Filter.atTop (nhds 0)) ∧
    -- (2) Diagonal trajectory locks 1/4-expander forever
    (∀ s : ℕ, IsExpander (equivariantHebbianFlow 1 1 uniformKernel diagActSeq s) (1 / 4)) ∧
    -- (3) Super-threshold γ' = 2 live flow locks uniform c' * (1/4)-expander forever
    (0 < c' ∧
     ∀ T : ℕ, IsExpander (equivariantHebbianFlow 1 1 uniformKernel collapseActSeq T) (c' * (1 / 4))) ∧
    -- (4) Coordinate-free 2D isotropic recovery & 3D Rademacher bilinear vs cubic separation
    ((∀ (u₁ u₂ : Fin 2 → ℝ),
        secondOrderStein gaussianCubature2Law (bilinearInteraction 1 u₁ u₂) =
          steinRank2Op 1 (wPlusOf u₁ u₂) (wMinusOf u₁ u₂)) ∧
     secondOrderStein rademacher3Law (cubicInteraction 1 basis3Zero basis3One basis3Two) = 0) := by
  dsimp only
  let w₀ : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
  let wDiag : Fin 2 → ℝ := fun _ => 0
  have hM := fin4UniformBlockMetrics
  have hBasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - (1 / 2 : ℝ) := by
    norm_num [w₀, nlMean, nlHalfDiff]
  have hPriv : w₀ 0 ≠ w₀ 1 := by norm_num [w₀]
  have hDiag : OnDiagonal wDiag := fun _ _ => rfl
  have hDiagBasin : nlMean wDiag ^ 2 ≤ 1 - (1 / 2 : ℝ) := by norm_num [wDiag, nlMean]
  have hB : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 := by
    norm_num [w₀, nlMean, nlHalfDiff]
  have hMain := symmetryBreakDrivesEquivariantBlanketCondensation
    uniformKernelSymm uniformKernelNonneg (by norm_num : (0 : ℝ) < 1 / 4) uniformKernelIsExpander
    (by linarith [hM.1]) (by linarith [hM.2.1])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4)
    hBasin hPriv (by norm_num : (0 : ℝ) < 1) (by norm_num : ((1 : ℝ) / 2) ^ 2 < 1 - 1 / 2)
    (le_refl (nlEscapeSteps (1 / 2) (1 / 4) 1 |nlHalfDiff w₀|))
    hDiag hDiagBasin
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) * (2 + 1 + 1) ≤ 1) hB
  refine ⟨⟨fun s => ?_, hMain.1.2.2.2.2.2.2.2.2.2.2.2.1,
    hMain.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hMain.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    hMain.2.1.2, hMain.2.2,
    ⟨fun u₁ u₂ => secondOrderSteinBilinearOfIsotropic4 gaussianCubature2LawIsIsotropic4 1 u₁ u₂,
     (cubicSecondOrderSteinBlind rademacher3Law 1 basis3Zero basis3One basis3Two).1⟩⟩
  have hBound := hMain.1.2.2.2.2.2.2.2.2.2.2.1 s
  rw [hM.1, hM.2.2] at hBound
  have hEq : (4 : ℝ) / 4 * (1 / (1 + 1 * (1 : ℝ) ^ 2)) ^ s = ((1 : ℝ) / 2) ^ s := by
    have h1 : (1 : ℝ) / (1 + 1 * (1 : ℝ) ^ 2) = 1 / 2 := by norm_num
    rw [h1]
    ring
  linarith

end Dao.Learning.Neural.GenesisChain
