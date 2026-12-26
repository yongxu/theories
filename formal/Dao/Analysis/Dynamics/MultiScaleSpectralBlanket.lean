import Dao.Analysis.Dynamics.SpectralBlanketCheeger
import Mathlib.Tactic

/-!
# Multi-Cluster Hierarchical and Switching-Activity Spectral Blankets

Generalizes block-free permutation-equivariant Hebbian spectral blanket condensation
(`Dao.Analysis.Dynamics.SpectralBlanketCheeger`) from two-block stationary profiles to:
1. arbitrary `K ≥ 2` disjoint activity clusters without requiring complement tightness;
2. two-scale hierarchical partitions where the coarse-scale conductance upper-bound contraction
   ratio is strictly faster than the fine-scale contraction ratio under explicit scale separation;
   and
3. non-stationary switching activity streams separating slow dwell-time condensation from a
   periodic 3-partition fast-switching expander wall on loopless symmetric graphs.

**Main theorem.** `multiClusterEquivariantBlanketCondensation`: for any finite partition
`P : Fin K → Finset V` (`K ≥ 2`) with positive intra-cluster initial volumes and separated
activity profile `MultiClusterActivitySeparated`, the block-free equivariant Hebbian flow drives
every cluster's conductance `conductance W_t (P k)`, `cheegerConstant W_t`, and the leading
`spectralGap W_t` (`λ₂`) exponentially to `0`.

**Main theorem.** `twoScaleHierarchicalBlanketCondensation`: given a coarse cluster `C` and a
fine cluster `F` with scale separation `0 ≤ ε_intra < δ_fine < δ_coarse` (`SingleClusterSeparated`
on `F` with `(ε_intra, δ_fine)` and on `C` with `(δ_fine, δ_coarse)`), both conductances converge
exponentially to `0`, and whenever
`(1 + γ * δ_fine ^ 2) ^ 2 < (1 + γ * ε_intra ^ 2) * (1 + γ * δ_coarse ^ 2)`, the coarse
upper-bound contraction ratio is strictly smaller (faster) than the fine upper-bound contraction
ratio (`ρ_coarse < ρ_fine < 1`). (Proves separation of upper-bound contraction ratios, not a
lower bound on `conductance W_t F`.)

**Main theorem.** `switchingActivityBlanketVsSmearingDichotomy`: pairs finite-horizon slow
dwell-time blanket condensation (`dwellTimeBlanketCondensation`, starting from any post-switch
kernel `W_{t₀}`) against the periodic 3-partition fast-switching expander wall on loopless `Fin 4`
(`fastSwitchingThreePartitionExpanderWall`, preserving an exact `S₄`-invariant expander lower
bound `1 / 3` at every full period `3 * m`).

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:** separated `K`-cluster or hierarchical activity stream (`ε < δ`) with sufficient
  dwell time `τ` and positive initial intra-cluster volume `intraVol W₀ (P k) > 0`.
- **Transformation:** block-free `Equiv.Perm V`-equivariant Hebbian updates condense all `K`
  cluster conductances and hierarchical scales without passing any partition parameter to the
  updater.
- **Costs, walls, and sharpness caveats:**
  - Fast partition cycling across all three balanced 2+2 cuts on loopless `Fin 4` restores exact
    `S₄` symmetry and preserves a `1 / 3` Cheeger expander floor at every full cycle `3 * m`
    (intermediate steps `3 * m + 1, 3 * m + 2` are asymmetric; looplessness `W₀ u u = 0` is
    essential because positive self-loops grow relative to off-diagonal edges under switching).
  - For `K ≥ 3`, `spectralGap W_t → 0` certifies `λ₂ → 0` while `conductance W_t (P k) → 0`
    holds simultaneously for every individual cluster `k : Fin K`.
  - Thermal homogenization (`SpectralBlanketCheeger.thermalHomogenizeDestroysBlanketWall`)
    separately erases blankets under symmetric mixing.
  - This is a foundational mechanism result and does not close empirical genesis or replace
    external dissent ports for decoupled bearers.
-/

namespace Dao.Analysis.Dynamics.MultiScaleSpectralBlanket

open scoped BigOperators Topology
open Dao.Analysis.Dynamics.SpectralBlanketCheeger

/-! ## 1. Single-Cluster Separation (No Complement Tightness Required) -/

/-- One-sided cluster separation on `B`: vertices inside `B` lie within `ε`, and every cross edge
between `B` and `Bᶜ` has activity gap at least `δ`. Unlike `ActivityClusterSeparated`, no
tightness assumption is placed on `Bᶜ`, allowing `K ≥ 3` clusters in `Bᶜ`. -/
def SingleClusterSeparated {V : Type*} [Fintype V] [DecidableEq V]
    (act : V → ℝ) (B : Finset V) (ε δ : ℝ) : Prop :=
  (∀ u ∈ B, ∀ v ∈ B, |act u - act v| ≤ ε) ∧
  (∀ u ∈ B, ∀ v ∈ Bᶜ, δ ≤ |act u - act v|)

/-- Semigroup shift identity for `equivariantHebbianFlow`: running `t₀ + τ` steps equals
running `τ` steps from `W_{t₀}` with the shifted activity stream `fun s => actSeq (t₀ + s)`. -/
theorem equivariantHebbianFlowShift {V : Type*} (κ γ : ℝ) (W₀ : V → V → ℝ)
    (actSeq : ℕ → V → ℝ) (t₀ : ℕ) :
    ∀ τ : ℕ,
      equivariantHebbianFlow κ γ W₀ actSeq (t₀ + τ) =
        equivariantHebbianFlow κ γ (equivariantHebbianFlow κ γ W₀ actSeq t₀)
          (fun s => actSeq (t₀ + s)) τ
  | 0 => rfl
  | τ + 1 => by
    have hAdd : t₀ + (τ + 1) = (t₀ + τ) + 1 := by omega
    rw [hAdd]
    change equivariantHebbianStep κ γ (equivariantHebbianFlow κ γ W₀ actSeq (t₀ + τ))
        (actSeq (t₀ + τ)) =
      equivariantHebbianStep κ γ
        (equivariantHebbianFlow κ γ (equivariantHebbianFlow κ γ W₀ actSeq t₀)
          (fun s => actSeq (t₀ + s)) τ)
        (actSeq (t₀ + τ))
    rw [equivariantHebbianFlowShift κ γ W₀ actSeq t₀ τ]

theorem equivariantHebbianFlowIntraLowerSingle {V : Type*} [Fintype V] [DecidableEq V]
    {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ)
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} {actSeq : ℕ → V → ℝ}
    (t : ℕ) (hSep : ∀ s < t, SingleClusterSeparated (actSeq s) B ε δ) :
    (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B ≤
      intraVol (equivariantHebbianFlow κ γ W₀ actSeq t) B := by
  have hPoint : ∀ (n : ℕ), (∀ s < n, SingleClusterSeparated (actSeq s) B ε δ) →
      ∀ u ∈ B, ∀ v ∈ B,
        (κ / (1 + γ * ε ^ 2)) ^ n * W₀ u v ≤ equivariantHebbianFlow κ γ W₀ actSeq n u v := by
    intro n
    induction n with
    | zero =>
      intro _ u _ v _
      unfold equivariantHebbianFlow
      linarith
    | succ k ih =>
      intro hSepK u hu v hv
      unfold equivariantHebbianFlow equivariantHebbianStep
      have hAbsLe : |actSeq k u - actSeq k v| ≤ ε := (hSepK k (Nat.lt_succ_self k)).1 u hu v hv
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
      have hPrev := ih (fun s hs => hSepK s (Nat.lt_trans hs (Nat.lt_succ_self k))) u hu v hv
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
  exact Finset.sum_le_sum fun v hv => hPoint t hSep u hu v hv

theorem equivariantHebbianFlowCutUpperSingle {V : Type*} [Fintype V] [DecidableEq V]
    {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} {actSeq : ℕ → V → ℝ}
    (t : ℕ) (hSep : ∀ s < t, SingleClusterSeparated (actSeq s) B ε δ) :
    cutFlux (equivariantHebbianFlow κ γ W₀ actSeq t) B ≤
      (κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ B := by
  have hPoint : ∀ (n : ℕ), (∀ s < n, SingleClusterSeparated (actSeq s) B ε δ) →
      ∀ u ∈ B, ∀ v ∈ Bᶜ,
        equivariantHebbianFlow κ γ W₀ actSeq n u v ≤ (κ / (1 + γ * δ ^ 2)) ^ n * W₀ u v := by
    intro n
    induction n with
    | zero =>
      intro _ u _ v _
      unfold equivariantHebbianFlow
      linarith
    | succ k ih =>
      intro hSepK u hu v hv
      unfold equivariantHebbianFlow equivariantHebbianStep
      have hAbsGe : δ ≤ |actSeq k u - actSeq k v| := (hSepK k (Nat.lt_succ_self k)).2 u hu v hv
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
      have hPrev := ih (fun s hs => hSepK s (Nat.lt_trans hs (Nat.lt_succ_self k))) u hu v hv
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
  exact Finset.sum_le_sum fun v hv => hPoint t hSep u hu v hv

theorem conductanceEquivariantHebbianFlowLeSingle {V : Type*} [Fintype V] [DecidableEq V]
    {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} (hIntra : 0 < intraVol W₀ B)
    {actSeq : ℕ → V → ℝ} (t : ℕ)
    (hSep : ∀ s < t, SingleClusterSeparated (actSeq s) B ε δ) :
    conductance (equivariantHebbianFlow κ γ W₀ actSeq t) B ≤
      (cutFlux W₀ B / intraVol W₀ B) * ((1 + γ * ε ^ 2) / (1 + γ * δ ^ 2)) ^ t := by
  let Wt := equivariantHebbianFlow κ γ W₀ actSeq t
  have hNonnegT : ∀ u v, 0 ≤ Wt u v := equivariantHebbianFlowNonneg hκ.le hγ hNonneg actSeq t
  have hDenεPos : 0 < 1 + γ * ε ^ 2 := by nlinarith [mul_nonneg hγ (sq_nonneg ε)]
  have hDenδPos : 0 < 1 + γ * δ ^ 2 := by nlinarith [mul_nonneg hγ (sq_nonneg δ)]
  have hrIntraPos : 0 < κ / (1 + γ * ε ^ 2) := div_pos hκ hDenεPos
  have hIntraLow : (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ B ≤ intraVol Wt B :=
    equivariantHebbianFlowIntraLowerSingle hκ hγ hNonneg t hSep
  have hCutUp : cutFlux Wt B ≤ (κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ B :=
    equivariantHebbianFlowCutUpperSingle hκ hγ hδ hNonneg t hSep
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

/-! ## 2. Arbitrary `K`-Cluster Equivariant Blanket Condensation -/

/-- A `K`-cluster partition of `V`: pairwise disjoint clusters covering all of `V`. -/
structure MultiClusterPartition {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ) (P : Fin K → Finset V) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  cover : ∀ v : V, ∃ k : Fin K, v ∈ P k

/-- Activity profile separated across all `K` clusters of `P`: within each cluster spread is `≤ ε`,
and across distinct clusters separation is `≥ δ`. -/
def MultiClusterActivitySeparated {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} (act : V → ℝ) (P : Fin K → Finset V) (ε δ : ℝ) : Prop :=
  (∀ k : Fin K, ∀ u ∈ P k, ∀ v ∈ P k, |act u - act v| ≤ ε) ∧
  (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ u ∈ P k₁, ∀ v ∈ P k₂, δ ≤ |act u - act v|)

theorem multiClusterGivesSingle {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} {P : Fin K → Finset V} (hPart : MultiClusterPartition K P)
    {act : V → ℝ} {ε δ : ℝ} (hSep : MultiClusterActivitySeparated act P ε δ) (k : Fin K) :
    SingleClusterSeparated act (P k) ε δ := by
  refine ⟨hSep.1 k, fun u hu v hv => ?_⟩
  obtain ⟨k', hk'⟩ := hPart.cover v
  have hNe : k ≠ k' := by
    intro hEq
    subst hEq
    exact (Finset.mem_compl.mp hv) hk'
  exact hSep.2 k k' hNe u hu v hk'

private theorem volMonoSubset {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W u v) {A B : Finset V} (hSub : A ⊆ B) :
    vol W A ≤ vol W B := by
  unfold vol
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub fun u _ _ =>
    Finset.sum_nonneg fun v _ => hNonneg u v

private theorem cutFluxComplEq {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    cutFlux W Bᶜ = cutFlux W B := by
  unfold cutFlux
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hSymm v u

/-- **Arbitrary `K`-Cluster Equivariant Blanket Condensation
(`multiClusterEquivariantBlanketCondensation`):**
for ANY `K ≥ 2` and ANY covering `MultiClusterPartition K P` with positive initial intra-cluster
volumes, the block-free equivariant Hebbian flow simultaneously drives EVERY cluster's
conductance `conductance (W_t) (P k)` to `0` at exponential rate `ρ = (1 + γ ε²) / (1 + γ δ²) < 1`,
and drives global `cheegerConstant (W_t)` and `spectralGap (W_t)` to `0`. -/
theorem multiClusterEquivariantBlanketCondensation {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} (hK : 2 ≤ K) {P : Fin K → Finset V} (hPart : MultiClusterPartition K P)
    {W₀ : V → V → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    (hIntra : ∀ k : Fin K, 0 < intraVol W₀ (P k))
    {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hε : 0 ≤ ε) (hGap : ε < δ)
    {actSeq : ℕ → V → ℝ} (hSep : ∀ s, MultiClusterActivitySeparated (actSeq s) P ε δ) :
    let ρ := (1 + γ * ε ^ 2) / (1 + γ * δ ^ 2)
    ρ < 1 ∧
    (∀ k : Fin K, ∀ t : ℕ,
      conductance (equivariantHebbianFlow κ γ W₀ actSeq t) (P k) ≤
        (cutFlux W₀ (P k) / intraVol W₀ (P k)) * ρ ^ t) ∧
    (∀ k : Fin K,
      Filter.Tendsto (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) (P k))
        Filter.atTop (nhds 0)) ∧
    Filter.Tendsto (fun t => cheegerConstant (equivariantHebbianFlow κ γ W₀ actSeq t))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => spectralGap (equivariantHebbianFlow κ γ W₀ actSeq t))
      Filter.atTop (nhds 0) := by
  intro ρ
  have hδ : 0 ≤ δ := le_trans hε hGap.le
  have hDenεPos : 0 < 1 + γ * ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hDenδPos : 0 < 1 + γ * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hSqLt : ε ^ 2 < δ ^ 2 := by nlinarith
  have hρNonneg : 0 ≤ ρ := div_nonneg hDenεPos.le hDenδPos.le
  have hρLtOne : ρ < 1 := (div_lt_one hDenδPos).mpr (by nlinarith [mul_lt_mul_of_pos_left hSqLt hγ])
  have hBound : ∀ k : Fin K, ∀ t : ℕ,
      conductance (equivariantHebbianFlow κ γ W₀ actSeq t) (P k) ≤
        (cutFlux W₀ (P k) / intraVol W₀ (P k)) * ρ ^ t :=
    fun k t => conductanceEquivariantHebbianFlowLeSingle hκ hγ.le hδ hNonneg (hIntra k) t
      (fun s _ => multiClusterGivesSingle hPart (hSep s) k)
  have hTend : ∀ k : Fin K,
      Filter.Tendsto (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) (P k))
        Filter.atTop (nhds 0) := by
    intro k
    have hLim : Filter.Tendsto (fun t => (cutFlux W₀ (P k) / intraVol W₀ (P k)) * ρ ^ t)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρNonneg hρLtOne).const_mul
          (cutFlux W₀ (P k) / intraVol W₀ (P k))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun t => conductanceNonneg (equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t) (P k))
      (hBound k)
  let k0 : Fin K := ⟨0, by omega⟩
  let k1 : Fin K := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by
    intro hEq
    have hVal : (0 : ℕ) = 1 := congrArg Fin.val hEq
    omega
  have hSubCompl : P k1 ⊆ (P k0)ᶜ := by
    intro v hv
    rw [Finset.mem_compl]
    exact Finset.disjoint_right.mp (hPart.disjoint k0 k1 hk01) hv
  have hVolPos : ∀ k : Fin K, ∀ t : ℕ, 0 < vol (equivariantHebbianFlow κ γ W₀ actSeq t) (P k) := by
    intro k t
    have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
    have hIL := equivariantHebbianFlowIntraLowerSingle hκ hγ.le hNonneg t
      (fun s _ => multiClusterGivesSingle hPart (hSep s) k)
    have hP : 0 < (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ (P k) :=
      mul_pos (pow_pos (div_pos hκ hDenεPos) t) (hIntra k)
    rw [volEqIntraVolAddCutFlux]
    linarith [cutFluxNonneg hNonnegT (P k)]
  have hVolComplPos : ∀ t : ℕ, 0 < vol (equivariantHebbianFlow κ γ W₀ actSeq t) (P k0)ᶜ := by
    intro t
    have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
    exact lt_of_lt_of_le (hVolPos k1 t) (volMonoSubset hNonnegT hSubCompl)
  have hBoundCompl : ∀ t : ℕ,
      conductance (equivariantHebbianFlow κ γ W₀ actSeq t) (P k0)ᶜ ≤
        (cutFlux W₀ (P k0) / intraVol W₀ (P k1)) * ρ ^ t := by
    intro t
    let Wt := equivariantHebbianFlow κ γ W₀ actSeq t
    have hSymmT := equivariantHebbianFlowSymm κ γ hSymm actSeq t
    have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
    have hCutEq : cutFlux Wt (P k0)ᶜ = cutFlux Wt (P k0) := cutFluxComplEq hSymmT (P k0)
    have hCutUp : cutFlux Wt (P k0) ≤ (κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ (P k0) :=
      equivariantHebbianFlowCutUpperSingle hκ hγ.le hδ hNonneg t
        (fun s _ => multiClusterGivesSingle hPart (hSep s) k0)
    have hIntra1 : (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ (P k1) ≤ vol Wt (P k0)ᶜ := by
      have hIL := equivariantHebbianFlowIntraLowerSingle hκ hγ.le hNonneg t
        (fun s _ => multiClusterGivesSingle hPart (hSep s) k1)
      have hV1 : intraVol Wt (P k1) ≤ vol Wt (P k1) := by
        rw [volEqIntraVolAddCutFlux]; linarith [cutFluxNonneg hNonnegT (P k1)]
      exact le_trans hIL (le_trans hV1 (volMonoSubset hNonnegT hSubCompl))
    have hBasePos : 0 < (κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ (P k1) :=
      mul_pos (pow_pos (div_pos hκ hDenεPos) t) (hIntra k1)
    unfold conductance
    rw [hCutEq]
    have h1 : cutFlux Wt (P k0) / vol Wt (P k0)ᶜ ≤
        cutFlux Wt (P k0) / ((κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ (P k1)) :=
      div_le_div_of_nonneg_left (cutFluxNonneg hNonnegT (P k0)) hBasePos hIntra1
    have h2 : cutFlux Wt (P k0) / ((κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ (P k1)) ≤
        ((κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ (P k0)) /
          ((κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ (P k1)) :=
      div_le_div_of_nonneg_right hCutUp hBasePos.le
    have hEq :
        ((κ / (1 + γ * δ ^ 2)) ^ t * cutFlux W₀ (P k0)) /
          ((κ / (1 + γ * ε ^ 2)) ^ t * intraVol W₀ (P k1)) =
        (cutFlux W₀ (P k0) / intraVol W₀ (P k1)) * ρ ^ t := by
      rw [div_pow, div_pow, div_pow]
      field_simp [(pow_pos hκ t).ne', (pow_pos hDenεPos t).ne', (pow_pos hDenδPos t).ne',
        (hIntra k1).ne']
    linarith
  have hTendCompl : Filter.Tendsto
      (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) (P k0)ᶜ)
      Filter.atTop (nhds 0) := by
    have hLim : Filter.Tendsto (fun t => (cutFlux W₀ (P k0) / intraVol W₀ (P k1)) * ρ ^ t)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρNonneg hρLtOne).const_mul
          (cutFlux W₀ (P k0) / intraVol W₀ (P k1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun t => conductanceNonneg (equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t) (P k0)ᶜ)
      hBoundCompl
  have hTendSum : Filter.Tendsto
      (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) (P k0) +
        conductance (equivariantHebbianFlow κ γ W₀ actSeq t) (P k0)ᶜ) Filter.atTop (nhds 0) := by
    simpa [add_zero] using (hTend k0).add hTendCompl
  have hTendCheeger : Filter.Tendsto
      (fun t => cheegerConstant (equivariantHebbianFlow κ γ W₀ actSeq t)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTendSum
      (fun t => cheegerConstantNonneg (equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t))
      (fun t => ?_)
    have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
    have hMax := cheegerConstantLeMaxConductance (hVolPos k0 t) (hVolComplPos t)
    exact le_trans hMax (max_le
      (by linarith [conductanceNonneg hNonnegT (P k0)ᶜ])
      (by linarith [conductanceNonneg hNonnegT (P k0)]))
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
      have hNeT := validCutsNonemptyOfPosVolSides (hVolPos k0 t) (hVolComplPos t)
      exact spectralGapNonneg hNonnegT
        (spectralGapLeTwoMulCheegerConstant hSymmT hNonnegT hNeT).1
    · intro t
      have hSymmT := equivariantHebbianFlowSymm κ γ hSymm actSeq t
      have hNonnegT := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t
      have hNeT := validCutsNonemptyOfPosVolSides (hVolPos k0 t) (hVolComplPos t)
      exact (twoSidedDiscreteCheeger hSymmT hNonnegT hNeT).2
  exact ⟨hρLtOne, hBound, hTend, hTendCheeger, hTendGap⟩

/-! ## 3. Two-Scale Hierarchical Blanket Condensation -/

/-- **Two-Scale Hierarchical Blanket Condensation (`twoScaleHierarchicalBlanketCondensation`):**
given a coarse cluster `C` and fine cluster `F` with scale separation
`0 ≤ ε_intra < δ_fine < δ_coarse` (`SingleClusterSeparated` on `F` with `(ε_intra, δ_fine)` and
on `C` with `(δ_fine, δ_coarse)`):
1. both coarse and fine conductances converge exponentially to `0` under the same block-free
   equivariant Hebbian flow;
2. whenever `(1 + γ * δ_fine ^ 2) ^ 2 < (1 + γ * ε_intra ^ 2) * (1 + γ * δ_coarse ^ 2)`, the
   coarse upper-bound contraction ratio is strictly smaller (faster) than the fine upper-bound
   contraction ratio: `ρ_coarse < ρ_fine < 1`. -/
theorem twoScaleHierarchicalBlanketCondensation {V : Type*} [Fintype V] [DecidableEq V]
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {C F : Finset V} (hIntraC : 0 < intraVol W₀ C) (hIntraF : 0 < intraVol W₀ F)
    {κ γ ε_intra δ_fine δ_coarse : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ)
    (hε : 0 ≤ ε_intra) (hGap1 : ε_intra < δ_fine) (hGap2 : δ_fine < δ_coarse)
    {actSeq : ℕ → V → ℝ}
    (hSepF : ∀ s, SingleClusterSeparated (actSeq s) F ε_intra δ_fine)
    (hSepC : ∀ s, SingleClusterSeparated (actSeq s) C δ_fine δ_coarse) :
    let ρ_fine := (1 + γ * ε_intra ^ 2) / (1 + γ * δ_fine ^ 2)
    let ρ_coarse := (1 + γ * δ_fine ^ 2) / (1 + γ * δ_coarse ^ 2)
    ρ_fine < 1 ∧ ρ_coarse < 1 ∧
    (∀ t, conductance (equivariantHebbianFlow κ γ W₀ actSeq t) F ≤
      (cutFlux W₀ F / intraVol W₀ F) * ρ_fine ^ t) ∧
    (∀ t, conductance (equivariantHebbianFlow κ γ W₀ actSeq t) C ≤
      (cutFlux W₀ C / intraVol W₀ C) * ρ_coarse ^ t) ∧
    Filter.Tendsto (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) F)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) C)
      Filter.atTop (nhds 0) ∧
    ((1 + γ * δ_fine ^ 2) ^ 2 < (1 + γ * ε_intra ^ 2) * (1 + γ * δ_coarse ^ 2) →
      ρ_coarse < ρ_fine) := by
  intro ρ_fine ρ_coarse
  have hδf : 0 ≤ δ_fine := le_trans hε hGap1.le
  have hδc : 0 ≤ δ_coarse := le_trans hδf hGap2.le
  have hD0 : 0 < 1 + γ * ε_intra ^ 2 := by nlinarith [sq_nonneg ε_intra]
  have hD1 : 0 < 1 + γ * δ_fine ^ 2 := by nlinarith [sq_nonneg δ_fine]
  have hD2 : 0 < 1 + γ * δ_coarse ^ 2 := by nlinarith [sq_nonneg δ_coarse]
  have hSq1 : ε_intra ^ 2 < δ_fine ^ 2 := by nlinarith
  have hSq2 : δ_fine ^ 2 < δ_coarse ^ 2 := by nlinarith
  have hρfLt : ρ_fine < 1 := (div_lt_one hD1).mpr (by nlinarith [mul_lt_mul_of_pos_left hSq1 hγ])
  have hρcLt : ρ_coarse < 1 := (div_lt_one hD2).mpr (by nlinarith [mul_lt_mul_of_pos_left hSq2 hγ])
  have hBF : ∀ t, conductance (equivariantHebbianFlow κ γ W₀ actSeq t) F ≤
      (cutFlux W₀ F / intraVol W₀ F) * ρ_fine ^ t :=
    fun t => conductanceEquivariantHebbianFlowLeSingle hκ hγ.le hδf hNonneg hIntraF t
      (fun s _ => hSepF s)
  have hBC : ∀ t, conductance (equivariantHebbianFlow κ γ W₀ actSeq t) C ≤
      (cutFlux W₀ C / intraVol W₀ C) * ρ_coarse ^ t :=
    fun t => conductanceEquivariantHebbianFlowLeSingle hκ hγ.le hδc hNonneg hIntraC t
      (fun s _ => hSepC s)
  have hTF : Filter.Tendsto (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) F)
      Filter.atTop (nhds 0) := by
    have hLim : Filter.Tendsto (fun t => (cutFlux W₀ F / intraVol W₀ F) * ρ_fine ^ t)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hD0.le hD1.le) hρfLt).const_mul
          (cutFlux W₀ F / intraVol W₀ F)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun t => conductanceNonneg (equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t) F) hBF
  have hTC : Filter.Tendsto (fun t => conductance (equivariantHebbianFlow κ γ W₀ actSeq t) C)
      Filter.atTop (nhds 0) := by
    have hLim : Filter.Tendsto (fun t => (cutFlux W₀ C / intraVol W₀ C) * ρ_coarse ^ t)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hD1.le hD2.le) hρcLt).const_mul
          (cutFlux W₀ C / intraVol W₀ C)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun t => conductanceNonneg (equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t) C) hBC
  refine ⟨hρfLt, hρcLt, hBF, hBC, hTF, hTC, ?_⟩
  intro hScale
  rw [div_lt_div_iff₀ hD2 hD1]
  linarith [show (1 + γ * δ_fine ^ 2) * (1 + γ * δ_fine ^ 2) = (1 + γ * δ_fine ^ 2) ^ 2 by ring]

/-! ## 4. Non-Stationary Switching: Slow Dwell Tracking vs. Fast 3-Partition Expander Wall -/

/-- **Slow-Switching Dwell-Time Condensation (`dwellTimeBlanketCondensation`):**
starting from ANY post-switch step `t₀` where `intraVol (W_{t₀}) B > 0`, maintaining
`SingleClusterSeparated` on the dwell window `[t₀, t₀ + τ)` contracts `conductance W_{t₀+τ} B`
by `ρ ^ τ`, yielding an explicit finite dwell horizon `τ_cond` to reach any target `η > 0`. -/
theorem dwellTimeBlanketCondensation {V : Type*} [Fintype V] [DecidableEq V]
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} {κ γ ε δ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hε : 0 ≤ ε) (hGap : ε < δ)
    {actSeq : ℕ → V → ℝ} (t₀ : ℕ)
    (hIntraT0 : 0 < intraVol (equivariantHebbianFlow κ γ W₀ actSeq t₀) B) :
    let Wt0 := equivariantHebbianFlow κ γ W₀ actSeq t₀
    let ρ := (1 + γ * ε ^ 2) / (1 + γ * δ ^ 2)
    (∀ τ : ℕ, (∀ s < τ, SingleClusterSeparated (actSeq (t₀ + s)) B ε δ) →
      conductance (equivariantHebbianFlow κ γ W₀ actSeq (t₀ + τ)) B ≤
        (cutFlux Wt0 B / intraVol Wt0 B) * ρ ^ τ) ∧
    (∀ η : ℝ, 0 < η → ∃ τ_cond : ℕ, ∀ τ ≥ τ_cond,
      (∀ s < τ, SingleClusterSeparated (actSeq (t₀ + s)) B ε δ) →
        conductance (equivariantHebbianFlow κ γ W₀ actSeq (t₀ + τ)) B ≤ η) := by
  intro Wt0 ρ
  have hδ : 0 ≤ δ := le_trans hε hGap.le
  have hNonnegT0 : ∀ u v, 0 ≤ Wt0 u v := equivariantHebbianFlowNonneg hκ.le hγ.le hNonneg actSeq t₀
  have hBound : ∀ τ : ℕ, (∀ s < τ, SingleClusterSeparated (actSeq (t₀ + s)) B ε δ) →
      conductance (equivariantHebbianFlow κ γ W₀ actSeq (t₀ + τ)) B ≤
        (cutFlux Wt0 B / intraVol Wt0 B) * ρ ^ τ := by
    intro τ hSep
    rw [equivariantHebbianFlowShift κ γ W₀ actSeq t₀ τ]
    exact conductanceEquivariantHebbianFlowLeSingle hκ hγ.le hδ hNonnegT0 hIntraT0 τ hSep
  refine ⟨hBound, fun η hη => ?_⟩
  have hDε : 0 < 1 + γ * ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hDδ : 0 < 1 + γ * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hSqLt : ε ^ 2 < δ ^ 2 := by nlinarith
  have hρLt : ρ < 1 := (div_lt_one hDδ).mpr (by nlinarith [mul_lt_mul_of_pos_left hSqLt hγ])
  have hLim : Filter.Tendsto (fun τ => (cutFlux Wt0 B / intraVol Wt0 B) * ρ ^ τ)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hDε.le hDδ.le) hρLt).const_mul
        (cutFlux Wt0 B / intraVol Wt0 B)
  obtain ⟨τ_cond, hτ⟩ := Metric.tendsto_atTop.mp hLim η hη
  refine ⟨τ_cond, fun τ hGe hSep => ?_⟩
  have hDist := hτ τ hGe
  rw [Real.dist_eq, sub_zero] at hDist
  exact le_trans (hBound τ hSep) (abs_lt.mp hDist).2.le

/-- Loopless uniform coupling kernel on `Fin 4`: `0` on the diagonal, `1` on every off-diagonal
edge (`u ≠ v`). Self-loops stay `0` forever under `equivariantHebbianFlow`. -/
def looplessUniform4 (u v : Fin 4) : ℝ :=
  if u = v then 0 else 1

/-- Periodic 3-partition fast-switching activity stream on `Fin 4` cycling every 3 steps through
all three balanced bipartitions: `{0,1}|{2,3}`, `{0,2}|{1,3}`, `{0,3}|{1,2}`. -/
def threePartSwitchAct (amp : ℝ) (t : ℕ) (u : Fin 4) : ℝ :=
  match t % 3 with
  | 0 => if u.val = 0 ∨ u.val = 1 then amp else 0
  | 1 => if u.val = 0 ∨ u.val = 2 then amp else 0
  | _ => if u.val = 0 ∨ u.val = 3 then amp else 0

private theorem looplessUniform4Symm : ∀ u v : Fin 4, looplessUniform4 u v = looplessUniform4 v u := by
  intro u v; unfold looplessUniform4; by_cases h : u = v <;> simp [h, eq_comm]

private theorem looplessUniform4Nonneg : ∀ u v : Fin 4, 0 ≤ looplessUniform4 u v := by
  intro u v; unfold looplessUniform4; split_ifs <;> norm_num

private theorem threePartOneCycleFactor (κ γ amp : ℝ) (hDen : 1 + γ * amp ^ 2 ≠ 0)
    (W : Fin 4 → Fin 4 → ℝ) (t : ℕ)
    (hMod : t % 3 = 0) (u v : Fin 4) (hNe : u ≠ v) :
    (κ / (1 + γ * (threePartSwitchAct amp (t + 2) u - threePartSwitchAct amp (t + 2) v) ^ 2)) *
      ((κ / (1 + γ * (threePartSwitchAct amp (t + 1) u - threePartSwitchAct amp (t + 1) v) ^ 2)) *
        ((κ / (1 + γ * (threePartSwitchAct amp t u - threePartSwitchAct amp t v) ^ 2)) * W u v)) =
      (κ ^ 3 / (1 + γ * amp ^ 2) ^ 2) * W u v := by
  have h1 : (t + 1) % 3 = 1 := by omega
  have h2 : (t + 2) % 3 = 2 := by omega
  fin_cases u <;> fin_cases v
  all_goals first
    | exact False.elim (hNe rfl)
    | (simp [threePartSwitchAct, hMod, h1, h2]; field_simp [hDen])

/-- Exact closed form at every 3-step period `3 * m`: every off-diagonal edge scales by the exact
same uniform constant `(κ^3 / (1 + γ * amp^2)^2)^m`, while self-loops stay `0`. -/
theorem fastSwitchingThreePartClosedForm (κ γ amp : ℝ) (hDen : 1 + γ * amp ^ 2 ≠ 0) :
    ∀ m : ℕ, ∀ u v : Fin 4,
      equivariantHebbianFlow κ γ looplessUniform4 (threePartSwitchAct amp) (3 * m) u v =
        (κ ^ 3 / (1 + γ * amp ^ 2) ^ 2) ^ m * looplessUniform4 u v
  | 0, u, v => by simp [equivariantHebbianFlow]
  | m + 1, u, v => by
    have hStep : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
    rw [hStep]
    change equivariantHebbianStep κ γ
      (equivariantHebbianStep κ γ
        (equivariantHebbianStep κ γ
          (equivariantHebbianFlow κ γ looplessUniform4 (threePartSwitchAct amp) (3 * m))
          (threePartSwitchAct amp (3 * m)))
        (threePartSwitchAct amp (3 * m + 1)))
      (threePartSwitchAct amp (3 * m + 2)) u v = _
    unfold equivariantHebbianStep
    by_cases hEq : u = v
    · subst hEq
      rw [fastSwitchingThreePartClosedForm κ γ amp hDen m u u]
      simp [looplessUniform4]
    · rw [threePartOneCycleFactor κ γ amp hDen _ (3 * m) (Nat.mul_mod_right 3 m) u v hEq]
      rw [fastSwitchingThreePartClosedForm κ γ amp hDen m u v]
      rw [pow_succ']
      ring

private theorem scaleConductanceEq {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 < c) (W : V → V → ℝ) (B : Finset V) :
    conductance (fun u v => c * W u v) B = conductance W B := by
  unfold conductance cutFlux vol deg
  have hCut : (∑ u ∈ B, ∑ v ∈ Bᶜ, c * W u v) = c * ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
  have hVol : (∑ u ∈ B, ∑ v : V, c * W u v) = c * ∑ u ∈ B, ∑ v : V, W u v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
  rw [hCut, hVol, mul_div_mul_left _ _ hc.ne']

private theorem looplessUniform4Expander : IsExpander looplessUniform4 (1 / 3) := by
  intro B hNe hCompl
  have hCardPos : 0 < B.card := Finset.card_pos.mpr hNe
  have hCPos : 0 < Bᶜ.card := Finset.card_pos.mpr hCompl
  have hVol : vol looplessUniform4 B = 3 * (B.card : ℝ) := by
    unfold vol deg
    have hRow : ∀ u : Fin 4, (∑ v : Fin 4, looplessUniform4 u v) = 3 := by
      intro u; fin_cases u <;> simp [looplessUniform4, Fin.sum_univ_four] <;> norm_num
    rw [Finset.sum_congr rfl fun u _ => hRow u, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hCut : cutFlux looplessUniform4 B = (B.card : ℝ) * (Bᶜ.card : ℝ) := by
    unfold cutFlux
    have hInner : ∀ u ∈ B, (∑ v ∈ Bᶜ, looplessUniform4 u v) = (Bᶜ.card : ℝ) := by
      intro u hu
      have hTerm : ∀ v ∈ Bᶜ, looplessUniform4 u v = 1 := by
        intro v hv
        have hNe' : u ≠ v := fun hEq => (Finset.mem_compl.mp hv) (hEq ▸ hu)
        simp [looplessUniform4, hNe']
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hInner, Finset.sum_const, nsmul_eq_mul]
  have hVolGt : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hCardPos
  have hCGe1R : (1 : ℝ) ≤ (Bᶜ.card : ℝ) := by exact_mod_cast hCPos
  unfold conductance
  rw [hCut, hVol]
  have hSimp : ((B.card : ℝ) * (Bᶜ.card : ℝ)) / (3 * (B.card : ℝ)) = (Bᶜ.card : ℝ) / 3 := by
    field_simp [hVolGt.ne']
  rw [hSimp]
  linarith

/-- **Fast 3-Partition Switching Expander Wall (`fastSwitchingThreePartitionExpanderWall`):**
cycling through all three balanced bipartitions of `Fin 4` every 3 steps keeps `W_{3*m}` strictly
`S₄`-permutation-invariant and preserves the exact uniform expander lower bound `IsExpander _ (1/3)`
for ALL `m : ℕ`—fast switching smears away every cluster blanket forever. -/
theorem fastSwitchingThreePartitionExpanderWall {κ γ amp : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ) :
    ∀ m : ℕ,
      (∀ π : Equiv.Perm (Fin 4),
        permuteKernel π (equivariantHebbianFlow κ γ looplessUniform4 (threePartSwitchAct amp) (3 * m)) =
          equivariantHebbianFlow κ γ looplessUniform4 (threePartSwitchAct amp) (3 * m)) ∧
      IsExpander (equivariantHebbianFlow κ γ looplessUniform4 (threePartSwitchAct amp) (3 * m)) (1 / 3) := by
  intro m
  have hDenPos : 0 < 1 + γ * amp ^ 2 := by nlinarith [mul_nonneg hγ (sq_nonneg amp)]
  have hScalePos : 0 < (κ ^ 3 / (1 + γ * amp ^ 2) ^ 2) ^ m :=
    pow_pos (div_pos (pow_pos hκ 3) (pow_pos hDenPos 2)) m
  have hEqFun :
      equivariantHebbianFlow κ γ looplessUniform4 (threePartSwitchAct amp) (3 * m) =
        fun u v => (κ ^ 3 / (1 + γ * amp ^ 2) ^ 2) ^ m * looplessUniform4 u v := by
    funext u v
    exact fastSwitchingThreePartClosedForm κ γ amp hDenPos.ne' m u v
  refine ⟨fun π => ?_, ?_⟩
  · rw [hEqFun]
    funext u v
    unfold permuteKernel looplessUniform4
    by_cases h : π u = π v
    · have h' : u = v := π.injective h
      simp [h']
    · have h' : u ≠ v := fun hEq => h (congrArg π hEq)
      simp [h']
  · rw [hEqFun]
    intro B hNe hCompl
    rw [scaleConductanceEq hScalePos looplessUniform4 B]
    exact looplessUniform4Expander B hNe hCompl

/-- **Switching Activity Blanket vs. Smearing Dichotomy
(`switchingActivityBlanketVsSmearingDichotomy`):**
unifies (1) finite-horizon slow dwell-time condensation from any post-switch state and (2) the
periodic 3-partition fast-switching expander wall (`IsExpander _ (1/3)` forever at `3 * m`). -/
theorem switchingActivityBlanketVsSmearingDichotomy {κ γ amp : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {W₀ : V → V → ℝ}
      (_hNonneg : ∀ u v, 0 ≤ W₀ u v) {B : Finset V} {ε δ : ℝ}
      (_hε : 0 ≤ ε) (_hGap : ε < δ) {actSeq : ℕ → V → ℝ} (t₀ : ℕ)
      (_hIntraT0 : 0 < intraVol (equivariantHebbianFlow κ γ W₀ actSeq t₀) B)
      (η : ℝ) (_hη : 0 < η),
      ∃ τ_cond : ℕ, ∀ τ ≥ τ_cond,
        (∀ s < τ, SingleClusterSeparated (actSeq (t₀ + s)) B ε δ) →
          conductance (equivariantHebbianFlow κ γ W₀ actSeq (t₀ + τ)) B ≤ η) ∧
    (∀ m : ℕ,
      IsExpander (equivariantHebbianFlow κ γ looplessUniform4 (threePartSwitchAct amp) (3 * m)) (1 / 3)) := by
  refine ⟨fun {V} _ _ {W₀} hNonneg {B} {ε} {δ} hε hGap {actSeq} t₀ hIntraT0 η hη =>
    (dwellTimeBlanketCondensation hNonneg hκ hγ hε hGap t₀ hIntraT0).2 η hη,
    fun m => (fastSwitchingThreePartitionExpanderWall hκ hγ.le m).2⟩

end Dao.Analysis.Dynamics.MultiScaleSpectralBlanket
