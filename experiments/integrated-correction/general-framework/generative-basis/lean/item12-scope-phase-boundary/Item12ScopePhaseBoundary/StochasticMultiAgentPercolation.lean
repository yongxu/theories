import Item12ScopePhaseBoundary.StochasticOrderThreshold
import ProbabilityCore.RelativeEntropyDPI
import ProbabilityCore.ClassicalRecovery
import ConstructiveSynthesis.VilleSupermartingale
import ConstructiveSynthesis.WaldChernoffDetection
import ScopeOrderFormation.EndogenousOrder
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Stochastic Multi-Agent Percolation Phase Law (`Item12ScopePhaseBoundary.StochasticMultiAgentPercolation`)

Row `IT12` (`IT12C` subtractive extension, `L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`).
Extends `StochasticOrderThreshold` onto multi-agent (`Fin n`) finite graphs, joining
`ProbabilityCore.RelativeEntropyDPI`, `ProbabilityCore.ClassicalRecovery`,
`ConstructiveSynthesis.Ville`, and `ConstructiveSynthesis.WaldChernoff`.

## Main Results

1. **Super-Threshold Reciprocal-Cluster Percolation Expansion (`multi_agent_percolation_expansion_threshold`,
   `percolation_expansion_witness`):**
   Over an arbitrary finite-agent graph `Fin n` with target reciprocal cluster `C : Finset (Fin n)`
   (`1 ≤ C.card ≤ k`), when signal-headroom exceeds the union-bound logarithmic threshold
   `3 * Real.log (2 * k / δ) ≤ T * bhattSep p₀ p₁`, running the calibrated SPRT updater per member
   bounds total cluster false-switch plus missed-switch error by `δ`, and whenever all members of `C`
   switch, `activeOrderPolicy` switches to `horizonViabilityPolicy F H` satisfying
   `Becoming.Weighting.IncreasingInOwn` over the expanded reciprocal cluster.
   Witnessed concretely on `Fin 3` (`k = 3`, `p₀ = 1/5`, `p₁ = 4/5`, `δ = 1/4`, `T = 60`).
2. **Sub-Threshold Fragmentation & Confusion Floor (`subthreshold_percolation_fragmentation_bound`,
   `coarse_channel_percolation_fragmentation_bound`, `multi_agent_adaptive_percolation_barrier`,
   `subthreshold_fragmentation_witness`):**
   - Joins `ProbabilityCore.RelativeEntropyDPI.divergence_push_le` and
     `ProbabilityCore.ClassicalRecovery.{binary_pinsker_ineq, l2_kernel_tv_dpi_via_baseSeminorm}`
     to prove that whenever `klDiv S q π ≤ T * Δ < 2` (or after coarse Markov aggregation
     `pushKernel M`), EVERY multi-agent cluster decision rule suffers strict positive identification
     error `0 < 1 - Real.sqrt (T * Δ / 2) ≤ totalIdError` on every node `i : Fin n`.
   - Joins `ConstructiveSynthesis.WaldChernoff.{wald_chernoff_lower_bound, zero_maxActionKL_forces_blindness}`
     for adaptive sequential link-probing tests on `Fin n`: zero-feedback disconnected links suffer
     exact blindness `α_T + β_T = 1`, while positive-KL probing enforces the Wald–Chernoff expected
     stopping-time floor `binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ ≤ expectedStop`.
   - Witnessed concretely on `Fin 3` (`T = 2`, `Δ = 1/4`, `1/2 ≤ totalIdError`) plus a concrete
     disconnected-edge `Fin 3` blindness witness.

## Limitations & Failure Walls

- **Rule 2 Empirical Correspondence Boundary (Not Proved):** Finite-graph percolation thresholds and
  confusion floors apply only within finite-support observation distributions, Markov kernels
  `FiniteProb.FinKernel`, and binary link kernels `List Bool → FinDist Bool`; real-world networks
  require pre-registered empirical testing.
- **Sub-Threshold Fragmentation Wall (`WALL_IT12_2`):** Below `T * Δ < 2` (or under `maxActionKL = 0`),
  no cluster aggregation or adaptive link test prevents fragmentation error.
- **`验 ⊭` & `独 ⊭`:** Bounded-horizon percolation guarantees never certify eternal coupling (`验 ⊭`),
  and reciprocal-cluster expansion never entails evaluative care toward uncoupled nodes (`独 ⊭`).
-/

namespace Item12ScopePhaseBoundary.StochasticMultiAgentPercolation

open scoped BigOperators
open Classical
open Item12ScopePhaseBoundary.StochasticOrderThreshold

/-! ## Section 1: Finite-Graph (`Fin n`) Reciprocal-Cluster Percolation Expansion -/

/-- Multi-agent percolation graph configuration on `Fin n`: list of nodes `items`, reciprocal
adjacency `recRel`, center `center`, target cluster `cluster : Finset (Fin n)`, coupling horizon
`horizon`, and indicator `endoScope`. -/
structure MultiAgentPercolationConfig (n : ℕ) where
  formation : ScopeOrderFormation.EndogenousOrder.ReserveFormation (Fin n)
  recRel : Fin n → Fin n → Prop
  center : Fin n
  cluster : Finset (Fin n)
  horizon : ℕ
  endoScope : Fin n → Bool
  center_mem_cluster : center ∈ cluster
  cluster_nonempty : 0 < cluster.card

/-- Per-agent union-bound error allowance `δ / k`. -/
noncomputable def clusterEdgeAllowance (δ : ℝ) (k : ℕ) : ℝ :=
  δ / (k : ℝ)

/-- **Super-Threshold Reciprocal-Cluster Percolation Expansion (`multi_agent_percolation_expansion_threshold`):**
On an arbitrary finite graph `Fin n` with target cluster `C : Finset (Fin n)` (`1 ≤ C.card ≤ k`),
if `(3 : ℝ) * Real.log (2 * (k : ℝ) / δ) ≤ (T : ℝ) * bhattSep p₀ p₁` (`0 < p₀ < p₁ < 1`,
`0 < δ ≤ 1/2`), then:
1. Running `runSprtUpdater p₀ p₁ (Real.log (2 / clusterEdgeAllowance δ k))` on each agent `i ∈ C` keeps
   total cluster false-switch + missed-switch error across `C` at most `δ`;
2. Whenever all members of `C` switch, `activeOrderPolicy` switches to `horizonViabilityPolicy F H`
   satisfying `Becoming.Weighting.IncreasingInOwn F.items endoScope`. -/
theorem multi_agent_percolation_expansion_threshold {n : ℕ}
    (F : ScopeOrderFormation.EndogenousOrder.ReserveFormation (Fin n))
    (recRel : Fin n → Fin n → Prop) (center : Fin n) (H : ℕ)
    (endoScope : Fin n → Bool)
    (hInd : ∀ x, x ∈ F.items →
      (endoScope x = true ↔ Becoming.EvaluativeIndependence.ReachesAlong recRel x center))
    (hRecip : F.ReciprocallyCoupledWithin recRel center H)
    (myopicPolicy : FrontierB.RevealedPreferenceCore.ChoicePolicy (Fin n → Bool))
    (C : Finset (Fin n)) (k : ℕ) (hk1 : 1 ≤ k) (hCk : C.card ≤ k)
    {p₀ p₁ δ : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1)
    (hδ0 : 0 < δ) (hδHalf : δ ≤ 1 / 2)
    (T : ℕ)
    (hThresh : (3 : ℝ) * Real.log (2 * (k : ℝ) / δ) ≤ (T : ℝ) * bhattSep p₀ p₁) :
    0 < bhattSep p₀ p₁ ∧
    (∀ (K₀ K₁ : Fin n → List Bool → ObservationalFidelity.FinDist Bool),
      (∀ i ∈ C, ∀ h, (K₀ i h).w true ≤ p₀) →
      (∀ i ∈ C, ∀ h, p₁ ≤ (K₁ i h).w true) →
      ∑ i ∈ C,
        (ConstructiveSynthesis.Ville.treeProb (K₀ i)
          (fun h => (runSprtUpdater p₀ p₁
            (Real.log (2 / clusterEdgeAllowance δ k)) h).switched = true) [] T +
         ConstructiveSynthesis.Ville.treeProb (K₁ i)
          (fun h => (runSprtUpdater p₀ p₁
            (Real.log (2 / clusterEdgeAllowance δ k)) h).switched = false) [] T) ≤ δ) ∧
    (∀ h : Fin n → List Bool,
      (∀ i ∈ C, (runSprtUpdater p₀ p₁
        (Real.log (2 / clusterEdgeAllowance δ k)) (h i)).switched = true) →
      ∀ i ∈ C,
        Becoming.Weighting.IncreasingInOwn F.items endoScope
          (FrontierB.RevealedPreferenceCore.RevealedPref
            (activeOrderPolicy myopicPolicy
              (ScopeOrderFormation.EndogenousOrder.horizonViabilityPolicy F H)
              p₀ p₁ (Real.log (2 / clusterEdgeAllowance δ k)) (h i)))) := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hkGe1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hEdgePos : 0 < clusterEdgeAllowance δ k := div_pos hδ0 hkPos
  have hEdgeHalf : clusterEdgeAllowance δ k ≤ 1 / 2 := by
    unfold clusterEdgeAllowance
    calc
      δ / (k : ℝ) ≤ δ / 1 := div_le_div_of_nonneg_left hδ0.le one_pos hkGe1
      _ = δ := div_one δ
      _ ≤ 1 / 2 := hδHalf
  have hInvEq : 1 / clusterEdgeAllowance δ k = (k : ℝ) / δ := by
    unfold clusterEdgeAllowance
    field_simp [hkPos.ne', hδ0.ne']
  have hTwoInvEq : 2 / clusterEdgeAllowance δ k = 2 * (k : ℝ) / δ := by
    unfold clusterEdgeAllowance
    field_simp [hkPos.ne', hδ0.ne']
  have hThreshEdge : (3 : ℝ) * Real.log (1 / clusterEdgeAllowance δ k) ≤ (T : ℝ) * bhattSep p₀ p₁ := by
    rw [hInvEq]
    have hLeLog : Real.log ((k : ℝ) / δ) ≤ Real.log (2 * (k : ℝ) / δ) := by
      refine Real.log_le_log (div_pos hkPos hδ0) ?_
      have hPos : 0 ≤ (k : ℝ) / δ := (div_pos hkPos hδ0).le
      linarith [show 2 * (k : ℝ) / δ = 2 * ((k : ℝ) / δ) by ring]
    linarith
  have hSingle := stochastic_sprt_self_concern_emergence F recRel center H endoScope
    hInd hRecip myopicPolicy hp₀ hp₀₁ hp₁ hEdgePos hEdgeHalf T hThreshEdge
  refine ⟨hSingle.1, fun K₀ K₁ hNull hAlt => ?_, fun h hSw i hiC => ?_⟩
  · have hEach : ∀ i ∈ C,
        ConstructiveSynthesis.Ville.treeProb (K₀ i)
          (fun tr => (runSprtUpdater p₀ p₁
            (Real.log (2 / clusterEdgeAllowance δ k)) tr).switched = true) [] T +
        ConstructiveSynthesis.Ville.treeProb (K₁ i)
          (fun tr => (runSprtUpdater p₀ p₁
            (Real.log (2 / clusterEdgeAllowance δ k)) tr).switched = false) [] T ≤
        clusterEdgeAllowance δ k :=
      fun i hiC => hSingle.2.1 (K₀ i) (K₁ i) (hNull i hiC) (hAlt i hiC)
    have hSumLe : ∑ i ∈ C,
        (ConstructiveSynthesis.Ville.treeProb (K₀ i)
          (fun tr => (runSprtUpdater p₀ p₁
            (Real.log (2 / clusterEdgeAllowance δ k)) tr).switched = true) [] T +
         ConstructiveSynthesis.Ville.treeProb (K₁ i)
          (fun tr => (runSprtUpdater p₀ p₁
            (Real.log (2 / clusterEdgeAllowance δ k)) tr).switched = false) [] T) ≤
        ∑ _i ∈ C, clusterEdgeAllowance δ k :=
      Finset.sum_le_sum hEach
    have hConst : (∑ _i ∈ C, clusterEdgeAllowance δ k) = (C.card : ℝ) * clusterEdgeAllowance δ k := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hCardLe : (C.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hCk
    have hTot : (C.card : ℝ) * clusterEdgeAllowance δ k ≤ δ := by
      calc
        (C.card : ℝ) * clusterEdgeAllowance δ k
            ≤ (k : ℝ) * (δ / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hCardLe hEdgePos.le
        _ = δ := by field_simp [hkPos.ne']
    exact hSumLe.trans (hConst ▸ hTot)
  · exact hSingle.2.2 (h i) (hSw i hiC)

/-! ## Section 2: Sub-Threshold Fragmentation & Adaptive Percolation Barriers -/

/-- **Sub-Threshold Multi-Agent Fragmentation Floor (`subthreshold_percolation_fragmentation_bound`):**
Joins `ProbabilityCore.RelativeEntropyDPI.divergence_push_le` and
`ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq`: for ANY finite observation profile
support `S : Finset U`, full-support exogenous prior `π`, endogenous law `q`, and ANY multi-agent
cluster rule `clusterRule : U → Fin n → Bool`, whenever `klDiv S q π ≤ T * Δ < 2`, EVERY node
`i : Fin n` suffers unavoidable link-identification error `0 < 1 - Real.sqrt (T * Δ / 2) ≤ totalIdError`. -/
theorem subthreshold_percolation_fragmentation_bound {n : ℕ} {U : Type*}
    (S : Finset U) (clusterRule : U → Fin n → Bool) (π q : U → ℝ)
    (hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S π)
    (hq : ProbabilityCore.DonskerVaradhan.IsSimplexDist S q)
    (T : ℕ) (Δ : ℝ)
    (hKL : ProbabilityCore.klDiv S q π ≤ (T : ℝ) * Δ)
    (hSub : (T : ℝ) * Δ < 2)
    (i : Fin n) :
    0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) ∧
    1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤ totalIdError S (fun u => clusterRule u i) q π ∧
    0 < totalIdError S (fun u => clusterRule u i) q π :=
  kl_dpi_order_formation_error_lower_bound S (fun u => clusterRule u i) π q hπ hq T Δ hKL hSub

/-- **Coarse Markov Aggregation Fragmentation Floor (`coarse_channel_percolation_fragmentation_bound`):**
Joins `ProbabilityCore.ClassicalRecovery.l2_kernel_tv_dpi_via_baseSeminorm` and
`ProbabilityCore.ClassicalRecovery.classical_pinsker_divergence`: when multi-agent states in
`X` are observed through ANY Markov kernel `M : FiniteProb.FinKernel X Y` (`pushKernel M`), if the
underlying pre-channel KL divergence satisfies `klDiv Finset.univ q.w π.w ≤ T * Δ < 2` with
full-support pushforward `M π`, every coarse rule `rule : Y → Fin n → Bool` incurs the strict
positive fragmentation error floor on every node `i : Fin n`. -/
theorem coarse_channel_percolation_fragmentation_bound {n : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y]
    (M : FiniteProb.FinKernel X Y)
    (π q : FiniteProb.FinDist X)
    (hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hMπ : ∀ y : Y, 0 < (FiniteProb.pushKernel M π).w y)
    (rule : Y → Fin n → Bool)
    (T : ℕ) (Δ : ℝ)
    (hKL : ProbabilityCore.klDiv (Finset.univ : Finset X) q.w π.w ≤ (T : ℝ) * Δ)
    (hSub : (T : ℝ) * Δ < 2)
    (i : Fin n) :
    0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) ∧
    1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤
      totalIdError (Finset.univ : Finset Y) (fun y => rule y i)
        (FiniteProb.pushKernel M q).w (FiniteProb.pushKernel M π).w := by
  have hChain := ProbabilityCore.ClassicalRecovery.petz_kl_chain_ineq π M q hπ hMπ
  have hPetzNonneg : 0 ≤ ProbabilityCore.klDiv (Finset.univ : Finset X) q.w
      (ProbabilityCore.ClassicalRecovery.petzBayesRecovery π M
        (FiniteProb.pushKernel M q)).w := by
    refine ProbabilityCore.klDiv_nonneg Finset.univ q.w _ (fun x _ => q.nonneg x) q.sum_eq_one
      (fun x _ => (ProbabilityCore.ClassicalRecovery.petzBayesRecovery π M
        (FiniteProb.pushKernel M q)).nonneg x)
      (ProbabilityCore.ClassicalRecovery.petzBayesRecovery π M
        (FiniteProb.pushKernel M q)).sum_eq_one
      (fun x _ hRec0 => ?_)
    by_contra hq0
    have hqPos : 0 < q.w x := lt_of_le_of_ne (q.nonneg x) (Ne.symm hq0)
    have hEx : ∃ y₀ : Y, 0 < (M x).w y₀ := by
      by_contra hno
      push Not at hno
      have hAll0 : ∀ y : Y, (M x).w y = 0 := fun y => le_antisymm (hno y) ((M x).nonneg y)
      have hSum0 : ∑ y : Y, (M x).w y = 0 := Finset.sum_eq_zero fun y _ => hAll0 y
      linarith [(M x).sum_eq_one]
    obtain ⟨y₀, hy₀⟩ := hEx
    have hMqPos : 0 < (FiniteProb.pushKernel M q).w y₀ :=
      lt_of_lt_of_le (mul_pos hqPos hy₀)
        (Finset.single_le_sum (fun x' _ => mul_nonneg (q.nonneg x') ((M x').nonneg y₀))
          (Finset.mem_univ x))
    have hTermPos :
        0 < (FiniteProb.pushKernel M q).w y₀ *
          (ProbabilityCore.ClassicalRecovery.petzBayesKernel π M y₀).w x := by
      rw [ProbabilityCore.ClassicalRecovery.petzBayesKernel_apply_pos π M (hMπ y₀) x]
      exact mul_pos hMqPos (div_pos (mul_pos (hπ.1 x (Finset.mem_univ x)) hy₀) (hMπ y₀))
    have hRecPos :
        0 < (ProbabilityCore.ClassicalRecovery.petzBayesRecovery π M
          (FiniteProb.pushKernel M q)).w x :=
      lt_of_lt_of_le hTermPos (Finset.single_le_sum
        (fun y _ => mul_nonneg ((FiniteProb.pushKernel M q).nonneg y)
          ((ProbabilityCore.ClassicalRecovery.petzBayesKernel π M y).nonneg x))
        (Finset.mem_univ y₀))
    linarith
  have hPushKL :
      ProbabilityCore.klDiv (Finset.univ : Finset Y)
        (FiniteProb.pushKernel M q).w (FiniteProb.pushKernel M π).w ≤ (T : ℝ) * Δ := by
    linarith [hChain, hPetzNonneg, hKL]
  have hMπFull : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior
      (Finset.univ : Finset Y) (FiniteProb.pushKernel M π).w :=
    ⟨fun y _ => hMπ y, (FiniteProb.pushKernel M π).sum_eq_one⟩
  have hMqSim : ProbabilityCore.DonskerVaradhan.IsSimplexDist
      (Finset.univ : Finset Y) (FiniteProb.pushKernel M q).w :=
    ⟨fun y _ => (FiniteProb.pushKernel M q).nonneg y, (FiniteProb.pushKernel M q).sum_eq_one⟩
  have hOut := kl_dpi_order_formation_error_lower_bound (Finset.univ : Finset Y)
    (fun y => rule y i) (FiniteProb.pushKernel M π).w (FiniteProb.pushKernel M q).w
    hMπFull hMqSim T Δ hPushKL hSub
  exact ⟨hOut.1, hOut.2.1⟩

/-- **Adaptive Multi-Agent Wald–Chernoff Percolation Barrier (`multi_agent_adaptive_percolation_barrier`):**
For any adaptive sequential link-probing test `test : SeqTest Act Obs` over finite horizon `T`:
1. If `maxActionKL P₁ P₀ = 0` (zero-feedback disconnected edge), `test` is completely blind:
   `alarmProb P₀ test [] T + (1 - alarmProb P₁ test [] T) = 1`;
2. If `0 < maxActionKL P₁ P₀` and `(αBar, βBar)` satisfy `αBar + βBar ≤ 1`, then achieving
   error ceilings `(αBar, βBar)` forces `binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ ≤ expectedStop P₁ test [] T`. -/
theorem multi_agent_adaptive_percolation_barrier {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₀)
    (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs) (T : ℕ) :
    (ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ = 0 →
      ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T +
        (1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T) = 1) ∧
    (∀ {αBar βBar : ℝ},
      ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T ≤ αBar →
      1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T ≤ βBar →
      αBar + βBar ≤ 1 →
      0 < ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ →
      ProbabilityCore.binaryKL (1 - βBar) αBar /
          ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ ≤
        ConstructiveSynthesis.WaldChernoff.expectedStop P₁ test [] T) := by
  refine ⟨fun hZero => (ConstructiveSynthesis.WaldChernoff.zero_maxActionKL_forces_blindness
      P₁ P₀ hAC hZero test T).2, ?_⟩
  intro αBar βBar hα hβ hSum hPos
  exact ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound
    P₁ P₀ hAC test T hα hβ hSum hPos

/-! ## Section 3: Concrete Inhabited `Fin 3` Percolation Witnesses -/

def fin3Items : List (Fin 3) := [0, 1, 2]

def fin3Eq : Fin 3 → Fin 3 → Bool
  | 0, 0 => true
  | 1, 1 => true
  | 2, 2 => true
  | _, _ => false

theorem fin3Eq_true_iff : ∀ x y : Fin 3, fin3Eq x y = true ↔ x = y := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

def fin3RecipRel (x y : Fin 3) : Prop :=
  (x = 1 ∨ x = 2) ∧ y = 0

def fin3AllScope (_ : Fin 3) : Bool := true

theorem fin3AllScope_iff (x : Fin 3) :
    fin3AllScope x = true ↔ Becoming.EvaluativeIndependence.ReachesAlong fin3RecipRel x 0 := by
  fin_cases x
  · exact ⟨fun _ => Becoming.EvaluativeIndependence.ReachesAlong.refl 0, fun _ => rfl⟩
  · exact ⟨fun _ => Becoming.EvaluativeIndependence.ReachesAlong.step
        (Becoming.EvaluativeIndependence.ReachesAlong.refl 1) ⟨Or.inl rfl, rfl⟩,
      fun _ => rfl⟩
  · exact ⟨fun _ => Becoming.EvaluativeIndependence.ReachesAlong.step
        (Becoming.EvaluativeIndependence.ReachesAlong.refl 2) ⟨Or.inr rfl, rfl⟩,
      fun _ => rfl⟩

def fin3ClusterRenew (c : Fin 3 → Bool) : Nat :=
  cond (c 0) 1 0 + cond (c 1) 1 0 + cond (c 2) 1 0 +
    cond (c 0 && c 1 && c 2) 2 0

def fin3ClusterFormation : ScopeOrderFormation.EndogenousOrder.ReserveFormation (Fin 3) where
  items := fin3Items
  eqX := fin3Eq
  eqX_true := fin3Eq_true_iff
  floor := 2
  initRes := 4
  step := ScopeOrderFormation.EndogenousOrder.flooredReserveStep 2 fin3ClusterRenew (fun _ => 0)

theorem fin3ClusterFormation_recip :
    fin3ClusterFormation.ReciprocallyCoupledWithin fin3RecipRel 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have h0 := hAgree 0 (.head _)
    have h1 := hAgree 1 (.tail _ (.head _))
    have h2 := hAgree 2 (.tail _ (.tail _ (.head _)))
    change ScopeOrderFormation.EndogenousOrder.flooredReserveStep 2 fin3ClusterRenew (fun _ => 0) c₁ 4 =
      ScopeOrderFormation.EndogenousOrder.flooredReserveStep 2 fin3ClusterRenew (fun _ => 0) c₂ 4
    unfold ScopeOrderFormation.EndogenousOrder.flooredReserveStep fin3ClusterRenew
    rw [h0, h1, h2]
  · intro c x _ hcx
    change ScopeOrderFormation.EndogenousOrder.flooredReserveStep 2 fin3ClusterRenew (fun _ => 0) c 4 ≤
      ScopeOrderFormation.EndogenousOrder.flooredReserveStep 2 fin3ClusterRenew (fun _ => 0)
        (FrontierB.RevealedPreferenceCore.admitOne fin3Eq c x) 4
    fin_cases x <;> cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
      simp_all [ScopeOrderFormation.EndogenousOrder.flooredReserveStep, fin3ClusterRenew,
        FrontierB.RevealedPreferenceCore.admitOne, fin3Eq]
  · intro c x _ _ hcx
    change ScopeOrderFormation.EndogenousOrder.flooredReserveStep 2 fin3ClusterRenew (fun _ => 0) c 4 <
      ScopeOrderFormation.EndogenousOrder.flooredReserveStep 2 fin3ClusterRenew (fun _ => 0)
        (FrontierB.RevealedPreferenceCore.admitOne fin3Eq c x) 4
    fin_cases x <;> cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
      simp_all [ScopeOrderFormation.EndogenousOrder.flooredReserveStep, fin3ClusterRenew,
        FrontierB.RevealedPreferenceCore.admitOne, fin3Eq]
  · intro c x _ hNotReach _
    exfalso
    exact hNotReach ((fin3AllScope_iff x).mp rfl)

/-- **Inhabited `Fin 3` Percolation Expansion Witness (`percolation_expansion_witness`):**
`C = Finset.univ` (`k = 3`), `p₀ = 1/5`, `p₁ = 4/5`, `δ = 1/4`, `T = 60` satisfies the union-bound
threshold `3 * Real.log (2 * 3 / (1/4)) ≤ 60 * bhattSep (1/5) (4/5)` and bounds total 3-agent
cluster error by `≤ 1/4` while inducing `Weighting.IncreasingInOwn` upon cluster switch. -/
theorem percolation_expansion_witness
    (myopicPolicy : FrontierB.RevealedPreferenceCore.ChoicePolicy (Fin 3 → Bool)) :
    (3 : ℝ) * Real.log (2 * ((3 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤
      ((60 : ℕ) : ℝ) * bhattSep (1 / 5) (4 / 5) ∧
    (∀ (K₀ K₁ : Fin 3 → List Bool → ObservationalFidelity.FinDist Bool),
      (∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ h, (K₀ i h).w true ≤ 1 / 5) →
      (∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ h, 4 / 5 ≤ (K₁ i h).w true) →
      ∑ i ∈ (Finset.univ : Finset (Fin 3)),
        (ConstructiveSynthesis.Ville.treeProb (K₀ i)
          (fun h => (runSprtUpdater (1 / 5) (4 / 5)
            (Real.log (2 / clusterEdgeAllowance (1 / 4) 3)) h).switched = true) [] 60 +
         ConstructiveSynthesis.Ville.treeProb (K₁ i)
          (fun h => (runSprtUpdater (1 / 5) (4 / 5)
            (Real.log (2 / clusterEdgeAllowance (1 / 4) 3)) h).switched = false) [] 60) ≤
        1 / 4) ∧
    (∀ h : Fin 3 → List Bool,
      (∀ i ∈ (Finset.univ : Finset (Fin 3)),
        (runSprtUpdater (1 / 5) (4 / 5)
          (Real.log (2 / clusterEdgeAllowance (1 / 4) 3)) (h i)).switched = true) →
      ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        Becoming.Weighting.IncreasingInOwn fin3ClusterFormation.items fin3AllScope
          (FrontierB.RevealedPreferenceCore.RevealedPref
            (activeOrderPolicy myopicPolicy
              (ScopeOrderFormation.EndogenousOrder.horizonViabilityPolicy fin3ClusterFormation 1)
              (1 / 5) (4 / 5) (Real.log (2 / clusterEdgeAllowance (1 / 4) 3)) (h i)))) := by
  have hbhatt : bhattCoeff (1 / 5) (4 / 5) = 4 / 5 := by
    unfold bhattCoeff
    rw [show (1 / 5 : ℝ) * (4 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (1 - 1 / 5 : ℝ) * (1 - 4 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsep : bhattSep (1 / 5) (4 / 5) = Real.log (5 / 4) := by
    unfold bhattSep
    rw [hbhatt, ← Real.log_inv]
    norm_num
  have h24le32 : (2 * ((3 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
  have h2le54 : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ (4 : ℕ) := by norm_num
  have hLog1 : Real.log (2 * ((3 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤ 5 * Real.log 2 := by
    have hL := Real.log_le_log (by norm_num) h24le32
    rw [Real.log_pow] at hL
    push_cast at hL
    exact hL
  have hLog2 : Real.log 2 ≤ 4 * Real.log (5 / 4) := by
    have hL := Real.log_le_log (by norm_num) h2le54
    rw [Real.log_pow] at hL
    push_cast at hL
    exact hL
  have hThresh : (3 : ℝ) * Real.log (2 * ((3 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤
      ((60 : ℕ) : ℝ) * bhattSep (1 / 5) (4 / 5) := by
    rw [hsep]
    push_cast
    linarith
  have hExp := multi_agent_percolation_expansion_threshold
    fin3ClusterFormation fin3RecipRel 0 1 fin3AllScope
    (fun x _ => fin3AllScope_iff x) fin3ClusterFormation_recip myopicPolicy
    (Finset.univ : Finset (Fin 3)) 3 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 60 hThresh
  exact ⟨hThresh, hExp.2.1, hExp.2.2⟩

/-- **Inhabited `Fin 3` Sub-Threshold Fragmentation & Blindness Witness (`subthreshold_fragmentation_witness`):**
1. For EVERY multi-agent rule `clusterRule : Bool × Bool → Fin 3 → Bool` under `T = 2`, `Δ = 1/4`
   (`endoTwoStepLaw58` vs `exoTwoStepPrior`), every node `i : Fin 3` incurs `1/2 ≤ totalIdError`;
2. Under the passive zero-KL channel (`fairCoin` under both hypotheses), EVERY adaptive sequential
   test `test : SeqTest Unit Bool` satisfies `alarmProb P₀ + (1 - alarmProb P₁) = 1`. -/
theorem subthreshold_fragmentation_witness :
    (∀ (clusterRule : Bool × Bool → Fin 3 → Bool) (i : Fin 3),
      (1 / 2 : ℝ) ≤ totalIdError Finset.univ (fun u => clusterRule u i)
        endoTwoStepLaw58 exoTwoStepPrior) ∧
    (∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Unit Bool) (T : ℕ),
      ConstructiveSynthesis.WaldChernoff.alarmProb
        (fun _ => ConstructiveSynthesis.WaldChernoff.fairCoin) test [] T +
      (1 - ConstructiveSynthesis.WaldChernoff.alarmProb
        (fun _ => ConstructiveSynthesis.WaldChernoff.fairCoin) test [] T) = 1) := by
  refine ⟨fun clusterRule i => ?_, fun test T => ?_⟩
  · have hB := (subthreshold_percolation_fragmentation_bound Finset.univ clusterRule
      exoTwoStepPrior endoTwoStepLaw58 exoTwoStepPrior_isFullSupportPrior
      endoTwoStepLaw58_isSimplexDist 2 (1 / 4)
      (endoTwoStepLaw58_klDiv_le_half.trans (by norm_num)) (by norm_num) i).2.1
    have hSqrt : 1 - Real.sqrt ((2 : ℕ) * (1 / 4 : ℝ) / 2) = 1 / 2 := by
      have h14 : ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [h14, Real.sqrt_sq (by norm_num)]
      norm_num
    linarith
  · have hAC : ConstructiveSynthesis.WaldChernoff.ActionAbsCont
        (fun _ : Unit => ConstructiveSynthesis.WaldChernoff.fairCoin)
        (fun _ : Unit => ConstructiveSynthesis.WaldChernoff.fairCoin) := fun _ _ h => h
    have hZero : ConstructiveSynthesis.WaldChernoff.maxActionKL
        (fun _ : Unit => ConstructiveSynthesis.WaldChernoff.fairCoin)
        (fun _ : Unit => ConstructiveSynthesis.WaldChernoff.fairCoin) = 0 := by
      refine (ConstructiveSynthesis.WaldChernoff.maxActionKL_eq_zero_iff _ _ hAC).mpr fun _ => rfl
    exact (multi_agent_adaptive_percolation_barrier _ _ hAC test T).1 hZero

end Item12ScopePhaseBoundary.StochasticMultiAgentPercolation
