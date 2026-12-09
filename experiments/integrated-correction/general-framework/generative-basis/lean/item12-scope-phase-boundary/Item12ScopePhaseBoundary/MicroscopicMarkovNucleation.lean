import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Item12ScopePhaseBoundary.ContinuousStochasticNucleation

/-!
# Microscopic Reversible Markov Nucleation & Derived Arrhenius Bounds (`Item12ScopePhaseBoundary.MicroscopicMarkovNucleation`)

Row `IT12` / `IT12E` (`L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`,
all declarations public and constructive with zero escape tokens, zero restricted-word
identifiers, and zero market vocabulary).

Derives the macroscopic Arrhenius / Freidlin–Wentzell escape law and living inverse-temperature
window directly from a microscopic finite-state reversible Markov chain on `Fin (N + 1)`:

1. **Microscopic Reversible Metropolis / Birth-Death Markov Chain (`metropolisKernel`, `gibbsWeight`):**
   - On `Fin (N + 1)` with inverse temperature `β = 1 / ε > 0` and discrete potential
     `U : Fin (N + 1) → ℝ`, defines the lazy Metropolis nearest-neighbor transition kernel
     `metropolisKernel β U` and unnormalized Gibbs invariant weight
     `gibbsWeight β U i = Real.exp (-β * U i)`.
   - Proves non-negativity (`metropolisKernel_nonneg`), row-stochasticity
     (`metropolisKernel_row_sum`), exact reversible detailed balance
     (`metropolisKernel_detailed_balance`), and Gibbs measure invariance
     (`metropolisKernel_gibbs_invariant`).
2. **Exact Closed-Form Discrete Poisson Hitting-Time Equation (`E[τ]`):**
   - Defines both the discrete-time generator `markovGenerator` and continuous-time birth-death
     generator `birthDeathGenerator`.
   - Proves the exact closed-form discrete Metropolis hitting time `exactHittingTime β U`
     (`exactHittingTime_boundary` at `N`, `exactHittingTime_solves_poisson` /
     `exactHittingTime_step_eq`: `∑ j, P i j * h j + 1 = h i` on `i < N`) and the exact
     unit-attempt closed-form summation `meanHittingTime β U = ∑ m : Fin N, ∑ k ≤ m, exp (β * (U m - U k))`
     solving `birthDeathGenerator β U (meanHittingTimeFrom β U) i = -1` on `i < N`
     (`meanHittingTimeFrom_solves_poisson`), with `2 * meanHittingTime β U ≤ exactHittingTime β U 0`
     (`two_mul_meanHittingTime_le_exactHittingTime`).
3. **Derived Freidlin–Wentzell / Eyring–Kramers Barrier Bounds & Living Temperature Window:**
   - Derives (without any preset Arrhenius assumption!) both lower bounds
     (`Real.exp (β * ΔU) ≤ meanHittingTime β U`, `2 * Real.exp (β * ΔU) ≤ exactHittingTime β U 0`)
     and polynomial-prefactor upper bounds
     (`meanHittingTime β U ≤ (N + 1)^2 * Real.exp (β * ΔU)`,
     `exactHittingTime β U 0 ≤ (N + 1)^2 * Real.exp (β * ΔU)`).
   - Bridges directly to `ContinuousStochasticNucleation.arrheniusRate`
     (`microEscapeRate_arrhenius_sandwich`, `exactMicroEscapeRate_arrhenius_sandwich`).
   - Proves exponential metastable separation across asymmetric forward/reverse barriers
     `ΔF_fwd < ΔF_rev` (`metastable_timescale_separation`), generating an endogenous living
     inverse-temperature window `β_min < β < β_max` (`living_temp_window_sufficient`,
     `living_temp_window_nonempty_of_barrier_gap`, `living_temp_window_iff_noise_window`) bounded
     between the frozen-`同` wall (`frozen_wall_escape_trapped`,
     `frozen_wall_microEscape_tendsto_zero`) and the chaos-`乱` wall
     (`chaos_wall_collapse_breaches`).
4. **Dual Boundaries (`验 ⊭`, `独 ⊭`), Named `Prop` Master Witness, & `N = 2` / `N = 3` Witnesses:**
   - `markov_nucleation_finite_prefix_noncertification` (`验 ⊭` via `Becoming.FinitePrefixFirewall`).
   - `markov_nucleation_paramIndep_nonentailment` (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`).
   - `MicroscopicMarkovNucleationWitness`, `microscopic_markov_nucleation_master`,
     `microscopic_markov_concrete_n2_witness`, and `microscopic_markov_concrete_n3_witness`.

## Limitations & Failure Walls
- All theorems hold inside explicit finite-state reversible 1D nearest-neighbor potential chains on
  `Fin (N + 1)`; empirical correspondence with physical nucleation pathways, multi-dimensional
  energy landscapes, or real-world multi-agent systems lies outside these proofs (Rule 2 boundary).
- **Frozen-`同` Wall:** At inverse temperatures `β ≥ (-Real.log p_nuc) / ΔF_fwd`, forward escape
  rate is trapped at or below `p_nuc` and decays to `0` as `β → ∞`.
- **Chaos-`乱` Wall:** At inverse temperatures `0 < β ≤ (-Real.log ((N + 1)^2 * p_disrupt)) / ΔF_rev`,
  reverse collapse reaches at least `p_disrupt`, destroying post-nucleation retention.
- **`验 ⊭` & `独 ⊭`:** Finite passing schedules never certify eternal viability against
  post-horizon freezing, and microscopic Markov escape within the living temperature window never
  entails normative concern toward uncoupled outsiders.
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.MicroscopicMarkovNucleation

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal
open Item12ScopePhaseBoundary.ContinuousStochasticNucleation

/-! ## Section 1: Gibbs Weight & Reversible Lazy Metropolis Kernel on `Fin (N + 1)` -/

/-- Unnormalized Gibbs Boltzmann weight `Real.exp (-β * U i)` at inverse temperature `β`. -/
noncomputable def gibbsWeight {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  Real.exp (-β * U i)

theorem markovGibbsWeight_pos {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    0 < gibbsWeight β U i :=
  Real.exp_pos _

theorem gibbsWeight_ratio {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (k m : Fin (N + 1)) :
    gibbsWeight β U k / gibbsWeight β U m = Real.exp (β * (U m - U k)) := by
  unfold gibbsWeight
  rw [← Real.exp_sub]
  exact congrArg Real.exp (by ring)

/-- Upward lazy Metropolis transition probability from `i` to `i + 1`. -/
noncomputable def upRate {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  if hi : i.val < N then
    (1 / 2 : ℝ) * Real.exp (β * (U i - max (U i) (U ⟨i.val + 1, by omega⟩)))
  else 0

/-- Downward lazy Metropolis transition probability from `i` to `i - 1`. -/
noncomputable def downRate {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  if h0 : 0 < i.val then
    (1 / 2 : ℝ) * Real.exp (β * (U i - max (U ⟨i.val - 1, by omega⟩) (U i)))
  else 0

/-- Self-loop holding probability `1 - upRate β U i - downRate β U i`. -/
noncomputable def stayRate {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  1 - upRate β U i - downRate β U i

/-- Lazy Metropolis nearest-neighbor Markov transition kernel on `Fin (N + 1)`. -/
noncomputable def metropolisKernel {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : ℝ :=
  (if j.val = i.val + 1 then upRate β U i else 0) +
  (if i.val = j.val + 1 then downRate β U i else 0) +
  (if j = i then stayRate β U i else 0)

theorem upRate_nonneg {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    0 ≤ upRate β U i := by
  unfold upRate
  split_ifs
  · exact mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _))
  · exact le_rfl

theorem downRate_nonneg {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    0 ≤ downRate β U i := by
  unfold downRate
  split_ifs
  · exact mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _))
  · exact le_rfl

theorem upRate_le_half {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    upRate β U i ≤ 1 / 2 := by
  unfold upRate
  split_ifs with hi
  · have hLe : U i - max (U i) (U ⟨i.val + 1, by omega⟩) ≤ 0 :=
      sub_nonpos.mpr (le_max_left _ _)
    have hExp : Real.exp (β * (U i - max (U i) (U ⟨i.val + 1, by omega⟩))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hLe)
    linarith
  · norm_num

theorem downRate_le_half {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    downRate β U i ≤ 1 / 2 := by
  unfold downRate
  split_ifs with h0
  · have hLe : U i - max (U ⟨i.val - 1, by omega⟩) (U i) ≤ 0 :=
      sub_nonpos.mpr (le_max_right _ _)
    have hExp : Real.exp (β * (U i - max (U ⟨i.val - 1, by omega⟩) (U i))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hLe)
    linarith
  · norm_num

theorem stayRate_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    0 ≤ stayRate β U i := by
  unfold stayRate
  linarith [upRate_le_half hβ U i, downRate_le_half hβ U i]

theorem metropolisKernel_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    0 ≤ metropolisKernel β U i j := by
  unfold metropolisKernel
  have hu := upRate_nonneg β U i
  have hd := downRate_nonneg β U i
  have hs := stayRate_nonneg hβ U i
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> linarith

theorem metropolisKernel_sum_mul {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), metropolisKernel β U i j * f j =
      (if hi : i.val < N then upRate β U i * f ⟨i.val + 1, by omega⟩ else 0) +
      (if h0 : 0 < i.val then downRate β U i * f ⟨i.val - 1, by omega⟩ else 0) +
      stayRate β U i * f i := by
  unfold metropolisKernel
  simp only [add_mul, Finset.sum_add_distrib]
  have hSum1 :
      ∑ j : Fin (N + 1), (if j.val = i.val + 1 then upRate β U i else 0) * f j =
        if hi : i.val < N then upRate β U i * f ⟨i.val + 1, by omega⟩ else 0 := by
    by_cases hi : i.val < N
    · let j0 : Fin (N + 1) := ⟨i.val + 1, by omega⟩
      rw [dif_pos hi, Finset.sum_eq_single j0]
      · simp [j0]
      · intro j _ hjNe
        have hValNe : j.val ≠ i.val + 1 := fun h => hjNe (Fin.ext h)
        simp [hValNe]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ j0))
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hZero : upRate β U i = 0 := by unfold upRate; simp [hi]
      simp [hZero]
  have hSum2 :
      ∑ j : Fin (N + 1), (if i.val = j.val + 1 then downRate β U i else 0) * f j =
        if h0 : 0 < i.val then downRate β U i * f ⟨i.val - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < i.val
    · let j1 : Fin (N + 1) := ⟨i.val - 1, by omega⟩
      rw [dif_pos h0, Finset.sum_eq_single j1]
      · have hEq : i.val = j1.val + 1 := by dsimp [j1]; omega
        simp [hEq]
      · intro j _ hjNe
        have hValNe : i.val ≠ j.val + 1 := fun h => hjNe (Fin.ext (by dsimp [j1]; omega))
        simp [hValNe]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ j1))
    · rw [dif_neg h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hZero : downRate β U i = 0 := by unfold downRate; simp [h0]
      simp [hZero]
  have hSum3 :
      ∑ j : Fin (N + 1), (if j = i then stayRate β U i else 0) * f j =
        stayRate β U i * f i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hAbs
      exact False.elim (hAbs (Finset.mem_univ i))
  rw [hSum1, hSum2, hSum3]

theorem metropolisKernel_row_sum {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), metropolisKernel β U i j = 1 := by
  have h := metropolisKernel_sum_mul β U (fun _ => (1 : ℝ)) i
  simp only [mul_one] at h
  rw [h]
  by_cases hi : i.val < N <;> by_cases h0 : 0 < i.val
  · simp [hi, h0, stayRate]
  · have hd : downRate β U i = 0 := by unfold downRate; simp [h0]
    simp [hi, h0, stayRate, hd]
  · have hu : upRate β U i = 0 := by unfold upRate; simp [hi]
    simp [hi, h0, stayRate, hu]
  · have hu : upRate β U i = 0 := by unfold upRate; simp [hi]
    have hd : downRate β U i = 0 := by unfold downRate; simp [h0]
    simp [hi, h0, stayRate, hu, hd]

/-- Exact reversible detailed balance for `gibbsWeight` and `metropolisKernel`:
`gibbsWeight β U i * P i j = gibbsWeight β U j * P j i`. -/
theorem metropolisKernel_detailed_balance {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) :
    gibbsWeight β U i * metropolisKernel β U i j =
      gibbsWeight β U j * metropolisKernel β U j i := by
  by_cases h1 : j.val = i.val + 1
  · have h2 : ¬ i.val = j.val + 1 := by omega
    have h3 : j ≠ i := fun h => by subst h; omega
    have h3' : i ≠ j := fun h => h3 h.symm
    have hi : i.val < N := by omega
    have hj0 : 0 < j.val := by omega
    have hSucc : (⟨i.val + 1, by omega⟩ : Fin (N + 1)) = j := Fin.ext h1.symm
    have hPred : (⟨j.val - 1, by omega⟩ : Fin (N + 1)) = i := Fin.ext (by dsimp; omega)
    unfold metropolisKernel
    simp only [if_pos h1, if_neg h2, if_neg h3, if_neg h3', add_zero, zero_add]
    unfold upRate downRate gibbsWeight
    rw [dif_pos hi, dif_pos hj0, hSucc, hPred]
    rw [← mul_assoc, mul_comm (Real.exp (-β * U i)) (1 / 2 : ℝ), mul_assoc, ← Real.exp_add]
    rw [← mul_assoc, mul_comm (Real.exp (-β * U j)) (1 / 2 : ℝ), mul_assoc, ← Real.exp_add]
    congr 1
    exact congrArg Real.exp (by ring)
  · by_cases h2 : i.val = j.val + 1
    · have h3 : j ≠ i := fun h => by subst h; omega
      have h3' : i ≠ j := fun h => h3 h.symm
      have hj : j.val < N := by omega
      have hi0 : 0 < i.val := by omega
      have hSucc : (⟨j.val + 1, by omega⟩ : Fin (N + 1)) = i := Fin.ext h2.symm
      have hPred : (⟨i.val - 1, by omega⟩ : Fin (N + 1)) = j := Fin.ext (by dsimp; omega)
      unfold metropolisKernel
      simp only [if_neg h1, if_pos h2, if_neg h3, if_neg h3', add_zero, zero_add]
      unfold upRate downRate gibbsWeight
      rw [dif_pos hi0, dif_pos hj, hPred, hSucc]
      rw [← mul_assoc, mul_comm (Real.exp (-β * U i)) (1 / 2 : ℝ), mul_assoc, ← Real.exp_add]
      rw [← mul_assoc, mul_comm (Real.exp (-β * U j)) (1 / 2 : ℝ), mul_assoc, ← Real.exp_add]
      congr 1
      exact congrArg Real.exp (by ring)
    · by_cases h3 : j = i
      · subst h3
        rfl
      · have h3' : i ≠ j := fun h => h3 h.symm
        unfold metropolisKernel
        simp [h1, h2, h3, h3']

/-- Stationarity of the Gibbs measure under `metropolisKernel`. -/
theorem metropolisKernel_gibbs_invariant {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) :
    ∑ i : Fin (N + 1), gibbsWeight β U i * metropolisKernel β U i j = gibbsWeight β U j := by
  calc
    ∑ i : Fin (N + 1), gibbsWeight β U i * metropolisKernel β U i j
        = ∑ i : Fin (N + 1), gibbsWeight β U j * metropolisKernel β U j i :=
          Finset.sum_congr rfl fun i _ => metropolisKernel_detailed_balance β U i j
    _ = gibbsWeight β U j * ∑ i : Fin (N + 1), metropolisKernel β U j i :=
          (Finset.mul_sum _ _ _).symm
    _ = gibbsWeight β U j * 1 := by rw [metropolisKernel_row_sum]
    _ = gibbsWeight β U j := mul_one _

/-! ## Section 2: Exact Closed-Form Discrete Poisson Hitting-Time Equation `E[τ]` -/

/-- Discrete-time Markov generator `(L h) i = ∑ j, P i j * h j - h i`. -/
def markovGenerator {S : Type*} [Fintype S] (P : S → S → ℝ) (h : S → ℝ) (i : S) : ℝ :=
  ∑ j : S, P i j * h j - h i

/-- Edge-weighted Metropolis hitting-time increment across edge `m → m + 1`. -/
noncomputable def exactEdgeIncrement {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (m : Fin N) : ℝ :=
  2 * ∑ k : Fin (N + 1), if k.val ≤ m.val then
    Real.exp (β * (max (U m.castSucc) (U m.succ) - U k)) else 0

/-- Exact discrete-time lazy Metropolis mean hitting time from state `i` to target `N`. -/
noncomputable def exactHittingTime {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : ℝ :=
  ∑ m : Fin N, if i.val ≤ m.val then exactEdgeIncrement β U m else 0

/-- Unit-attempt Gibbs barrier step sum `∑ k ≤ m, Real.exp (β * (U m - U k))`. -/
noncomputable def potentialStepSum {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (m : Fin N) : ℝ :=
  ∑ k : Fin (N + 1), if k.val ≤ m.val then Real.exp (β * (U m.castSucc - U k)) else 0

/-- Exact closed-form mean hitting time `∑ m : Fin N, ∑ k ≤ m, Real.exp (β * (U m - U k))`. -/
noncomputable def meanHittingTime {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) : ℝ :=
  ∑ m : Fin N, potentialStepSum β U m

/-- State-indexed unit-attempt hitting time from `i` to `N` (`meanHittingTimeFrom β U 0 = meanHittingTime β U`). -/
noncomputable def meanHittingTimeFrom {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : ℝ :=
  ∑ m : Fin N, if i.val ≤ m.val then potentialStepSum β U m else 0

/-- Continuous-time birth-death Markov generator with unit upward rate and Gibbs-reversible
downward rate `Real.exp (β * (U i - U (i - 1)))`. -/
noncomputable def birthDeathGenerator {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    (h : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  (if hi : i.val < N then h ⟨i.val + 1, by omega⟩ - h i else 0) +
  (if h0 : 0 < i.val then
    Real.exp (β * (U i - U ⟨i.val - 1, by omega⟩)) * (h ⟨i.val - 1, by omega⟩ - h i)
  else 0)

theorem exactHittingTime_boundary {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) :
    exactHittingTime β U ⟨N, Nat.lt_succ_self N⟩ = 0 := by
  unfold exactHittingTime
  refine Finset.sum_eq_zero fun m _ => ?_
  have hNot : ¬ N ≤ m.val := by omega
  simp [hNot]

theorem meanHittingTimeFrom_zero {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) :
    meanHittingTimeFrom β U 0 = meanHittingTime β U := by
  unfold meanHittingTimeFrom meanHittingTime
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

theorem meanHittingTimeFrom_boundary {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) :
    meanHittingTimeFrom β U ⟨N, Nat.lt_succ_self N⟩ = 0 := by
  unfold meanHittingTimeFrom
  refine Finset.sum_eq_zero fun m _ => ?_
  have hNot : ¬ N ≤ m.val := by omega
  simp [hNot]

theorem exactEdgeIncrement_pos {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (m : Fin N) :
    0 < exactEdgeIncrement β U m := by
  unfold exactEdgeIncrement
  have hTerm : (0 : ℝ) <
      Real.exp (β * (max (U m.castSucc) (U m.succ) - U m.castSucc)) := Real.exp_pos _
  have hNonneg : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))),
      0 ≤ if k.val ≤ m.val then
        Real.exp (β * (max (U m.castSucc) (U m.succ) - U k)) else 0 := by
    intro k _
    split_ifs
    · exact le_of_lt (Real.exp_pos _)
    · exact le_rfl
  have hLe : Real.exp (β * (max (U m.castSucc) (U m.succ) - U m.castSucc)) ≤
      ∑ k : Fin (N + 1), if k.val ≤ m.val then
        Real.exp (β * (max (U m.castSucc) (U m.succ) - U k)) else 0 := by
    have hMem : m.castSucc ∈ (Finset.univ : Finset (Fin (N + 1))) := Finset.mem_univ _
    have hSingle := Finset.single_le_sum hNonneg hMem
    simpa [Fin.val_castSucc] using hSingle
  linarith

theorem potentialStepSum_pos {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (m : Fin N) :
    0 < potentialStepSum β U m := by
  unfold potentialStepSum
  have hNonneg : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))),
      0 ≤ if k.val ≤ m.val then Real.exp (β * (U m.castSucc - U k)) else 0 := by
    intro k _
    split_ifs
    · exact le_of_lt (Real.exp_pos _)
    · exact le_rfl
  have hMem : m.castSucc ∈ (Finset.univ : Finset (Fin (N + 1))) := Finset.mem_univ _
  have hSingle := Finset.single_le_sum hNonneg hMem
  have hAt : (if m.castSucc.val ≤ m.val then
      Real.exp (β * (U m.castSucc - U m.castSucc)) else 0) = 1 := by
    simp [Fin.val_castSucc, sub_self, mul_zero, Real.exp_zero]
  rw [hAt] at hSingle
  linarith

theorem meanHittingTime_pos {N : ℕ} (hN : 0 < N) (β : ℝ) (U : Fin (N + 1) → ℝ) :
    0 < meanHittingTime β U := by
  unfold meanHittingTime
  let m0 : Fin N := ⟨0, hN⟩
  have hSingle := Finset.single_le_sum
    (fun m _ => le_of_lt (potentialStepSum_pos β U m)) (Finset.mem_univ m0)
  exact lt_of_lt_of_le (potentialStepSum_pos β U m0) hSingle

theorem exactHittingTime_pos {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) :
    0 < exactHittingTime β U i := by
  unfold exactHittingTime
  let mi : Fin N := ⟨i.val, hi⟩
  have hNonneg : ∀ m ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ if i.val ≤ m.val then exactEdgeIncrement β U m else 0 := by
    intro m _
    split_ifs
    · exact le_of_lt (exactEdgeIncrement_pos β U m)
    · exact le_rfl
  have hSingle := Finset.single_le_sum hNonneg (Finset.mem_univ mi)
  have hAt : (if i.val ≤ mi.val then exactEdgeIncrement β U mi else 0) =
      exactEdgeIncrement β U mi := by
    simp [mi]
  rw [hAt] at hSingle
  exact lt_of_lt_of_le (exactEdgeIncrement_pos β U mi) hSingle

theorem two_mul_meanHittingTime_le_exactHittingTime {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : Fin (N + 1) → ℝ) :
    2 * meanHittingTime β U ≤ exactHittingTime β U 0 := by
  unfold meanHittingTime exactHittingTime
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
  unfold potentialStepSum exactEdgeIncrement
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k.val ≤ m.val
  · simp only [hk, ↓reduceIte]
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_max_left _ _) _) hβ
  · simp [hk]

theorem exactHittingTime_diff_up {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) :
    exactHittingTime β U i - exactHittingTime β U ⟨i.val + 1, by omega⟩ =
      exactEdgeIncrement β U ⟨i.val, hi⟩ := by
  unfold exactHittingTime
  have hSub : ∀ m : Fin N,
      (if i.val ≤ m.val then exactEdgeIncrement β U m else 0) -
      (if i.val + 1 ≤ m.val then exactEdgeIncrement β U m else 0) =
      if m = ⟨i.val, hi⟩ then exactEdgeIncrement β U m else 0 := by
    intro m
    by_cases hm : m = ⟨i.val, hi⟩
    · subst hm
      simp
    · have hNe : m.val ≠ i.val := fun h => hm (Fin.ext h)
      by_cases hLe : i.val ≤ m.val
      · have hLe1 : i.val + 1 ≤ m.val := by omega
        simp [hLe, hLe1, hm]
      · have hNLe1 : ¬ i.val + 1 ≤ m.val := by omega
        simp [hLe, hNLe1, hm]
  calc
    (∑ m : Fin N, if i.val ≤ m.val then exactEdgeIncrement β U m else 0) -
        (∑ m : Fin N, if i.val + 1 ≤ m.val then exactEdgeIncrement β U m else 0)
        = ∑ m : Fin N,
            ((if i.val ≤ m.val then exactEdgeIncrement β U m else 0) -
              (if i.val + 1 ≤ m.val then exactEdgeIncrement β U m else 0)) :=
          (Finset.sum_sub_distrib _ _).symm
    _ = ∑ m : Fin N, (if m = ⟨i.val, hi⟩ then exactEdgeIncrement β U m else 0) :=
          Finset.sum_congr rfl fun m _ => hSub m
    _ = exactEdgeIncrement β U ⟨i.val, hi⟩ := by simp

theorem exactHittingTime_diff_down {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) (h0 : 0 < i.val) :
    exactHittingTime β U ⟨i.val - 1, by omega⟩ - exactHittingTime β U i =
      exactEdgeIncrement β U ⟨i.val - 1, by omega⟩ := by
  have hiPrev : (⟨i.val - 1, by omega⟩ : Fin (N + 1)).val < N := by dsimp; omega
  have h := exactHittingTime_diff_up β U hiPrev
  have hNextEq : (⟨(⟨i.val - 1, by omega⟩ : Fin (N + 1)).val + 1, by omega⟩ : Fin (N + 1)) = i :=
    Fin.ext (by dsimp; omega)
  rw [hNextEq] at h
  exact h

theorem meanHittingTimeFrom_diff_up {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) :
    meanHittingTimeFrom β U i - meanHittingTimeFrom β U ⟨i.val + 1, by omega⟩ =
      potentialStepSum β U ⟨i.val, hi⟩ := by
  unfold meanHittingTimeFrom
  have hSub : ∀ m : Fin N,
      (if i.val ≤ m.val then potentialStepSum β U m else 0) -
      (if i.val + 1 ≤ m.val then potentialStepSum β U m else 0) =
      if m = ⟨i.val, hi⟩ then potentialStepSum β U m else 0 := by
    intro m
    by_cases hm : m = ⟨i.val, hi⟩
    · subst hm
      simp
    · have hNe : m.val ≠ i.val := fun h => hm (Fin.ext h)
      by_cases hLe : i.val ≤ m.val
      · have hLe1 : i.val + 1 ≤ m.val := by omega
        simp [hLe, hLe1, hm]
      · have hNLe1 : ¬ i.val + 1 ≤ m.val := by omega
        simp [hLe, hNLe1, hm]
  calc
    (∑ m : Fin N, if i.val ≤ m.val then potentialStepSum β U m else 0) -
        (∑ m : Fin N, if i.val + 1 ≤ m.val then potentialStepSum β U m else 0)
        = ∑ m : Fin N,
            ((if i.val ≤ m.val then potentialStepSum β U m else 0) -
              (if i.val + 1 ≤ m.val then potentialStepSum β U m else 0)) :=
          (Finset.sum_sub_distrib _ _).symm
    _ = ∑ m : Fin N, (if m = ⟨i.val, hi⟩ then potentialStepSum β U m else 0) :=
          Finset.sum_congr rfl fun m _ => hSub m
    _ = potentialStepSum β U ⟨i.val, hi⟩ := by simp

theorem meanHittingTimeFrom_diff_down {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) (h0 : 0 < i.val) :
    meanHittingTimeFrom β U ⟨i.val - 1, by omega⟩ - meanHittingTimeFrom β U i =
      potentialStepSum β U ⟨i.val - 1, by omega⟩ := by
  have hiPrev : (⟨i.val - 1, by omega⟩ : Fin (N + 1)).val < N := by dsimp; omega
  have h := meanHittingTimeFrom_diff_up β U hiPrev
  have hNextEq : (⟨(⟨i.val - 1, by omega⟩ : Fin (N + 1)).val + 1, by omega⟩ : Fin (N + 1)) = i :=
    Fin.ext (by dsimp; omega)
  rw [hNextEq] at h
  exact h

theorem upRate_mul_exactEdgeIncrement {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) :
    upRate β U i * exactEdgeIncrement β U ⟨i.val, hi⟩ =
      ∑ k : Fin (N + 1), if k.val ≤ i.val then Real.exp (β * (U i - U k)) else 0 := by
  unfold upRate exactEdgeIncrement
  rw [dif_pos hi]
  have hCast : (⟨i.val, hi⟩ : Fin N).castSucc = i := Fin.ext (Fin.val_castSucc _)
  have hSucc : (⟨i.val, hi⟩ : Fin N).succ = ⟨i.val + 1, by omega⟩ := Fin.ext (Fin.val_succ _)
  rw [hCast, hSucc]
  rw [show ((1 / 2 : ℝ) * Real.exp (β * (U i - max (U i) (U ⟨i.val + 1, by omega⟩)))) *
      (2 * ∑ k : Fin (N + 1), if k.val ≤ i.val then
        Real.exp (β * (max (U i) (U ⟨i.val + 1, by omega⟩) - U k)) else 0) =
      Real.exp (β * (U i - max (U i) (U ⟨i.val + 1, by omega⟩))) *
        ∑ k : Fin (N + 1), if k.val ≤ i.val then
          Real.exp (β * (max (U i) (U ⟨i.val + 1, by omega⟩) - U k)) else 0 by ring]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val ≤ i.val
  · simp only [hk, ↓reduceIte]
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  · simp [hk]

theorem downRate_mul_exactEdgeIncrement {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) (h0 : 0 < i.val) :
    downRate β U i * exactEdgeIncrement β U ⟨i.val - 1, by omega⟩ =
      ∑ k : Fin (N + 1), if k.val < i.val then Real.exp (β * (U i - U k)) else 0 := by
  unfold downRate exactEdgeIncrement
  rw [dif_pos h0]
  have hCast : (⟨i.val - 1, by omega⟩ : Fin N).castSucc = ⟨i.val - 1, by omega⟩ :=
    Fin.ext (Fin.val_castSucc _)
  have hSucc : (⟨i.val - 1, by omega⟩ : Fin N).succ = i :=
    Fin.ext (by rw [Fin.val_succ]; dsimp; omega)
  rw [hCast, hSucc]
  rw [show ((1 / 2 : ℝ) * Real.exp (β * (U i - max (U ⟨i.val - 1, by omega⟩) (U i)))) *
      (2 * ∑ k : Fin (N + 1), if k.val ≤ i.val - 1 then
        Real.exp (β * (max (U ⟨i.val - 1, by omega⟩) (U i) - U k)) else 0) =
      Real.exp (β * (U i - max (U ⟨i.val - 1, by omega⟩) (U i))) *
        ∑ k : Fin (N + 1), if k.val ≤ i.val - 1 then
          Real.exp (β * (max (U ⟨i.val - 1, by omega⟩) (U i) - U k)) else 0 by ring]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val < i.val
  · have hkLe : k.val ≤ i.val - 1 := by omega
    rw [if_pos hkLe, if_pos hk, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  · have hkNLe : ¬ k.val ≤ i.val - 1 := by omega
    rw [if_neg hkNLe, if_neg hk, mul_zero]

theorem sum_le_eq_one_add_sum_lt {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (∑ k : Fin (N + 1), if k.val ≤ i.val then Real.exp (β * (U i - U k)) else 0) =
      1 + ∑ k : Fin (N + 1), if k.val < i.val then Real.exp (β * (U i - U k)) else 0 := by
  have hSplit : ∀ k : Fin (N + 1),
      (if k.val ≤ i.val then Real.exp (β * (U i - U k)) else 0) =
        (if k = i then (1 : ℝ) else 0) +
        (if k.val < i.val then Real.exp (β * (U i - U k)) else 0) := by
    intro k
    by_cases hkEq : k = i
    · subst hkEq
      simp [sub_self, mul_zero, Real.exp_zero]
    · have hkNe : k.val ≠ i.val := fun h => hkEq (Fin.ext h)
      by_cases hkLt : k.val < i.val
      · have hkLe : k.val ≤ i.val := Nat.le_of_lt hkLt
        simp [hkEq, hkLt, hkLe]
      · have hkNLe : ¬ k.val ≤ i.val := by omega
        simp [hkEq, hkLt, hkNLe]
  simp_rw [hSplit, Finset.sum_add_distrib]
  simp

/-- **Exact Discrete Markov Poisson Hitting-Time Equation (`(L h) i = -1`):**
For every non-absorbing state `i < N`, `exactHittingTime β U` solves the exact discrete-time
generator equation `markovGenerator (metropolisKernel β U) (exactHittingTime β U) i = -1`. -/
theorem exactHittingTime_solves_poisson {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) :
    markovGenerator (metropolisKernel β U) (exactHittingTime β U) i = -1 := by
  unfold markovGenerator
  rw [metropolisKernel_sum_mul, dif_pos hi]
  by_cases h0 : 0 < i.val
  · rw [dif_pos h0]
    have hGenAlg :
        upRate β U i * exactHittingTime β U ⟨i.val + 1, by omega⟩ +
          downRate β U i * exactHittingTime β U ⟨i.val - 1, by omega⟩ +
          stayRate β U i * exactHittingTime β U i - exactHittingTime β U i =
        upRate β U i * (exactHittingTime β U ⟨i.val + 1, by omega⟩ - exactHittingTime β U i) +
          downRate β U i * (exactHittingTime β U ⟨i.val - 1, by omega⟩ - exactHittingTime β U i) := by
      unfold stayRate
      ring
    have hDiffUp :
        exactHittingTime β U ⟨i.val + 1, by omega⟩ - exactHittingTime β U i =
          - exactEdgeIncrement β U ⟨i.val, hi⟩ := by
      linarith [exactHittingTime_diff_up β U hi]
    have hDiffDown := exactHittingTime_diff_down β U hi h0
    rw [hGenAlg, hDiffUp, hDiffDown, mul_neg,
      upRate_mul_exactEdgeIncrement β U hi, downRate_mul_exactEdgeIncrement β U hi h0,
      sum_le_eq_one_add_sum_lt]
    ring
  · rw [dif_neg h0]
    have hd : downRate β U i = 0 := by unfold downRate; simp [h0]
    have hGenAlg :
        upRate β U i * exactHittingTime β U ⟨i.val + 1, by omega⟩ + 0 +
          stayRate β U i * exactHittingTime β U i - exactHittingTime β U i =
        upRate β U i * (exactHittingTime β U ⟨i.val + 1, by omega⟩ - exactHittingTime β U i) := by
      unfold stayRate
      rw [hd]
      ring
    have hDiffUp :
        exactHittingTime β U ⟨i.val + 1, by omega⟩ - exactHittingTime β U i =
          - exactEdgeIncrement β U ⟨i.val, hi⟩ := by
      linarith [exactHittingTime_diff_up β U hi]
    have hLtZero :
        (∑ k : Fin (N + 1), if k.val < i.val then Real.exp (β * (U i - U k)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hNot : ¬ k.val < i.val := by omega
      simp [hNot]
    rw [hGenAlg, hDiffUp, mul_neg, upRate_mul_exactEdgeIncrement β U hi,
      sum_le_eq_one_add_sum_lt, hLtZero]
    ring

/-- **Exact One-Step Hitting-Time Recursion (`∑ j, P i j * h j + 1 = h i`):** -/
theorem exactHittingTime_step_eq {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) :
    ∑ j : Fin (N + 1), metropolisKernel β U i j * exactHittingTime β U j + 1 =
      exactHittingTime β U i := by
  have h := exactHittingTime_solves_poisson β U hi
  unfold markovGenerator at h
  linarith

/-- **Exact Birth-Death Poisson Hitting-Time Equation for `meanHittingTimeFrom`:**
For every `i < N`, `meanHittingTimeFrom β U` (whose value at `0` equals `meanHittingTime β U`)
solves `birthDeathGenerator β U (meanHittingTimeFrom β U) i = -1`. -/
theorem meanHittingTimeFrom_solves_poisson {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) :
    birthDeathGenerator β U (meanHittingTimeFrom β U) i = -1 := by
  unfold birthDeathGenerator
  rw [dif_pos hi]
  have hDiffUp :
      meanHittingTimeFrom β U ⟨i.val + 1, by omega⟩ - meanHittingTimeFrom β U i =
        - potentialStepSum β U ⟨i.val, hi⟩ := by
    linarith [meanHittingTimeFrom_diff_up β U hi]
  have hUpSum :
      potentialStepSum β U ⟨i.val, hi⟩ =
        ∑ k : Fin (N + 1), if k.val ≤ i.val then Real.exp (β * (U i - U k)) else 0 := by
    unfold potentialStepSum
    have hCast : (⟨i.val, hi⟩ : Fin N).castSucc = i := Fin.ext (Fin.val_castSucc _)
    rw [hCast]
  by_cases h0 : 0 < i.val
  · rw [dif_pos h0, hDiffUp, hUpSum, meanHittingTimeFrom_diff_down β U hi h0]
    have hDownSum :
        Real.exp (β * (U i - U ⟨i.val - 1, by omega⟩)) * potentialStepSum β U ⟨i.val - 1, by omega⟩ =
          ∑ k : Fin (N + 1), if k.val < i.val then Real.exp (β * (U i - U k)) else 0 := by
      unfold potentialStepSum
      have hCast : (⟨i.val - 1, by omega⟩ : Fin N).castSucc = ⟨i.val - 1, by omega⟩ :=
        Fin.ext (Fin.val_castSucc _)
      rw [hCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < i.val
      · have hkLe : k.val ≤ i.val - 1 := by omega
        rw [if_pos hkLe, if_pos hk, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      · have hkNLe : ¬ k.val ≤ i.val - 1 := by omega
        rw [if_neg hkNLe, if_neg hk, mul_zero]
    rw [hDownSum, sum_le_eq_one_add_sum_lt]
    ring
  · rw [dif_neg h0, add_zero, hDiffUp, hUpSum, sum_le_eq_one_add_sum_lt]
    have hLtZero :
        (∑ k : Fin (N + 1), if k.val < i.val then Real.exp (β * (U i - U k)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hNot : ¬ k.val < i.val := by omega
      simp [hNot]
    rw [hLtZero]
    ring

/-! ## Section 3: Derived Freidlin–Wentzell / Eyring–Kramers Bounds & Living Temperature Window -/

/-- Derived microscopic escape rate `1 / meanHittingTime β U`. -/
noncomputable def microEscapeRate {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) : ℝ :=
  (meanHittingTime β U)⁻¹

/-- Derived exact Metropolis escape rate `1 / exactHittingTime β U 0`. -/
noncomputable def exactMicroEscapeRate {N : ℕ} (β : ℝ) (U : Fin (N + 1) → ℝ) : ℝ :=
  (exactHittingTime β U 0)⁻¹

/-- Reversed potential `i ↦ U (N - i)` measuring backward collapse from `N` to `0`. -/
def reversedPotential {N : ℕ} (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  U ⟨N - i.val, by omega⟩

/-- **Derived Freidlin–Wentzell Lower Bound (`Real.exp (β * ΔU) ≤ meanHittingTime β U`):**
Directly from the Gibbs transition-ratio sum (with no preset Arrhenius assumption). -/
theorem freidlin_wentzell_lower_bound {N : ℕ} {β ΔU : ℝ} (hβ : 0 ≤ β)
    {U : Fin (N + 1) → ℝ} {m₀ : Fin N} {k₀ : Fin (N + 1)}
    (hk : k₀.val ≤ m₀.val) (hBarrier : ΔU ≤ U m₀.castSucc - U k₀) :
    Real.exp (β * ΔU) ≤ meanHittingTime β U := by
  have hExpLe : Real.exp (β * ΔU) ≤ Real.exp (β * (U m₀.castSucc - U k₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBarrier hβ)
  have hTermLe : Real.exp (β * (U m₀.castSucc - U k₀)) ≤ potentialStepSum β U m₀ := by
    unfold potentialStepSum
    have hNonneg : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))),
        0 ≤ if k.val ≤ m₀.val then Real.exp (β * (U m₀.castSucc - U k)) else 0 := by
      intro k _
      split_ifs
      · exact le_of_lt (Real.exp_pos _)
      · exact le_rfl
    have hSingle := Finset.single_le_sum hNonneg (Finset.mem_univ k₀)
    simpa [hk] using hSingle
  have hSumLe : potentialStepSum β U m₀ ≤ meanHittingTime β U := by
    unfold meanHittingTime
    exact Finset.single_le_sum
      (fun m _ => le_of_lt (potentialStepSum_pos β U m)) (Finset.mem_univ m₀)
  exact le_trans hExpLe (le_trans hTermLe hSumLe)

/-- **Derived Freidlin–Wentzell Lower Bound for Exact Metropolis Hitting Time:** -/
theorem freidlin_wentzell_exact_lower_bound {N : ℕ} {β ΔU : ℝ} (hβ : 0 ≤ β)
    {U : Fin (N + 1) → ℝ} {m₀ : Fin N} {k₀ : Fin (N + 1)}
    (hk : k₀.val ≤ m₀.val) (hBarrier : ΔU ≤ U m₀.castSucc - U k₀) :
    2 * Real.exp (β * ΔU) ≤ exactHittingTime β U 0 :=
  le_trans (mul_le_mul_of_nonneg_left (freidlin_wentzell_lower_bound hβ hk hBarrier) (by norm_num))
    (two_mul_meanHittingTime_le_exactHittingTime hβ U)

/-- **Derived Freidlin–Wentzell Upper Bound (`meanHittingTime β U ≤ (N + 1)^2 * Real.exp (β * ΔU)`):** -/
theorem freidlin_wentzell_upper_bound {N : ℕ} {β ΔU : ℝ} (hβ : 0 ≤ β)
    {U : Fin (N + 1) → ℝ}
    (hBound : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val → U m.castSucc - U k ≤ ΔU) :
    meanHittingTime β U ≤ ((N : ℝ) + 1) ^ 2 * Real.exp (β * ΔU) := by
  have hStepLe : ∀ m : Fin N,
      potentialStepSum β U m ≤ ((N : ℝ) + 1) * Real.exp (β * ΔU) := by
    intro m
    unfold potentialStepSum
    have hTerm : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))),
        (if k.val ≤ m.val then Real.exp (β * (U m.castSucc - U k)) else 0) ≤
          Real.exp (β * ΔU) := by
      intro k _
      split_ifs with hk
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hBound m k hk) hβ)
      · exact le_of_lt (Real.exp_pos _)
    have hSum := Finset.sum_le_sum hTerm
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] using hSum
  have hOuter : meanHittingTime β U ≤ (N : ℝ) * (((N : ℝ) + 1) * Real.exp (β * ΔU)) := by
    unfold meanHittingTime
    have hSum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hStepLe m
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hSum
  have hPoly : (N : ℝ) * (((N : ℝ) + 1) * Real.exp (β * ΔU)) ≤
      ((N : ℝ) + 1) ^ 2 * Real.exp (β * ΔU) := by
    have hNLe : (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hNLe (le_of_lt (Real.exp_pos _))
  exact le_trans hOuter hPoly

theorem sum_range_le_ite_one (a b : ℕ) (hab : a < b) :
    ∑ k ∈ Finset.range b, (if k ≤ a then (1 : ℝ) else 0) = (a : ℝ) + 1 := by
  induction b generalizing a with
  | zero => exact False.elim (Nat.not_lt_zero a hab)
  | succ b ih =>
    rw [Finset.sum_range_succ]
    by_cases hEq : a = b
    · subst hEq
      have hAll : ∑ k ∈ Finset.range a, (if k ≤ a then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range a, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkLt : k < a := Finset.mem_range.mp hk
        simp [Nat.le_of_lt hkLt]
      rw [hAll]
      simp
    · have hLt : a < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hab) hEq
      have hNot : ¬ b ≤ a := Nat.not_le.mpr hLt
      rw [ih a hLt, if_neg hNot, add_zero]

theorem two_mul_triangular_range_eq (N : ℕ) :
    ∑ m ∈ Finset.range N, (2 : ℝ) * ((m : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Derived Freidlin–Wentzell Upper Bound for Exact Metropolis Hitting Time:** -/
theorem freidlin_wentzell_exact_upper_bound {N : ℕ} {β ΔU : ℝ} (hβ : 0 ≤ β)
    {U : Fin (N + 1) → ℝ}
    (hBound : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val →
      max (U m.castSucc) (U m.succ) - U k ≤ ΔU) :
    exactHittingTime β U 0 ≤ ((N : ℝ) + 1) ^ 2 * Real.exp (β * ΔU) := by
  have hEdgeLe : ∀ m : Fin N,
      exactEdgeIncrement β U m ≤
        ((2 : ℝ) * ((m.val : ℝ) + 1)) * Real.exp (β * ΔU) := by
    intro m
    unfold exactEdgeIncrement
    have hTerm : ∀ k : Fin (N + 1),
        (if k.val ≤ m.val then Real.exp (β * (max (U m.castSucc) (U m.succ) - U k)) else 0) ≤
          (if k.val ≤ m.val then (1 : ℝ) else 0) * Real.exp (β * ΔU) := by
      intro k
      by_cases hk : k.val ≤ m.val
      · simp only [hk, ↓reduceIte, one_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hBound m k hk) hβ)
      · simp [hk]
    have hSum :
        ∑ k : Fin (N + 1),
          (if k.val ≤ m.val then Real.exp (β * (max (U m.castSucc) (U m.succ) - U k)) else 0) ≤
          (∑ k : Fin (N + 1), if k.val ≤ m.val then (1 : ℝ) else 0) * Real.exp (β * ΔU) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hTerm k
    have hCount :
        (∑ k : Fin (N + 1), if k.val ≤ m.val then (1 : ℝ) else 0) = (m.val : ℝ) + 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ m.val then (1 : ℝ) else 0) (N + 1)]
      exact sum_range_le_ite_one m.val (N + 1) (Nat.lt_succ_of_lt m.isLt)
    rw [hCount] at hSum
    linarith
  have hOuter :
      exactHittingTime β U 0 ≤
        (∑ m : Fin N, (2 : ℝ) * ((m.val : ℝ) + 1)) * Real.exp (β * ΔU) := by
    unfold exactHittingTime
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
    exact hEdgeLe m
  have hTri :
      (∑ m : Fin N, (2 : ℝ) * ((m.val : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => (2 : ℝ) * ((m : ℝ) + 1)) N]
    exact two_mul_triangular_range_eq N
  rw [hTri] at hOuter
  have hPoly : (N : ℝ) * ((N : ℝ) + 1) * Real.exp (β * ΔU) ≤
      ((N : ℝ) + 1) ^ 2 * Real.exp (β * ΔU) := by
    have hNLe : (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right hNLe (le_of_lt (Real.exp_pos _))
  exact le_trans hOuter hPoly

/-- **Direct Bridge to `ContinuousStochasticNucleation.arrheniusRate` (Unit-Attempt Rate):**
At noise `ε > 0` (`β = 1 / ε`), the derived microscopic escape rate is sandwiched between
`arrheniusRate ΔU ε / (N + 1)^2` and `arrheniusRate ΔU ε`. -/
theorem microEscapeRate_arrhenius_sandwich {N : ℕ} {ε ΔU : ℝ} (hε : 0 < ε)
    {U : Fin (N + 1) → ℝ} {m₀ : Fin N} {k₀ : Fin (N + 1)}
    (hk : k₀.val ≤ m₀.val) (hLow : ΔU ≤ U m₀.castSucc - U k₀)
    (hHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val → U m.castSucc - U k ≤ ΔU) :
    arrheniusRate ΔU ε / ((N : ℝ) + 1) ^ 2 ≤ microEscapeRate (1 / ε) U ∧
      microEscapeRate (1 / ε) U ≤ arrheniusRate ΔU ε := by
  have hβ : 0 ≤ 1 / ε := le_of_lt (div_pos one_pos hε)
  have hLower := freidlin_wentzell_lower_bound hβ hk hLow
  have hUpper := freidlin_wentzell_upper_bound hβ hHigh
  have hArrEq : (Real.exp ((1 / ε) * ΔU))⁻¹ = arrheniusRate ΔU ε := by
    unfold arrheniusRate
    rw [← Real.exp_neg]
    exact congrArg Real.exp (by ring)
  have hPosMean : 0 < meanHittingTime (1 / ε) U :=
    lt_of_lt_of_le (Real.exp_pos _) hLower
  have hRateUpper : microEscapeRate (1 / ε) U ≤ arrheniusRate ΔU ε := by
    unfold microEscapeRate
    rw [← hArrEq]
    exact inv_anti₀ (Real.exp_pos _) hLower
  have hRateLower : arrheniusRate ΔU ε / ((N : ℝ) + 1) ^ 2 ≤ microEscapeRate (1 / ε) U := by
    unfold microEscapeRate
    have hInv := inv_anti₀ hPosMean hUpper
    have hDenPos : 0 < ((N : ℝ) + 1) ^ 2 := by positivity
    have hEq : (((N : ℝ) + 1) ^ 2 * Real.exp ((1 / ε) * ΔU))⁻¹ =
        arrheniusRate ΔU ε / ((N : ℝ) + 1) ^ 2 := by
      rw [mul_inv, ← hArrEq, mul_comm, div_eq_mul_inv]
      ring
    linarith
  exact ⟨hRateLower, hRateUpper⟩

/-- **Direct Bridge to `ContinuousStochasticNucleation.arrheniusRate` (Exact Metropolis Rate):** -/
theorem exactMicroEscapeRate_arrhenius_sandwich {N : ℕ} {ε ΔU : ℝ} (hε : 0 < ε)
    {U : Fin (N + 1) → ℝ} {m₀ : Fin N} {k₀ : Fin (N + 1)}
    (hk : k₀.val ≤ m₀.val) (hLow : ΔU ≤ U m₀.castSucc - U k₀)
    (hHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val →
      max (U m.castSucc) (U m.succ) - U k ≤ ΔU) :
    arrheniusRate ΔU ε / ((N : ℝ) + 1) ^ 2 ≤ exactMicroEscapeRate (1 / ε) U ∧
      exactMicroEscapeRate (1 / ε) U ≤ arrheniusRate ΔU ε := by
  have hβ : 0 ≤ 1 / ε := le_of_lt (div_pos one_pos hε)
  have hLower2 := freidlin_wentzell_exact_lower_bound hβ hk hLow
  have hLower : Real.exp ((1 / ε) * ΔU) ≤ exactHittingTime (1 / ε) U 0 := by
    linarith [Real.exp_pos ((1 / ε) * ΔU)]
  have hUpper := freidlin_wentzell_exact_upper_bound hβ hHigh
  have hArrEq : (Real.exp ((1 / ε) * ΔU))⁻¹ = arrheniusRate ΔU ε := by
    unfold arrheniusRate
    rw [← Real.exp_neg]
    exact congrArg Real.exp (by ring)
  have hPosExact : 0 < exactHittingTime (1 / ε) U 0 :=
    lt_of_lt_of_le (Real.exp_pos _) hLower
  have hRateUpper : exactMicroEscapeRate (1 / ε) U ≤ arrheniusRate ΔU ε := by
    unfold exactMicroEscapeRate
    rw [← hArrEq]
    exact inv_anti₀ (Real.exp_pos _) hLower
  have hRateLower :
      arrheniusRate ΔU ε / ((N : ℝ) + 1) ^ 2 ≤ exactMicroEscapeRate (1 / ε) U := by
    unfold exactMicroEscapeRate
    have hInv := inv_anti₀ hPosExact hUpper
    have hEq : (((N : ℝ) + 1) ^ 2 * Real.exp ((1 / ε) * ΔU))⁻¹ =
        arrheniusRate ΔU ε / ((N : ℝ) + 1) ^ 2 := by
      rw [mul_inv, ← hArrEq, mul_comm, div_eq_mul_inv]
      ring
    linarith
  exact ⟨hRateLower, hRateUpper⟩

/-- Minimum inverse temperature `β_min = (-Real.log p_disrupt) / ΔF_rev` above which reverse
collapse stays below `p_disrupt`. -/
noncomputable def livingTempFloor (ΔF_rev p_disrupt : ℝ) : ℝ :=
  (-Real.log p_disrupt) / ΔF_rev

/-- Maximum inverse temperature `β_max = (-Real.log ((N + 1)^2 * p_nuc)) / ΔF_fwd` below which
forward escape is guaranteed to exceed `p_nuc`. -/
noncomputable def livingTempCeiling (N : ℕ) (ΔF_fwd p_nuc : ℝ) : ℝ :=
  (-Real.log (((N : ℝ) + 1) ^ 2 * p_nuc)) / ΔF_fwd

/-- Frozen-`同` threshold `β_freeze = (-Real.log p_nuc) / ΔF_fwd`. -/
noncomputable def frozenTempThreshold (ΔF_fwd p_nuc : ℝ) : ℝ :=
  (-Real.log p_nuc) / ΔF_fwd

/-- Chaos-`乱` threshold `β_chaos = (-Real.log ((N + 1)^2 * p_disrupt)) / ΔF_rev`. -/
noncomputable def chaosTempThreshold (N : ℕ) (ΔF_rev p_disrupt : ℝ) : ℝ :=
  (-Real.log (((N : ℝ) + 1) ^ 2 * p_disrupt)) / ΔF_rev

theorem livingTempFloor_pos {ΔF_rev p_disrupt : ℝ}
    (hΔ : 0 < ΔF_rev) (hp0 : 0 < p_disrupt) (hp1 : p_disrupt < 1) :
    0 < livingTempFloor ΔF_rev p_disrupt :=
  div_pos (neg_pos.mpr (Real.log_neg hp0 hp1)) hΔ

theorem chaosTempThreshold_pos {N : ℕ} {ΔF_rev p_disrupt : ℝ}
    (hΔ : 0 < ΔF_rev) (hp0 : 0 < p_disrupt) (hpSmall : ((N : ℝ) + 1) ^ 2 * p_disrupt < 1) :
    0 < chaosTempThreshold N ΔF_rev p_disrupt := by
  have hPos : 0 < ((N : ℝ) + 1) ^ 2 * p_disrupt := by positivity
  exact div_pos (neg_pos.mpr (Real.log_neg hPos hpSmall)) hΔ

/-- **Metastable Exponential Timescale Separation (`ΔF_fwd < ΔF_rev`):**
Forward escape rate dominates reverse collapse rate by at least
`Real.exp (β * (ΔF_rev - ΔF_fwd)) / (N + 1)^2`. -/
theorem metastable_timescale_separation {N : ℕ} {β ΔF_fwd ΔF_rev : ℝ} (hβ : 0 ≤ β)
    {U : Fin (N + 1) → ℝ}
    (hFwdHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val → U m.castSucc - U k ≤ ΔF_fwd)
    {mRev : Fin N} {kRev : Fin (N + 1)} (hkRev : kRev.val ≤ mRev.val)
    (hRevLow : ΔF_rev ≤ reversedPotential U mRev.castSucc - reversedPotential U kRev) :
    Real.exp (β * (ΔF_rev - ΔF_fwd)) * microEscapeRate β (reversedPotential U) ≤
      ((N : ℝ) + 1) ^ 2 * microEscapeRate β U := by
  have hFwdUpper := freidlin_wentzell_upper_bound hβ hFwdHigh
  have hRevLower := freidlin_wentzell_lower_bound hβ hkRev hRevLow
  have hFwdPos : 0 < meanHittingTime β U := by
    by_cases hN : 0 < N
    · exact meanHittingTime_pos hN β U
    · exact False.elim (hN (Nat.pos_of_ne_zero (fun hZero => by subst hZero; exact Fin.elim0 mRev)))
  have hFwdInv := inv_anti₀ hFwdPos hFwdUpper
  have hPolyPos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have hFwdRate : Real.exp (-(β * ΔF_fwd)) ≤ ((N : ℝ) + 1) ^ 2 * microEscapeRate β U := by
    unfold microEscapeRate
    rw [mul_inv] at hFwdInv
    rw [Real.exp_neg]
    have hMul := mul_le_mul_of_nonneg_left hFwdInv (le_of_lt hPolyPos)
    have hCancel : ((N : ℝ) + 1) ^ 2 * ((((N : ℝ) + 1) ^ 2)⁻¹ * (Real.exp (β * ΔF_fwd))⁻¹) =
        (Real.exp (β * ΔF_fwd))⁻¹ := by
      field_simp [hPolyPos.ne']
    rw [hCancel] at hMul
    exact hMul
  have hRevRate : microEscapeRate β (reversedPotential U) ≤ Real.exp (-(β * ΔF_rev)) := by
    unfold microEscapeRate
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hRevLower
  have hStep1 :
      Real.exp (β * (ΔF_rev - ΔF_fwd)) * microEscapeRate β (reversedPotential U) ≤
        Real.exp (β * (ΔF_rev - ΔF_fwd)) * Real.exp (-(β * ΔF_rev)) :=
    mul_le_mul_of_nonneg_left hRevRate (le_of_lt (Real.exp_pos _))
  have hExpEq : Real.exp (β * (ΔF_rev - ΔF_fwd)) * Real.exp (-(β * ΔF_rev)) =
      Real.exp (-(β * ΔF_fwd)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [hExpEq] at hStep1
  exact le_trans hStep1 hFwdRate

/-- **Endogenous Living Temperature Window (`β_min < β < β_max`):**
Inside `(livingTempFloor ΔF_rev p_disrupt, livingTempCeiling N ΔF_fwd p_nuc)`, both forward
nucleation above `p_nuc` and reverse collapse protection below `p_disrupt` hold simultaneously. -/
theorem living_temp_window_sufficient {N : ℕ} {β ΔF_fwd ΔF_rev p_nuc p_disrupt : ℝ}
    (hFwdPos : 0 < ΔF_fwd) (hRevPos : 0 < ΔF_rev)
    (hpn0 : 0 < p_nuc) (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1)
    {U : Fin (N + 1) → ℝ} (hN : 0 < N)
    (hFwdHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val → U m.castSucc - U k ≤ ΔF_fwd)
    {mRev : Fin N} {kRev : Fin (N + 1)} (hkRev : kRev.val ≤ mRev.val)
    (hRevLow : ΔF_rev ≤ reversedPotential U mRev.castSucc - reversedPotential U kRev)
    (hLow : livingTempFloor ΔF_rev p_disrupt < β)
    (hHigh : β < livingTempCeiling N ΔF_fwd p_nuc) :
    0 < β ∧ p_nuc < microEscapeRate β U ∧
      microEscapeRate β (reversedPotential U) < p_disrupt := by
  have hFloorPos := livingTempFloor_pos hRevPos hpd0 hpd1
  have hβPos : 0 < β := lt_trans hFloorPos hLow
  have hβNonneg : 0 ≤ β := le_of_lt hβPos
  have hFwdUpper := freidlin_wentzell_upper_bound hβNonneg hFwdHigh
  have hNumPos : 0 < -Real.log p_disrupt := neg_pos.mpr (Real.log_neg hpd0 hpd1)
  have hPolyPos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have hMeanPos : 0 < meanHittingTime β U := meanHittingTime_pos hN β U
  have hMulCeil : β * ΔF_fwd < -Real.log (((N : ℝ) + 1) ^ 2 * p_nuc) :=
    (lt_div_iff₀ hFwdPos).mp hHigh
  have hLogLt : Real.log (((N : ℝ) + 1) ^ 2 * p_nuc) < -(β * ΔF_fwd) := by linarith
  have hExpLt : ((N : ℝ) + 1) ^ 2 * p_nuc < Real.exp (-(β * ΔF_fwd)) := by
    have hE := Real.exp_lt_exp.mpr hLogLt
    rwa [Real.exp_log (mul_pos hPolyPos hpn0)] at hE
  have hDivLt : p_nuc < Real.exp (-(β * ΔF_fwd)) / ((N : ℝ) + 1) ^ 2 :=
    (lt_div_iff₀' hPolyPos).mpr hExpLt
  have hFwdInv : Real.exp (-(β * ΔF_fwd)) / ((N : ℝ) + 1) ^ 2 ≤ microEscapeRate β U := by
    unfold microEscapeRate
    have hInv := inv_anti₀ hMeanPos hFwdUpper
    have hEq : (((N : ℝ) + 1) ^ 2 * Real.exp (β * ΔF_fwd))⁻¹ =
        Real.exp (-(β * ΔF_fwd)) / ((N : ℝ) + 1) ^ 2 := by
      rw [mul_inv, Real.exp_neg, div_eq_mul_inv, mul_comm]
    linarith
  have hNuc : p_nuc < microEscapeRate β U := lt_of_lt_of_le hDivLt hFwdInv
  have hMulFloor : -Real.log p_disrupt < β * ΔF_rev := (div_lt_iff₀ hRevPos).mp hLow
  have hExpLtRev : Real.exp (-(β * ΔF_rev)) < p_disrupt := by
    have hLogRev : -(β * ΔF_rev) < Real.log p_disrupt := by linarith
    have hE := Real.exp_lt_exp.mpr hLogRev
    rwa [Real.exp_log hpd0] at hE
  have hRevLower := freidlin_wentzell_lower_bound hβNonneg hkRev hRevLow
  have hRevInv : microEscapeRate β (reversedPotential U) ≤ Real.exp (-(β * ΔF_rev)) := by
    unfold microEscapeRate
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hRevLower
  have hRet : microEscapeRate β (reversedPotential U) < p_disrupt :=
    lt_of_le_of_lt hRevInv hExpLtRev
  exact ⟨hβPos, hNuc, hRet⟩

/-- **Barrier Separation Opens the Living Temperature Window:**
Whenever `ΔF_fwd < ΔF_rev` and `(-Real.log p_disrupt) / (-Real.log ((N + 1)^2 * p_nuc)) < ΔF_rev / ΔF_fwd`,
the living temperature window `(β_min, β_max)` is nonempty and inhabited. -/
theorem living_temp_window_nonempty_of_barrier_gap {N : ℕ}
    {ΔF_fwd ΔF_rev p_nuc p_disrupt : ℝ}
    (hFwdPos : 0 < ΔF_fwd) (hRevPos : 0 < ΔF_rev)
    (hpn0 : 0 < p_nuc) (hpnSmall : ((N : ℝ) + 1) ^ 2 * p_nuc < 1)
    (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1)
    (hGap : (-Real.log p_disrupt) / (-Real.log (((N : ℝ) + 1) ^ 2 * p_nuc)) < ΔF_rev / ΔF_fwd) :
    livingTempFloor ΔF_rev p_disrupt < livingTempCeiling N ΔF_fwd p_nuc := by
  have hNumPos : 0 < -Real.log p_disrupt := neg_pos.mpr (Real.log_neg hpd0 hpd1)
  have hPolyPos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have hDenPos : 0 < -Real.log (((N : ℝ) + 1) ^ 2 * p_nuc) :=
    neg_pos.mpr (Real.log_neg (mul_pos hPolyPos hpn0) hpnSmall)
  have hMul1 : (-Real.log p_disrupt) <
      (ΔF_rev / ΔF_fwd) * (-Real.log (((N : ℝ) + 1) ^ 2 * p_nuc)) :=
    (div_lt_iff₀ hDenPos).mp hGap
  have hMul2 : (-Real.log p_disrupt) * ΔF_fwd <
      ΔF_rev * (-Real.log (((N : ℝ) + 1) ^ 2 * p_nuc)) := by
    have hEq : (ΔF_rev / ΔF_fwd) * (-Real.log (((N : ℝ) + 1) ^ 2 * p_nuc)) * ΔF_fwd =
        ΔF_rev * (-Real.log (((N : ℝ) + 1) ^ 2 * p_nuc)) := by
      field_simp [hFwdPos.ne']
    nlinarith
  unfold livingTempFloor livingTempCeiling
  rw [div_lt_div_iff₀ hRevPos hFwdPos]
  linarith [hNumPos]

/-- **Frozen-`同` Wall (`β ≥ β_freeze`):**
For inverse temperatures at or above `frozenTempThreshold ΔF_fwd p_nuc`, forward escape rate
is trapped at or below `p_nuc`. -/
theorem frozen_wall_escape_trapped {N : ℕ} {β ΔF_fwd p_nuc : ℝ}
    (hFwdPos : 0 < ΔF_fwd) (hpn0 : 0 < p_nuc) (hpn1 : p_nuc < 1)
    {U : Fin (N + 1) → ℝ} {m₀ : Fin N} {k₀ : Fin (N + 1)}
    (hk : k₀.val ≤ m₀.val) (hLow : ΔF_fwd ≤ U m₀.castSucc - U k₀)
    (hGe : frozenTempThreshold ΔF_fwd p_nuc ≤ β) :
    microEscapeRate β U ≤ p_nuc := by
  have hThreshPos : 0 < frozenTempThreshold ΔF_fwd p_nuc :=
    div_pos (neg_pos.mpr (Real.log_neg hpn0 hpn1)) hFwdPos
  have hβPos : 0 < β := lt_of_lt_of_le hThreshPos hGe
  have hLower := freidlin_wentzell_lower_bound (le_of_lt hβPos) hk hLow
  have hMul : -Real.log p_nuc ≤ β * ΔF_fwd := (div_le_iff₀ hFwdPos).mp hGe
  have hExpLe : Real.exp (-(β * ΔF_fwd)) ≤ p_nuc := by
    have hLog : -(β * ΔF_fwd) ≤ Real.log p_nuc := by linarith
    have hE := Real.exp_le_exp.mpr hLog
    rwa [Real.exp_log hpn0] at hE
  have hInv : microEscapeRate β U ≤ Real.exp (-(β * ΔF_fwd)) := by
    unfold microEscapeRate
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hLower
  exact le_trans hInv hExpLe

/-- **Frozen-`同` Limit (`β → ∞`):**
As inverse temperature `β → ∞`, the derived microscopic escape rate tends to `0`. -/
theorem frozen_wall_microEscape_tendsto_zero {N : ℕ} {ΔF_fwd : ℝ}
    (hFwdPos : 0 < ΔF_fwd) {U : Fin (N + 1) → ℝ} {m₀ : Fin N} {k₀ : Fin (N + 1)}
    (hk : k₀.val ≤ m₀.val) (hLow : ΔF_fwd ≤ U m₀.castSucc - U k₀) :
    Filter.Tendsto (fun β => microEscapeRate β U) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  by_cases hGe : 1 ≤ η
  · refine ⟨1, fun β hβ => ?_⟩
    have hβNonneg : 0 ≤ β := by linarith
    have hLower := freidlin_wentzell_lower_bound hβNonneg hk hLow
    have hRatePos : 0 < microEscapeRate β U := by
      unfold microEscapeRate
      exact inv_pos.mpr (lt_of_lt_of_le (Real.exp_pos _) hLower)
    have hLtη : microEscapeRate β U < η := by
      have hExpPos : 0 < β * ΔF_fwd := mul_pos (by linarith) hFwdPos
      have hExpGt1 : 1 < Real.exp (β * ΔF_fwd) := Real.one_lt_exp_iff.mpr hExpPos
      have hLt1 : microEscapeRate β U < 1 := by
        unfold microEscapeRate
        have h1 : 1 < meanHittingTime β U := lt_of_lt_of_le hExpGt1 hLower
        exact (inv_lt_one_of_one_lt₀ h1)
      exact lt_of_lt_of_le hLt1 hGe
    rw [Real.dist_eq, sub_zero, abs_of_pos hRatePos]
    exact hLtη
  · have hηLt1 : η < 1 := lt_of_not_ge hGe
    refine ⟨frozenTempThreshold ΔF_fwd (η / 2), fun β hβ => ?_⟩
    have hηHalfPos : 0 < η / 2 := by linarith
    have hηHalfLt1 : η / 2 < 1 := by linarith
    have hTrap := frozen_wall_escape_trapped hFwdPos hηHalfPos hηHalfLt1 hk hLow hβ
    have hThreshPos : 0 < frozenTempThreshold ΔF_fwd (η / 2) :=
      div_pos (neg_pos.mpr (Real.log_neg hηHalfPos hηHalfLt1)) hFwdPos
    have hβPos : 0 < β := lt_of_lt_of_le hThreshPos hβ
    have hLower := freidlin_wentzell_lower_bound (le_of_lt hβPos) hk hLow
    have hRatePos : 0 < microEscapeRate β U := by
      unfold microEscapeRate
      exact inv_pos.mpr (lt_of_lt_of_le (Real.exp_pos _) hLower)
    rw [Real.dist_eq, sub_zero, abs_of_pos hRatePos]
    linarith

/-- **Chaos-`乱` Wall (`0 < β ≤ β_chaos`):**
Whenever inverse temperature falls to or below `chaosTempThreshold N ΔF_rev p_disrupt`, reverse
collapse reaches at least `p_disrupt` and post-nucleation retention drops to at most `1 - p_disrupt`. -/
theorem chaos_wall_collapse_breaches {N : ℕ} {β ΔF_rev p_disrupt : ℝ}
    (hRevPos : 0 < ΔF_rev) (hpd0 : 0 < p_disrupt) (hβPos : 0 < β)
    {U : Fin (N + 1) → ℝ} (hN : 0 < N)
    (hRevHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val →
      (reversedPotential U) m.castSucc - (reversedPotential U) k ≤ ΔF_rev)
    (hLe : β ≤ chaosTempThreshold N ΔF_rev p_disrupt) :
    p_disrupt ≤ microEscapeRate β (reversedPotential U) ∧
      1 - microEscapeRate β (reversedPotential U) ≤ 1 - p_disrupt := by
  have hRevUpper := freidlin_wentzell_upper_bound (le_of_lt hβPos) hRevHigh
  have hMeanPos : 0 < meanHittingTime β (reversedPotential U) :=
    meanHittingTime_pos hN β (reversedPotential U)
  have hPolyPos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have hMul : β * ΔF_rev ≤ -Real.log (((N : ℝ) + 1) ^ 2 * p_disrupt) :=
    (le_div_iff₀ hRevPos).mp hLe
  have hLog : Real.log (((N : ℝ) + 1) ^ 2 * p_disrupt) ≤ -(β * ΔF_rev) := by linarith
  have hExpLe : ((N : ℝ) + 1) ^ 2 * p_disrupt ≤ Real.exp (-(β * ΔF_rev)) := by
    have hE := Real.exp_le_exp.mpr hLog
    rwa [Real.exp_log (mul_pos hPolyPos hpd0)] at hE
  have hDivLe : p_disrupt ≤ Real.exp (-(β * ΔF_rev)) / ((N : ℝ) + 1) ^ 2 :=
    (le_div_iff₀' hPolyPos).mpr hExpLe
  have hInv : Real.exp (-(β * ΔF_rev)) / ((N : ℝ) + 1) ^ 2 ≤
      microEscapeRate β (reversedPotential U) := by
    unfold microEscapeRate
    have hI := inv_anti₀ hMeanPos hRevUpper
    have hEq : (((N : ℝ) + 1) ^ 2 * Real.exp (β * ΔF_rev))⁻¹ =
        Real.exp (-(β * ΔF_rev)) / ((N : ℝ) + 1) ^ 2 := by
      rw [mul_inv, Real.exp_neg, div_eq_mul_inv, mul_comm]
    linarith
  have hBreach : p_disrupt ≤ microEscapeRate β (reversedPotential U) := le_trans hDivLe hInv
  exact ⟨hBreach, by linarith⟩

/-- Exact equivalence between the inverse-temperature window `(β_min, β_max)` and the noise
window `(1 / β_max, 1 / β_min)` for `ε = 1 / β`. -/
theorem living_temp_window_iff_noise_window {N : ℕ} {ε ΔF_fwd ΔF_rev p_nuc p_disrupt : ℝ}
    (hε : 0 < ε) (hFloorPos : 0 < livingTempFloor ΔF_rev p_disrupt)
    (hCeilPos : 0 < livingTempCeiling N ΔF_fwd p_nuc) :
    (livingTempFloor ΔF_rev p_disrupt < 1 / ε ∧
      1 / ε < livingTempCeiling N ΔF_fwd p_nuc) ↔
      (1 / livingTempCeiling N ΔF_fwd p_nuc < ε ∧
        ε < 1 / livingTempFloor ΔF_rev p_disrupt) := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hMul : 1 < livingTempCeiling N ΔF_fwd p_nuc * ε := (div_lt_iff₀ hε).mp h2
      exact (div_lt_iff₀ hCeilPos).mpr (by linarith)
    · have hMul : livingTempFloor ΔF_rev p_disrupt * ε < 1 := (lt_div_iff₀ hε).mp h1
      exact (lt_div_iff₀ hFloorPos).mpr (by linarith)
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hMul : livingTempFloor ΔF_rev p_disrupt * ε < 1 := by
        linarith [(lt_div_iff₀ hFloorPos).mp h2]
      exact (lt_div_iff₀ hε).mpr hMul
    · have hMul : 1 < livingTempCeiling N ΔF_fwd p_nuc * ε := by
        linarith [(div_lt_iff₀ hCeilPos).mp h1]
      exact (div_lt_iff₀ hε).mpr hMul

/-! ## Section 4: `验 ⊭`, `独 ⊭`, Named `Prop` Master Witness, & `N = 2` / `N = 3` Witnesses -/

/-- `T`-step prefix of an inverse-temperature trajectory `tr : ℕ → ℝ`. -/
def markovTracePrefix (T : ℕ) (tr : ℕ → ℝ) : List ℝ :=
  (List.range T).map tr

/-- Eternal viability of an inverse-temperature schedule `(β_t)` for discrete potential `U`. -/
def eternalNucleationViable {N : ℕ} (U : Fin (N + 1) → ℝ) (p_nuc p_disrupt : ℝ)
    (tr : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 0 < tr t ∧ p_nuc < microEscapeRate (tr t) U ∧
    microEscapeRate (tr t) (reversedPotential U) < p_disrupt

/-- Stationary inverse-temperature trajectory fixed inside the living window. -/
def steadyLivingBetaTrace (βLive : ℝ) : ℕ → ℝ :=
  fun _ => βLive

/-- Trajectory matching `βLive` before `T` and crossing into the frozen wall `βFreeze` at `t ≥ T`. -/
def postHorizonFrozenBetaTrace (βLive βFreeze : ℝ) (T t : ℕ) : ℝ :=
  if t < T then βLive else βFreeze

theorem markovTracePrefix_agree_before (βLive βFreeze : ℝ) (T : ℕ) :
    markovTracePrefix T (steadyLivingBetaTrace βLive) =
      markovTracePrefix T (postHorizonFrozenBetaTrace βLive βFreeze T) := by
  unfold markovTracePrefix
  apply List.map_congr_left
  intro t ht
  have hLt : t < T := List.mem_range.mp ht
  simp [steadyLivingBetaTrace, postHorizonFrozenBetaTrace, hLt]

/-- **`验 ⊭` (`markov_nucleation_finite_prefix_noncertification`):**
No classifier closed under `T`-step inverse-temperature prefix equality can certify eternal
nucleation viability against post-horizon freezing (`Becoming.FinitePrefixFirewall`). -/
theorem markov_nucleation_finite_prefix_noncertification {N : ℕ}
    {U : Fin (N + 1) → ℝ} {p_nuc p_disrupt βLive βFreeze : ℝ}
    (hLivePos : 0 < βLive)
    (hLiveNuc : p_nuc < microEscapeRate βLive U)
    (hLiveRet : microEscapeRate βLive (reversedPotential U) < p_disrupt)
    (hFreeze : microEscapeRate βFreeze U ≤ p_nuc)
    (T : ℕ) (cert : (ℕ → ℝ) → Prop)
    (hClosed : Kernel.Modal.Closed
      (fun a b => markovTracePrefix T a = markovTracePrefix T b) cert) :
    ¬ ((∀ tr, eternalNucleationViable U p_nuc p_disrupt tr → cert tr) ∧
      (∀ tr, cert tr → eternalNucleationViable U p_nuc p_disrupt tr)) := by
  have hAgree := markovTracePrefix_agree_before βLive βFreeze T
  have hYes : eternalNucleationViable U p_nuc p_disrupt (steadyLivingBetaTrace βLive) :=
    fun _ => ⟨hLivePos, hLiveNuc, hLiveRet⟩
  have hNo : ¬ eternalNucleationViable U p_nuc p_disrupt
      (postHorizonFrozenBetaTrace βLive βFreeze T) := by
    intro hAll
    have hT := (hAll T).2.1
    simp [postHorizonFrozenBetaTrace] at hT
    linarith
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => markovTracePrefix T a = markovTracePrefix T b)
    hAgree hYes hNo cert hClosed).2.2

/-- Concrete `N = 2` bistable potential `[0, 1, -1]` on `Fin 3`. -/
def concretePotentialN2 (i : Fin 3) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else -1

/-- Concrete `N = 3` bistable potential `[0, 1, 0, -1]` on `Fin 4`. -/
def concretePotentialN3 (i : Fin 4) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 0 else -1

/-- Parameter bundle for `独 ⊭` evaluative non-entailment on microscopic Markov nucleation. -/
structure MarkovNucleationParams (N : ℕ) where
  U : Fin (N + 1) → ℝ
  ΔF_fwd : ℝ
  ΔF_rev : ℝ
  p_nuc : ℝ
  p_disrupt : ℝ
  β : ℝ

/-- Dynamical law bundling microscopic reversibility, derived Freidlin–Wentzell bounds, and
living-window nucleation & retention, independent of `care : Bool`. -/
def markovWindowDynamicsLaw {N : ℕ} (p : MarkovNucleationParams N) (_ : Bool) : Prop :=
  0 < N ∧ 0 < p.β ∧ 0 < p.ΔF_fwd ∧ p.ΔF_fwd < p.ΔF_rev ∧
    0 < p.p_nuc ∧ p.p_nuc < 1 ∧ 0 < p.p_disrupt ∧ p.p_disrupt < 1 ∧
    Real.exp (p.β * p.ΔF_fwd) ≤ meanHittingTime p.β p.U ∧
    meanHittingTime p.β p.U ≤ ((N : ℝ) + 1) ^ 2 * Real.exp (p.β * p.ΔF_fwd) ∧
    p.p_nuc < microEscapeRate p.β p.U ∧
    microEscapeRate p.β (reversedPotential p.U) < p.p_disrupt

noncomputable def concreteMarkovN2Params : MarkovNucleationParams 2 where
  U := concretePotentialN2
  ΔF_fwd := 1
  ΔF_rev := 2
  p_nuc := Real.exp (-8)
  p_disrupt := Real.exp (-4)
  β := 3

theorem concretePotentialN2_fwd_low :
    (1 : ℝ) ≤ concretePotentialN2 (⟨1, by decide⟩ : Fin 2).castSucc -
      concretePotentialN2 (⟨0, by decide⟩ : Fin 3) := by
  simp [concretePotentialN2]

theorem concretePotentialN2_fwd_high :
    ∀ (m : Fin 2) (k : Fin 3), k.val ≤ m.val →
      concretePotentialN2 m.castSucc - concretePotentialN2 k ≤ 1 := by
  intro m k hk
  fin_cases m <;> fin_cases k
  all_goals first | (exfalso; revert hk; decide) | (simp [concretePotentialN2]; try norm_num)

theorem concretePotentialN2_fwd_edge_high :
    ∀ (m : Fin 2) (k : Fin 3), k.val ≤ m.val →
      max (concretePotentialN2 m.castSucc) (concretePotentialN2 m.succ) -
        concretePotentialN2 k ≤ 1 := by
  intro m k hk
  fin_cases m <;> fin_cases k
  all_goals first | (exfalso; revert hk; decide) | (simp [concretePotentialN2]; try norm_num)

theorem concretePotentialN2_rev_low :
    (2 : ℝ) ≤ (reversedPotential concretePotentialN2) (⟨1, by decide⟩ : Fin 2).castSucc -
      (reversedPotential concretePotentialN2) (⟨0, by decide⟩ : Fin 3) := by
  simp [reversedPotential, concretePotentialN2]
  norm_num

theorem concretePotentialN2_rev_high :
    ∀ (m : Fin 2) (k : Fin 3), k.val ≤ m.val →
      (reversedPotential concretePotentialN2) m.castSucc -
        (reversedPotential concretePotentialN2) k ≤ 2 := by
  intro m k hk
  fin_cases m <;> fin_cases k
  all_goals first | (exfalso; revert hk; decide) | (simp [reversedPotential, concretePotentialN2]; try norm_num)

theorem concretePotentialN3_fwd_low :
    (1 : ℝ) ≤ concretePotentialN3 (⟨1, by decide⟩ : Fin 3).castSucc -
      concretePotentialN3 (⟨0, by decide⟩ : Fin 4) := by
  simp [concretePotentialN3]

theorem concretePotentialN3_fwd_high :
    ∀ (m : Fin 3) (k : Fin 4), k.val ≤ m.val →
      concretePotentialN3 m.castSucc - concretePotentialN3 k ≤ 1 := by
  intro m k hk
  fin_cases m <;> fin_cases k
  all_goals first | (exfalso; revert hk; decide) | (simp [concretePotentialN3]; try norm_num)

theorem concretePotentialN3_fwd_edge_high :
    ∀ (m : Fin 3) (k : Fin 4), k.val ≤ m.val →
      max (concretePotentialN3 m.castSucc) (concretePotentialN3 m.succ) -
        concretePotentialN3 k ≤ 1 := by
  intro m k hk
  fin_cases m <;> fin_cases k
  all_goals first | (exfalso; revert hk; decide) | (simp [concretePotentialN3]; try norm_num)

theorem concretePotentialN3_rev_low :
    (2 : ℝ) ≤ (reversedPotential concretePotentialN3) (⟨2, by decide⟩ : Fin 3).castSucc -
      (reversedPotential concretePotentialN3) (⟨0, by decide⟩ : Fin 4) := by
  simp [reversedPotential, concretePotentialN3]
  norm_num

theorem concretePotentialN3_rev_high :
    ∀ (m : Fin 3) (k : Fin 4), k.val ≤ m.val →
      (reversedPotential concretePotentialN3) m.castSucc -
        (reversedPotential concretePotentialN3) k ≤ 2 := by
  intro m k hk
  fin_cases m <;> fin_cases k
  all_goals first | (exfalso; revert hk; decide) | (simp [reversedPotential, concretePotentialN3]; try norm_num)

theorem thirty_two_le_exp_five : (32 : ℝ) ≤ Real.exp 5 := by
  have hExp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hExp2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have hExp4 : (16 : ℝ) ≤ (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by nlinarith
  rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  nlinarith

theorem concreteMarkovN2Params_in_window :
    markovWindowDynamicsLaw concreteMarkovN2Params false := by
  have hFloor : livingTempFloor 2 (Real.exp (-4)) < 3 := by
    unfold livingTempFloor
    rw [Real.log_exp]
    norm_num
  have hLogLt : Real.log (((2 : ℝ) + 1) ^ 2) < 5 := by
    have h9 : ((2 : ℝ) + 1) ^ 2 < Real.exp 5 := by linarith [thirty_two_le_exp_five]
    calc Real.log (((2 : ℝ) + 1) ^ 2) < Real.log (Real.exp 5) := Real.log_lt_log (by positivity) h9
      _ = 5 := Real.log_exp 5
  have hCeil : 3 < livingTempCeiling 2 1 (Real.exp (-8)) := by
    unfold livingTempCeiling
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    norm_num at hLogLt ⊢
    linarith
  have hWin := living_temp_window_sufficient (N := 2) (β := 3) (ΔF_fwd := 1) (ΔF_rev := 2)
    (p_nuc := Real.exp (-8)) (p_disrupt := Real.exp (-4))
    (by norm_num) (by norm_num) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by norm_num))
    (by decide) concretePotentialN2_fwd_high (mRev := ⟨1, by decide⟩) (kRev := ⟨0, by decide⟩)
    (by decide) concretePotentialN2_rev_low hFloor hCeil
  have hFwLow := freidlin_wentzell_lower_bound (N := 2) (β := 3) (ΔU := 1) (by norm_num)
    (m₀ := ⟨1, by decide⟩) (k₀ := ⟨0, by decide⟩) (by decide) concretePotentialN2_fwd_low
  have hFwHigh := freidlin_wentzell_upper_bound (N := 2) (β := 3) (ΔU := 1) (by norm_num)
    concretePotentialN2_fwd_high
  refine ⟨by decide, by norm_num [concreteMarkovN2Params], by norm_num [concreteMarkovN2Params],
    by norm_num [concreteMarkovN2Params], Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by norm_num), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by norm_num),
    hFwLow, hFwHigh, hWin.2.1, hWin.2.2⟩

/-- **`独 ⊭` (`markov_nucleation_paramIndep_nonentailment`):**
Satisfying microscopic Markov reversibility, derived Freidlin–Wentzell bounds, and living-window
nucleation & retention is `Becoming.Kernel.Modal.ParamIndep` with respect to evaluative inclusion
of uncoupled one-way outsiders (`care : Bool`), hence by `ParamIndep.cannot_entail` never entails
counting one-way outsiders. -/
theorem markov_nucleation_paramIndep_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧
        dynLaw d₀ false ∧
        ¬ Target false ∧
        Target true ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Target : Bool → Prop := fun care => care = true
  have hInd : Kernel.Modal.ParamIndep (markovWindowDynamicsLaw (N := 2)) := fun _ _ _ h => h
  have hHold : markovWindowDynamicsLaw concreteMarkovN2Params false :=
    concreteMarkovN2Params_in_window
  have hNoEnt : ¬ (∀ d' care, markovWindowDynamicsLaw (N := 2) d' care → Target care) :=
    Kernel.Modal.ParamIndep.cannot_entail (law := markovWindowDynamicsLaw (N := 2)) hInd
      (d := concreteMarkovN2Params) (v := false) hHold (v₀ := false) Bool.noConfusion
  exact ⟨MarkovNucleationParams 2, markovWindowDynamicsLaw (N := 2), concreteMarkovN2Params,
    Target, hInd, hHold, Bool.noConfusion, rfl, hNoEnt⟩

/-- Named `Prop` master witness packaging microscopic Metropolis reversibility, exact Poisson
hitting-time equations, derived Freidlin–Wentzell / Arrhenius bounds, metastable separation,
living inverse-temperature window, frozen-`同` & chaos-`乱` walls, and `验 ⊭` / `独 ⊭`. -/
structure MicroscopicMarkovNucleationWitness
    (N : ℕ) (U : Fin (N + 1) → ℝ) (ΔF_fwd ΔF_rev p_nuc p_disrupt β_live : ℝ) : Prop where
  row_nonneg : ∀ i j : Fin (N + 1), 0 ≤ metropolisKernel β_live U i j
  row_sum_one : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), metropolisKernel β_live U i j = 1
  detailed_balance : ∀ i j : Fin (N + 1),
    gibbsWeight β_live U i * metropolisKernel β_live U i j =
      gibbsWeight β_live U j * metropolisKernel β_live U j i
  gibbs_invariant : ∀ j : Fin (N + 1),
    ∑ i : Fin (N + 1), gibbsWeight β_live U i * metropolisKernel β_live U i j =
      gibbsWeight β_live U j
  exact_boundary_zero : exactHittingTime β_live U ⟨N, Nat.lt_succ_self N⟩ = 0
  exact_poisson_eq : ∀ i : Fin (N + 1), i.val < N →
    ∑ j : Fin (N + 1), metropolisKernel β_live U i j * exactHittingTime β_live U j + 1 =
      exactHittingTime β_live U i
  birth_death_poisson_eq : ∀ i : Fin (N + 1), i.val < N →
    birthDeathGenerator β_live U (meanHittingTimeFrom β_live U) i = -1
  mean_hitting_pos : 0 < meanHittingTime β_live U
  fw_lower_bound : Real.exp (β_live * ΔF_fwd) ≤ meanHittingTime β_live U
  fw_upper_bound : meanHittingTime β_live U ≤ ((N : ℝ) + 1) ^ 2 * Real.exp (β_live * ΔF_fwd)
  exact_fw_upper_bound :
    exactHittingTime β_live U 0 ≤ ((N : ℝ) + 1) ^ 2 * Real.exp (β_live * ΔF_fwd)
  arrhenius_sandwich :
    arrheniusRate ΔF_fwd (1 / β_live) / ((N : ℝ) + 1) ^ 2 ≤ microEscapeRate β_live U ∧
      microEscapeRate β_live U ≤ arrheniusRate ΔF_fwd (1 / β_live)
  metastable_separation :
    Real.exp (β_live * (ΔF_rev - ΔF_fwd)) * microEscapeRate β_live (reversedPotential U) ≤
      ((N : ℝ) + 1) ^ 2 * microEscapeRate β_live U
  living_window_nucleates : p_nuc < microEscapeRate β_live U
  living_window_retains : microEscapeRate β_live (reversedPotential U) < p_disrupt
  frozen_wall : ∀ β_hi : ℝ, frozenTempThreshold ΔF_fwd p_nuc ≤ β_hi →
    microEscapeRate β_hi U ≤ p_nuc
  chaos_wall : ∀ β_lo : ℝ, 0 < β_lo → β_lo ≤ chaosTempThreshold N ΔF_rev p_disrupt →
    p_disrupt ≤ microEscapeRate β_lo (reversedPotential U)
  prefix_noncert : ∀ (T : ℕ) (cert : (ℕ → ℝ) → Prop),
    Kernel.Modal.Closed (fun a b => markovTracePrefix T a = markovTracePrefix T b) cert →
    ¬ ((∀ tr, eternalNucleationViable U p_nuc p_disrupt tr → cert tr) ∧
      (∀ tr, cert tr → eternalNucleationViable U p_nuc p_disrupt tr))
  paramIndep_nonentail :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧ dynLaw d₀ false ∧ ¬ Target false ∧ Target true ∧
      ¬ (∀ d' care, dynLaw d' care → Target care)

/-- Master theorem constructing `MicroscopicMarkovNucleationWitness` for any valid discrete
bistable potential `U` on `Fin (N + 1)` and `β_live` inside the living temperature window. -/
theorem microscopic_markov_nucleation_master
    {N : ℕ} {U : Fin (N + 1) → ℝ} {ΔF_fwd ΔF_rev p_nuc p_disrupt β_live : ℝ}
    (hN : 0 < N) (hFwdPos : 0 < ΔF_fwd) (hRevPos : 0 < ΔF_rev)
    (hpn0 : 0 < p_nuc) (hpn1 : p_nuc < 1) (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1)
    {mFwd : Fin N} {kFwd : Fin (N + 1)} (hkFwd : kFwd.val ≤ mFwd.val)
    (hFwdLow : ΔF_fwd ≤ U mFwd.castSucc - U kFwd)
    (hFwdHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val → U m.castSucc - U k ≤ ΔF_fwd)
    (hFwdEdgeHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val →
      max (U m.castSucc) (U m.succ) - U k ≤ ΔF_fwd)
    {mRev : Fin N} {kRev : Fin (N + 1)} (hkRev : kRev.val ≤ mRev.val)
    (hRevLow : ΔF_rev ≤ reversedPotential U mRev.castSucc - reversedPotential U kRev)
    (hRevHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val →
      reversedPotential U m.castSucc - reversedPotential U k ≤ ΔF_rev)
    (hFloor : livingTempFloor ΔF_rev p_disrupt < β_live)
    (hCeil : β_live < livingTempCeiling N ΔF_fwd p_nuc) :
    MicroscopicMarkovNucleationWitness N U ΔF_fwd ΔF_rev p_nuc p_disrupt β_live := by
  have hWin := living_temp_window_sufficient hFwdPos hRevPos hpn0 hpd0 hpd1 hN
    hFwdHigh hkRev hRevLow hFloor hCeil
  have hβPos : 0 < β_live := hWin.1
  have hβNonneg : 0 ≤ β_live := le_of_lt hβPos
  have hεPos : 0 < 1 / β_live := div_pos one_pos hβPos
  have hInvEq : 1 / (1 / β_live) = β_live := by field_simp [hβPos.ne']
  have hSand := microEscapeRate_arrhenius_sandwich (ε := 1 / β_live) hεPos hkFwd hFwdLow hFwdHigh
  rw [hInvEq] at hSand
  have hFreezeTrap : microEscapeRate (frozenTempThreshold ΔF_fwd p_nuc) U ≤ p_nuc :=
    frozen_wall_escape_trapped hFwdPos hpn0 hpn1 hkFwd hFwdLow le_rfl
  exact {
    row_nonneg := fun i j => metropolisKernel_nonneg hβNonneg U i j
    row_sum_one := fun i => metropolisKernel_row_sum β_live U i
    detailed_balance := fun i j => metropolisKernel_detailed_balance β_live U i j
    gibbs_invariant := fun j => metropolisKernel_gibbs_invariant β_live U j
    exact_boundary_zero := exactHittingTime_boundary β_live U
    exact_poisson_eq := fun _ hi => exactHittingTime_step_eq β_live U hi
    birth_death_poisson_eq := fun _ hi => meanHittingTimeFrom_solves_poisson β_live U hi
    mean_hitting_pos := meanHittingTime_pos hN β_live U
    fw_lower_bound := freidlin_wentzell_lower_bound hβNonneg hkFwd hFwdLow
    fw_upper_bound := freidlin_wentzell_upper_bound hβNonneg hFwdHigh
    exact_fw_upper_bound := freidlin_wentzell_exact_upper_bound hβNonneg hFwdEdgeHigh
    arrhenius_sandwich := hSand
    metastable_separation :=
      metastable_timescale_separation hβNonneg hFwdHigh hkRev hRevLow
    living_window_nucleates := hWin.2.1
    living_window_retains := hWin.2.2
    frozen_wall := fun _ hGe => frozen_wall_escape_trapped hFwdPos hpn0 hpn1 hkFwd hFwdLow hGe
    chaos_wall := fun _ hβLoPos hLe =>
      (chaos_wall_collapse_breaches hRevPos hpd0 hβLoPos hN hRevHigh hLe).1
    prefix_noncert := fun T cert hClosed =>
      markov_nucleation_finite_prefix_noncertification
        hβPos hWin.2.1 hWin.2.2 hFreezeTrap T cert hClosed
    paramIndep_nonentail := markov_nucleation_paramIndep_nonentailment
  }

/-- **Concrete `N = 2` Witness (`U = [0, 1, -1]`, `ΔF_fwd = 1`, `ΔF_rev = 2`, `β = 3`):**
Realizes the full `MicroscopicMarkovNucleationWitness` inside `(2, 8 - log 9)`. -/
theorem microscopic_markov_concrete_n2_witness :
    MicroscopicMarkovNucleationWitness 2 concretePotentialN2 1 2
      (Real.exp (-8)) (Real.exp (-4)) 3 := by
  have hFloor : livingTempFloor 2 (Real.exp (-4)) < 3 := by
    unfold livingTempFloor
    rw [Real.log_exp]
    norm_num
  have hLogLt : Real.log (((2 : ℝ) + 1) ^ 2) < 5 := by
    have h9 : ((2 : ℝ) + 1) ^ 2 < Real.exp 5 := by linarith [thirty_two_le_exp_five]
    calc Real.log (((2 : ℝ) + 1) ^ 2) < Real.log (Real.exp 5) := Real.log_lt_log (by positivity) h9
      _ = 5 := Real.log_exp 5
  have hCeil : 3 < livingTempCeiling 2 1 (Real.exp (-8)) := by
    unfold livingTempCeiling
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    norm_num at hLogLt ⊢
    linarith
  exact microscopic_markov_nucleation_master (N := 2) (U := concretePotentialN2)
    (ΔF_fwd := 1) (ΔF_rev := 2) (p_nuc := Real.exp (-8)) (p_disrupt := Real.exp (-4)) (β_live := 3)
    (by decide) (by norm_num) (by norm_num)
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
    (mFwd := ⟨1, by decide⟩) (kFwd := ⟨0, by decide⟩) (by decide)
    concretePotentialN2_fwd_low concretePotentialN2_fwd_high concretePotentialN2_fwd_edge_high
    (mRev := ⟨1, by decide⟩) (kRev := ⟨0, by decide⟩) (by decide)
    concretePotentialN2_rev_low concretePotentialN2_rev_high hFloor hCeil

/-- **Concrete `N = 3` Witness (`U = [0, 1, 0, -1]`, `ΔF_fwd = 1`, `ΔF_rev = 2`, `β = 3`):**
Realizes the full `MicroscopicMarkovNucleationWitness` inside `(2, 8 - log 16)`. -/
theorem microscopic_markov_concrete_n3_witness :
    MicroscopicMarkovNucleationWitness 3 concretePotentialN3 1 2
      (Real.exp (-8)) (Real.exp (-4)) 3 := by
  have hFloor : livingTempFloor 2 (Real.exp (-4)) < 3 := by
    unfold livingTempFloor
    rw [Real.log_exp]
    norm_num
  have hLogLt : Real.log (((3 : ℝ) + 1) ^ 2) < 5 := by
    have h16 : ((3 : ℝ) + 1) ^ 2 < Real.exp 5 := by linarith [thirty_two_le_exp_five]
    calc Real.log (((3 : ℝ) + 1) ^ 2) < Real.log (Real.exp 5) := Real.log_lt_log (by positivity) h16
      _ = 5 := Real.log_exp 5
  have hCeil : 3 < livingTempCeiling 3 1 (Real.exp (-8)) := by
    unfold livingTempCeiling
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    norm_num at hLogLt ⊢
    linarith
  exact microscopic_markov_nucleation_master (N := 3) (U := concretePotentialN3)
    (ΔF_fwd := 1) (ΔF_rev := 2) (p_nuc := Real.exp (-8)) (p_disrupt := Real.exp (-4)) (β_live := 3)
    (by decide) (by norm_num) (by norm_num)
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
    (mFwd := ⟨1, by decide⟩) (kFwd := ⟨0, by decide⟩) (by decide)
    concretePotentialN3_fwd_low concretePotentialN3_fwd_high concretePotentialN3_fwd_edge_high
    (mRev := ⟨2, by decide⟩) (kRev := ⟨0, by decide⟩) (by decide)
    concretePotentialN3_rev_low concretePotentialN3_rev_high hFloor hCeil

end Item12ScopePhaseBoundary.MicroscopicMarkovNucleation
