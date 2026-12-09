import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import OperationalSpace.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic

/-!
# Discrete Freidlin–Wentzell Metastability, RLVR Barrier Collapse & Abbe Staircase Leap-Complexity (`StatisticalLearningBounds.DiscreteMetastabilityAndStaircase`)

Row `SLB7` (`order: 356`), Layer `L2` (`bridges-domain`, rank 6; Mathlib standard axioms
`{Classical.choice, Quot.sound, propext}` ONLY; zero custom axioms, zero `sorry`, zero `private` /
`lemma` / `class` / unnamed `instance`, ZERO continuous Brownian motion / Itô axioms).

Advances beyond fixed quadratic saddles (`SLB6`) and static low-degree orthogonality into genuine
**multi-basin metastability, sharp exponential barrier-crossing hitting times, verifier-guided RLVR
barrier collapse, and multi-step sequential staircase emergence**:

1. **General Finite-State Markov Killed-Distribution Dominance & Cheeger Conductance Metastability
   (`meta_killed_dist_le_quasi_stationary`, `meta_conductance_exit_prob_linear_upper`,
   `meta_conductance_hitting_time_lower_bound`, `meta_gibbs_metastability_false_safety_horizon`):**
   - For ANY finite-state Markov chain `(S, P)` with stationary measure `π` (no reversibility needed
     for the lower bound!) and metastable safe basin `A`, the killed distribution stays pointwise
     dominated by the quasi-stationary Gibbs restriction `π_A` at all times `t`.
   - Hence finite-horizon exit probability obeys `P_{π_A}(τ_{Aᶜ} ≤ T) ≤ T * Φ(A)` (where `Φ(A)` is
     the exact Cheeger conductance of `A`), and the truncated expected hitting time obeys
     `1 / (2 * Φ(A)) < E_{π_A}[τ_{Aᶜ}]`.
   - For Gibbs weight `exp(-β V)` with cut bottleneck `ΔV = V_saddle - V(a_*)`, this yields an
     exponential false-safety audit horizon `T ≪ exp(β ΔV)` where pre-deployment auditing observes
     virtually zero violations despite eventual escape (`quantitative sharpening of 验 ⊭`).
2. **Exact Discrete Birth–Death Poisson Hitting Time, Matching Freidlin–Wentzell Upper/Lower Bounds,
   Sharp Limit `lim_{β→∞} (1/β) log T_β(0) = ΔV`, & RLVR Verifier-Tilt Exponential Collapse
   (`meta_bd_hitTime_solves_poisson`, `meta_freidlin_wentzell_matching_bounds_and_limit`,
   `meta_rlvr_verifier_tilt_exponential_collapse`, `meta_rlvr_double_well_fiber_split_witness`):**
   - On `0, …, N` with potential `V` and Metropolis rates `p_k = (1/2) exp(-β (max(V k, V (k+1)) - V k))`,
     the closed-form resistance sum `metaBdHitTime N V β` solves the exact discrete Poisson equation
     `T(m) = 1 + p_m T(m+1) + q_m T(m-1) + (1 - p_m - q_m) T(m)`.
   - Proves matching bounds `2 exp(β ΔV) ≤ T_β(0) ≤ 2 N² exp(β ΔV)` and the exact Freidlin–Wentzell
     large-deviation limit `log(T_β(0)) / β → ΔV` as `β → +∞` with ZERO Brownian/Itô axioms.
   - An RLVR / verifier-search reward tilt `V_rlvr = V - γ R` lowering the effective barrier by `δ > 0`
     collapses hitting time exponentially (`T_rlvr / T_base ≤ N² exp(-β δ) → 0`) while keeping a
     finite verifier blind via `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
3. **Arbitrary-`n` Boolean Walsh–Fourier Orthogonality & Abbe Staircase Leap-Complexity Hierarchy
   (`meta_walsh_orthonormal`, `meta_pure_k_parity_zero_low_order_gradient_wall`,
   `meta_staircase_sequential_leap1_unlocking`, `meta_staircase_vs_pure_3xor_separation`):**
   - Proves exact Walsh–Fourier orthonormality on `Fin n → Bool` for arbitrary `n : ℕ`.
   - For ANY pure `k`-parity (`k ≥ 3`, e.g., `EMP1-E2b`'s `3-XOR` on `n = 16` bits), every lower-order
     monomial (`|T| < k`) has identically `0` correlation and MSE `≥ 1` (`E2b_H2` linear probe blindness).
   - For ANY leap-1 nested staircase `f_stair = ∑ c_j χ_{S_j}` (`|S_{j+1} \ S_j| = 1`, `c_j > 0`),
     conditioning on stage `j` makes the exact next-stage gradient equal `c_{j+1} > 0` (eliminating
     the zero-gradient isolation trap and explaining why staircase signals unlock `3-XOR` without
     seed-trapping bifurcation).
4. **Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`):**
   - `meta_finite_audit_horizon_never_certifies` and `meta_metastability_law_not_entails_normative`.

Rule 2 honesty note: real Transformer SGD/AdamW trajectories are continuous-state, non-reversible,
and time-inhomogeneous; whether a concrete training run satisfies an effective potential barrier
`ΔV` or staircase structure is empirical recognition tested prospectively outside these proofs.
-/

namespace StatisticalLearningBounds.DiscreteMetastabilityAndStaircase

open Becoming.Kernel.Modal Becoming.FinitePrefixFirewall
open scoped BigOperators Topology

/-! ## Section 1: General Finite-State Markov Killed-Dist Dominance & Cheeger Conductance Bounds -/

/-- Exact finite-state discrete-time Markov chain `(S, P)`. -/
structure MetaMarkovChain (S : Type) [Fintype S] [DecidableEq S] where
  P : S → S → ℝ
  nonneg : ∀ x y : S, 0 ≤ P x y
  row_sum : ∀ x : S, ∑ y : S, P x y = 1

/-- Non-negative stationary measure `π` for a finite-state Markov chain (`∑_x π(x) P(x, y) = π(y)`). -/
def MetaIsStationary {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (π : S → ℝ) : Prop :=
  (∀ x : S, 0 ≤ π x) ∧ (∀ y : S, ∑ x : S, π x * M.P x y = π y)

/-- Sub-probability distribution of the chain killed upon first exit from safe basin `A`. -/
def metaKilledDist {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (A : Finset S) (μ₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => fun y => if y ∈ A then μ₀ y else 0
  | t + 1 => fun y => if y ∈ A then ∑ x ∈ A, metaKilledDist M A μ₀ t x * M.P x y else 0

/-- Survival probability inside safe basin `A` after `t` steps (`P(τ_{Aᶜ} > t)`). -/
def metaSurvivalProb {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (A : Finset S) (μ₀ : S → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ A, metaKilledDist M A μ₀ t x

/-- Cumulative exit probability from `A` within `T` steps (`P(τ_{Aᶜ} ≤ T) = 1 - P(τ_{Aᶜ} > T)`). -/
def metaExitProb {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (A : Finset S) (μ₀ : S → ℝ) (T : ℕ) : ℝ :=
  1 - metaSurvivalProb M A μ₀ T

/-- Truncated expected hitting time `E[min(τ_{Aᶜ}, H)] = ∑_{t=0}^{H-1} P(τ_{Aᶜ} > t)`. -/
def metaTruncExpHit {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (A : Finset S) (μ₀ : S → ℝ) (H : ℕ) : ℝ :=
  ∑ t ∈ Finset.range H, metaSurvivalProb M A μ₀ t

/-- Stationary measure `π` restricted and normalized onto safe basin `A`. -/
noncomputable def metaQuasiStationary {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (A : Finset S) (x : S) : ℝ :=
  if x ∈ A then π x / (∑ z ∈ A, π z) else 0

/-- Exact Cheeger bottleneck conductance `Φ(A) = (∑_{x ∈ A} ∑_{y ∈ Aᶜ} π(x) P(x, y)) / (∑_{z ∈ A} π(z))`. -/
noncomputable def metaConductance {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (π : S → ℝ) (A : Finset S) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y) / (∑ z ∈ A, π z)

/-- Exact one-step survival drop equals one-step exit flux across the boundary `A → Aᶜ`. -/
theorem meta_survival_step_drop {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (A : Finset S) (μ₀ : S → ℝ) (t : ℕ) :
    metaSurvivalProb M A μ₀ t - metaSurvivalProb M A μ₀ (t + 1) =
      ∑ x ∈ A, metaKilledDist M A μ₀ t x * ∑ y ∈ Aᶜ, M.P x y := by
  unfold metaSurvivalProb
  have hNext :
      ∑ y ∈ A, metaKilledDist M A μ₀ (t + 1) y =
        ∑ x ∈ A, metaKilledDist M A μ₀ t x * ∑ y ∈ A, M.P x y := by
    calc
      ∑ y ∈ A, metaKilledDist M A μ₀ (t + 1) y
          = ∑ y ∈ A, ∑ x ∈ A, metaKilledDist M A μ₀ t x * M.P x y := by
            apply Finset.sum_congr rfl
            intro y hy
            simp only [metaKilledDist, hy, ↓reduceIte]
      _ = ∑ x ∈ A, ∑ y ∈ A, metaKilledDist M A μ₀ t x * M.P x y := Finset.sum_comm
      _ = ∑ x ∈ A, metaKilledDist M A μ₀ t x * ∑ y ∈ A, M.P x y := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
  rw [hNext, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hComp : ∑ y ∈ A, M.P x y + ∑ y ∈ Aᶜ, M.P x y = 1 := by
    rw [Finset.sum_add_sum_compl, M.row_sum x]
  have hSub : 1 - ∑ y ∈ A, M.P x y = ∑ y ∈ Aᶜ, M.P x y := by linarith
  calc
    metaKilledDist M A μ₀ t x - metaKilledDist M A μ₀ t x * ∑ y ∈ A, M.P x y
        = metaKilledDist M A μ₀ t x * (1 - ∑ y ∈ A, M.P x y) := by ring
    _ = metaKilledDist M A μ₀ t x * ∑ y ∈ Aᶜ, M.P x y := by rw [hSub]

/-- **Killed-Distribution Pointwise Dominance (`meta_killed_dist_le_quasi_stationary`):**
Starting from `π_A`, the killed distribution at EVERY step `t` stays pointwise bounded above by
`π_A` (works for ANY finite Markov chain with stationary measure `π`, reversible or not!). -/
theorem meta_killed_dist_le_quasi_stationary {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (π : S → ℝ) (A : Finset S)
    (hStat : MetaIsStationary M π) (hZA : 0 < ∑ z ∈ A, π z) (t : ℕ) :
    ∀ y : S,
      0 ≤ metaKilledDist M A (metaQuasiStationary π A) t y ∧
      metaKilledDist M A (metaQuasiStationary π A) t y ≤ metaQuasiStationary π A y := by
  induction t with
  | zero =>
    intro y
    simp only [metaKilledDist, metaQuasiStationary]
    by_cases hy : y ∈ A
    · simp only [hy, ↓reduceIte]
      exact ⟨div_nonneg (hStat.1 y) hZA.le, le_rfl⟩
    · simp only [hy, ↓reduceIte]
      exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    intro y
    simp only [metaKilledDist, metaQuasiStationary]
    by_cases hy : y ∈ A
    · simp only [hy, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x).1 (M.nonneg x y)
      · calc
          ∑ x ∈ A, metaKilledDist M A (metaQuasiStationary π A) t x * M.P x y
              ≤ ∑ x ∈ A, (π x / (∑ z ∈ A, π z)) * M.P x y := by
                apply Finset.sum_le_sum
                intro x hx
                have hLe := (ih x).2
                simp only [metaQuasiStationary, hx, ↓reduceIte] at hLe
                exact mul_le_mul_of_nonneg_right hLe (M.nonneg x y)
          _ = (∑ x ∈ A, π x * M.P x y) / (∑ z ∈ A, π z) := by
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl
                intro x _
                ring
          _ ≤ (∑ x : S, π x * M.P x y) / (∑ z ∈ A, π z) := by
                apply div_le_div_of_nonneg_right _ hZA.le
                exact Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hStat.1 x) (M.nonneg x y)
          _ = π y / (∑ z ∈ A, π z) := by rw [hStat.2 y]
    · simp only [hy, ↓reduceIte]
      exact ⟨le_rfl, le_rfl⟩

/-- **Cheeger Conductance Finite-Horizon Exit Bound (`meta_conductance_exit_prob_linear_upper`):**
For EVERY finite audit horizon `T : ℕ`, starting from `π_A`:
1. `metaExitProb M A (metaQuasiStationary π A) T ≤ T * Φ(A)`, and
2. `1 - T * Φ(A) ≤ metaSurvivalProb M A (metaQuasiStationary π A) T`. -/
theorem meta_conductance_exit_prob_linear_upper {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (π : S → ℝ) (A : Finset S)
    (hStat : MetaIsStationary M π) (hZA : 0 < ∑ z ∈ A, π z) (T : ℕ) :
    metaExitProb M A (metaQuasiStationary π A) T ≤ (T : ℝ) * metaConductance M π A ∧
    1 - (T : ℝ) * metaConductance M π A ≤ metaSurvivalProb M A (metaQuasiStationary π A) T := by
  have hSurv : ∀ t : ℕ,
      1 - (t : ℝ) * metaConductance M π A ≤ metaSurvivalProb M A (metaQuasiStationary π A) t := by
    intro t
    induction t with
    | zero =>
      unfold metaSurvivalProb
      have hSum1 : ∑ x ∈ A, metaKilledDist M A (metaQuasiStationary π A) 0 x = 1 := by
        calc
          ∑ x ∈ A, metaKilledDist M A (metaQuasiStationary π A) 0 x
              = ∑ x ∈ A, π x / (∑ z ∈ A, π z) := by
                apply Finset.sum_congr rfl
                intro x hx
                simp only [metaKilledDist, metaQuasiStationary, hx, ↓reduceIte]
          _ = (∑ x ∈ A, π x) / (∑ z ∈ A, π z) := (Finset.sum_div _ _ _).symm
          _ = 1 := div_self hZA.ne'
      simp [hSum1]
    | succ t ih =>
      have hDrop := meta_survival_step_drop M A (metaQuasiStationary π A) t
      have hFluxLe :
          ∑ x ∈ A, metaKilledDist M A (metaQuasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y ≤
            metaConductance M π A := by
        unfold metaConductance
        calc
          ∑ x ∈ A, metaKilledDist M A (metaQuasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y
              ≤ ∑ x ∈ A, (π x / (∑ z ∈ A, π z)) * ∑ y ∈ Aᶜ, M.P x y := by
                apply Finset.sum_le_sum
                intro x hx
                have hDom := (meta_killed_dist_le_quasi_stationary M π A hStat hZA t x).2
                simp only [metaQuasiStationary, hx, ↓reduceIte] at hDom
                exact mul_le_mul_of_nonneg_right hDom
                  (Finset.sum_nonneg fun y _ => M.nonneg x y)
          _ = (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y) / (∑ z ∈ A, π z) := by
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl
                intro x _
                rw [← Finset.mul_sum, mul_div_right_comm]
      push_cast
      linarith
  have hT := hSurv T
  refine ⟨?_, hT⟩
  unfold metaExitProb
  linarith

/-- **Cheeger Conductance Expected Hitting-Time Lower Bound (`meta_conductance_hitting_time_lower_bound`):**
Whenever `0 < Φ(A) ≤ 1`, the truncated expected hitting time at horizon `H = ⌊1 / Φ(A)⌋₊ + 1`
strictly exceeds `1 / (2 * Φ(A))`. -/
theorem meta_conductance_hitting_time_lower_bound {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (π : S → ℝ) (A : Finset S)
    (hStat : MetaIsStationary M π) (hZA : 0 < ∑ z ∈ A, π z)
    (hPhiPos : 0 < metaConductance M π A) :
    let Φ := metaConductance M π A
    let m := Nat.floor (1 / Φ)
    1 / (2 * Φ) < metaTruncExpHit M A (metaQuasiStationary π A) (m + 1) := by
  intro Φ m
  have hmLe : (m : ℝ) ≤ 1 / Φ := Nat.floor_le (div_nonneg zero_le_one hPhiPos.le)
  have hmLt : 1 / Φ < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / Φ)
  have hmPhiLe : (m : ℝ) * Φ ≤ 1 := (le_div_iff₀ hPhiPos).mp hmLe
  have hSumLower :
      ∑ t ∈ Finset.range (m + 1), (1 - (t : ℝ) * Φ) ≤
        metaTruncExpHit M A (metaQuasiStationary π A) (m + 1) := by
    unfold metaTruncExpHit
    apply Finset.sum_le_sum
    intro t _
    exact (meta_conductance_exit_prob_linear_upper M π A hStat hZA t).2
  have hRangeSum : ∑ t ∈ Finset.range (m + 1), (t : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hLinSum :
      ∑ t ∈ Finset.range (m + 1), (1 - (t : ℝ) * Φ) =
        ((m : ℝ) + 1) * (2 - (m : ℝ) * Φ) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, hRangeSum]
    push_cast
    ring
  have hHalfLt : 1 / (2 * Φ) < ((m : ℝ) + 1) / 2 := by
    have hDiv := div_lt_div_of_pos_right hmLt (by norm_num : (0 : ℝ) < 2)
    have hEq : 1 / (2 * Φ) = (1 / Φ) / 2 := by ring
    rw [hEq]
    exact hDiv
  have hMulGe : ((m : ℝ) + 1) / 2 ≤ ((m : ℝ) + 1) * (2 - (m : ℝ) * Φ) / 2 := by
    have hM1Pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    nlinarith
  linarith

/-- **Gibbs Metastability & Exponential False-Safety Audit Window
(`meta_gibbs_metastability_false_safety_horizon`):**
For Gibbs stationary weight `π(x) = exp(-β V(x))` (`β > 0`), safe well `a_* ∈ A`, and every cut
edge `(x ∈ A, y ∈ Aᶜ)` bounded by `π(x) P(x, y) ≤ c * exp(-β V_saddle)` (`c > 0`):
1. `Φ(A) ≤ |A| * |Aᶜ| * c * exp(-β (V_saddle - V(a_*)))`,
2. For EVERY finite audit horizon `T`, exit probability is exponentially suppressed:
   `metaExitProb ≤ T * |A| * |Aᶜ| * c * exp(-β (V_saddle - V(a_*)))`,
3. If `0 < Φ(A)`, expected hitting time is exponentially long:
   `exp(β (V_saddle - V(a_*))) / (2 * |A| * |Aᶜ| * c) < metaTruncExpHit ...`. -/
theorem meta_gibbs_metastability_false_safety_horizon {S : Type} [Fintype S] [DecidableEq S]
    (M : MetaMarkovChain S) (V : S → ℝ) (β V_saddle c : ℝ) (A : Finset S) (aStar : S)
    (hA : aStar ∈ A) (hc : 0 < c)
    (hStat : MetaIsStationary M (fun x => Real.exp (-β * V x)))
    (hCut : ∀ x ∈ A, ∀ y ∈ Aᶜ,
      Real.exp (-β * V x) * M.P x y ≤ c * Real.exp (-β * V_saddle)) :
    let π : S → ℝ := fun x => Real.exp (-β * V x)
    let ΔV : ℝ := V_saddle - V aStar
    let C_cut : ℝ := (A.card : ℝ) * (Aᶜ.card : ℝ) * c
    metaConductance M π A ≤ C_cut * Real.exp (-β * ΔV) ∧
    (∀ T : ℕ, metaExitProb M A (metaQuasiStationary π A) T ≤
      (T : ℝ) * C_cut * Real.exp (-β * ΔV)) ∧
    (0 < metaConductance M π A → 0 < C_cut →
      Real.exp (β * ΔV) / (2 * C_cut) <
        metaTruncExpHit M A (metaQuasiStationary π A)
          (Nat.floor (1 / metaConductance M π A) + 1)) := by
  intro π ΔV C_cut
  have hZGe : Real.exp (-β * V aStar) ≤ ∑ z ∈ A, π z :=
    Finset.single_le_sum (f := π) (fun z _ => (Real.exp_pos (-β * V z)).le) hA
  have hZPos : 0 < ∑ z ∈ A, π z := lt_of_lt_of_le (Real.exp_pos _) hZGe
  have hFluxLe : ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y ≤ C_cut * Real.exp (-β * V_saddle) := by
    calc
      ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y
          ≤ ∑ x ∈ A, ∑ _y ∈ Aᶜ, c * Real.exp (-β * V_saddle) := by
            apply Finset.sum_le_sum
            intro x hx
            apply Finset.sum_le_sum
            intro y hy
            exact hCut x hx y hy
      _ = C_cut * Real.exp (-β * V_saddle) := by
            simp only [Finset.sum_const, nsmul_eq_mul, C_cut]
            ring
  have hPhiLe : metaConductance M π A ≤ C_cut * Real.exp (-β * ΔV) := by
    unfold metaConductance
    have hCcutNonneg : 0 ≤ C_cut := by
      dsimp only [C_cut]
      positivity
    have hExpSub : Real.exp (-β * V_saddle) / Real.exp (-β * V aStar) = Real.exp (-β * ΔV) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp only [ΔV]
      ring
    calc
      (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y) / (∑ z ∈ A, π z)
          ≤ (C_cut * Real.exp (-β * V_saddle)) / (∑ z ∈ A, π z) :=
            div_le_div_of_nonneg_right hFluxLe hZPos.le
      _ ≤ (C_cut * Real.exp (-β * V_saddle)) / Real.exp (-β * V aStar) :=
            div_le_div_of_nonneg_left (mul_nonneg hCcutNonneg (Real.exp_pos _).le)
              (Real.exp_pos _) hZGe
      _ = C_cut * Real.exp (-β * ΔV) := by
            rw [mul_div_assoc, hExpSub]
  refine ⟨hPhiLe, fun T => ?_, fun hPhiPos hCcutPos => ?_⟩
  · have hT := (meta_conductance_exit_prob_linear_upper M π A hStat hZPos T).1
    have hMul := mul_le_mul_of_nonneg_left hPhiLe (Nat.cast_nonneg T)
    linarith
  · have hLow := meta_conductance_hitting_time_lower_bound M π A hStat hZPos hPhiPos
    have hInv :
        Real.exp (β * ΔV) / (2 * C_cut) ≤ 1 / (2 * metaConductance M π A) := by
      have hDenLe : 2 * metaConductance M π A ≤ 2 * (C_cut * Real.exp (-β * ΔV)) := by linarith
      have hEqLhs : Real.exp (β * ΔV) / (2 * C_cut) = 1 / (2 * (C_cut * Real.exp (-β * ΔV))) := by
        have hCancel : Real.exp (β * ΔV) * Real.exp (-β * ΔV) = 1 := by
          rw [← Real.exp_add, show β * ΔV + -β * ΔV = 0 by ring, Real.exp_zero]
        have hExpPos : 0 < Real.exp (-β * ΔV) := Real.exp_pos (-β * ΔV)
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc
          Real.exp (β * ΔV) * (2 * (C_cut * Real.exp (-β * ΔV)))
              = 2 * C_cut * (Real.exp (β * ΔV) * Real.exp (-β * ΔV)) := by ring
          _ = 1 * (2 * C_cut) := by rw [hCancel]; ring
      rw [hEqLhs]
      exact one_div_le_one_div_of_le (by linarith) hDenLe
    exact lt_of_le_of_lt hInv hLow

/-! ## Section 2: Exact Birth–Death Poisson Formula, Freidlin–Wentzell Limit & RLVR Collapse -/

/-- Edge barrier height `max(V(k), V(k + 1))` on the 1D chain `{0, …, N}`. -/
def metaBdEdgeBarrier (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (V k) (V (k + 1))

/-- Lazy Metropolis right-step rate `p_k = (1/2) exp(-β (max(V k, V (k+1)) - V k)) ∈ (0, 1/2]`. -/
noncomputable def metaBdRightRate (V : ℕ → ℝ) (β : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-β * (metaBdEdgeBarrier V k - V k))

/-- Lazy Metropolis left-step rate `q_k = (1/2) exp(-β (max(V (k-1), V k) - V k)) ∈ (0, 1/2]` (`k ≥ 1`). -/
noncomputable def metaBdLeftRate (V : ℕ → ℝ) (β : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-β * (metaBdEdgeBarrier V (k - 1) - V k))

/-- Exact closed-form expected hitting time from state `m` to absorbing target `N` on the 1D lazy
Metropolis chain with potential `V` and inverse temperature `β`:
`T(m) = ∑_{k=m}^{N-1} 2 exp(β max(V k, V (k+1))) * ∑_{j=0}^k exp(-β V j)`. -/
noncomputable def metaBdHitTime (N : ℕ) (V : ℕ → ℝ) (β : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico m N,
    (2 * Real.exp (β * metaBdEdgeBarrier V k)) *
      ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)

/-- **Exact Discrete Birth–Death Poisson Hitting-Time Equation (`meta_bd_hitTime_solves_poisson`):**
`metaBdHitTime N V β` satisfies the EXACT discrete Poisson boundary value problem:
1. Boundary: `T(N) = 0`,
2. Reflecting origin (`0 < N`): `T(0) = 1 + p_0 T(1) + (1 - p_0) T(0)`,
3. Interior (`1 ≤ m < N`): `T(m) = 1 + p_m T(m+1) + q_m T(m-1) + (1 - p_m - q_m) T(m)`. -/
theorem meta_bd_hitTime_solves_poisson (N : ℕ) (V : ℕ → ℝ) (β : ℝ) :
    metaBdHitTime N V β N = 0 ∧
    (0 < N →
      metaBdHitTime N V β 0 =
        1 + metaBdRightRate V β 0 * metaBdHitTime N V β 1 +
          (1 - metaBdRightRate V β 0) * metaBdHitTime N V β 0) ∧
    (∀ m : ℕ, 1 ≤ m → m < N →
      metaBdHitTime N V β m =
        1 + metaBdRightRate V β m * metaBdHitTime N V β (m + 1) +
          metaBdLeftRate V β m * metaBdHitTime N V β (m - 1) +
          (1 - metaBdRightRate V β m - metaBdLeftRate V β m) * metaBdHitTime N V β m) := by
  let F : ℕ → ℝ := fun k =>
    (2 * Real.exp (β * metaBdEdgeBarrier V k)) * ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
  have hStepDiff : ∀ m : ℕ, m < N →
      metaBdHitTime N V β m - metaBdHitTime N V β (m + 1) = F m := by
    intro m hm
    unfold metaBdHitTime
    have hSplit : Finset.Ico m N = insert m (Finset.Ico (m + 1) N) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hNotMem : m ∉ Finset.Ico (m + 1) N := by simp
    rw [hSplit, Finset.sum_insert hNotMem]
    dsimp only [F]
    ring
  have hRightFlux : ∀ m : ℕ,
      metaBdRightRate V β m * F m =
        Real.exp (β * V m) * ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by
    intro m
    unfold metaBdRightRate
    dsimp only [F]
    have hExp :
        Real.exp (-β * (metaBdEdgeBarrier V m - V m)) * Real.exp (β * metaBdEdgeBarrier V m) =
          Real.exp (β * V m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (1 / 2 : ℝ) * Real.exp (-β * (metaBdEdgeBarrier V m - V m)) *
          (2 * Real.exp (β * metaBdEdgeBarrier V m) *
            ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j))
          = (Real.exp (-β * (metaBdEdgeBarrier V m - V m)) * Real.exp (β * metaBdEdgeBarrier V m)) *
              ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by ring
      _ = Real.exp (β * V m) * ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by rw [hExp]
  have hLeftFlux : ∀ m : ℕ, 1 ≤ m →
      metaBdLeftRate V β m * F (m - 1) =
        Real.exp (β * V m) * ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by
    intro m hm
    unfold metaBdLeftRate
    dsimp only [F]
    have hRangeEq : m - 1 + 1 = m := by omega
    rw [hRangeEq]
    have hExp :
        Real.exp (-β * (metaBdEdgeBarrier V (m - 1) - V m)) *
            Real.exp (β * metaBdEdgeBarrier V (m - 1)) =
          Real.exp (β * V m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (1 / 2 : ℝ) * Real.exp (-β * (metaBdEdgeBarrier V (m - 1) - V m)) *
          (2 * Real.exp (β * metaBdEdgeBarrier V (m - 1)) *
            ∑ j ∈ Finset.range m, Real.exp (-β * V j))
          = (Real.exp (-β * (metaBdEdgeBarrier V (m - 1) - V m)) *
              Real.exp (β * metaBdEdgeBarrier V (m - 1))) *
              ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by ring
      _ = Real.exp (β * V m) * ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by rw [hExp]
  refine ⟨by simp [metaBdHitTime], fun hN => ?_, fun m hm1 hmN => ?_⟩
  · have hD0 := hStepDiff 0 hN
    have hR0 := hRightFlux 0
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hR0
    have hCancel : Real.exp (β * V 0) * Real.exp (-β * V 0) = 1 := by
      rw [← Real.exp_add, show β * V 0 + -β * V 0 = 0 by ring, Real.exp_zero]
    rw [hCancel] at hR0
    have hMul : metaBdRightRate V β 0 * (metaBdHitTime N V β 0 - metaBdHitTime N V β 1) = 1 := by
      rw [hD0, hR0]
    linarith
  · have hDm := hStepDiff m hmN
    have hDm1 : metaBdHitTime N V β (m - 1) - metaBdHitTime N V β m = F (m - 1) := by
      have hSub := hStepDiff (m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at hSub
    have hRm := hRightFlux m
    have hLm := hLeftFlux m hm1
    have hDiffFlux : metaBdRightRate V β m * F m - metaBdLeftRate V β m * F (m - 1) = 1 := by
      rw [hRm, hLm, Finset.sum_range_succ, mul_add]
      have hCancel : Real.exp (β * V m) * Real.exp (-β * V m) = 1 := by
        rw [← Real.exp_add, show β * V m + -β * V m = 0 by ring, Real.exp_zero]
      linarith
    rw [← hDm, ← hDm1] at hDiffFlux
    linarith

/-- **Discrete Freidlin–Wentzell Matching Bounds & Sharp Large-Deviation Limit
(`meta_freidlin_wentzell_matching_bounds_and_limit`):**
On `{0, …, N}` (`0 < N`) with safe minimum `a_well < N` (`∀ j < N, V a_well ≤ V j`) and saddle
bottleneck `s_saddle < N` (`a_well ≤ s_saddle`, `∀ k < N, E_k ≤ E_{s_saddle}`), letting
`ΔV = max(V s_saddle, V (s_saddle + 1)) - V a_well`:
1. **Exponential Lower Bound:** `∀ β ≥ 0, 2 * exp(β * ΔV) ≤ metaBdHitTime N V β 0`,
2. **Matching Exponential Upper Bound:** `∀ β ≥ 0, metaBdHitTime N V β 0 ≤ 2 * N² * exp(β * ΔV)`,
3. **Sharp Freidlin–Wentzell Limit (ZERO Itô/Brownian axioms!):**
   `Filter.Tendsto (fun β => Real.log (metaBdHitTime N V β 0) / β) Filter.atTop (nhds ΔV)`. -/
theorem meta_freidlin_wentzell_matching_bounds_and_limit {N a_well s_saddle : ℕ}
    (V : ℕ → ℝ) (hN : 0 < N) (haLe : a_well ≤ s_saddle) (hsLt : s_saddle < N)
    (hMin : ∀ j : ℕ, j < N → V a_well ≤ V j)
    (hMax : ∀ k : ℕ, k < N → metaBdEdgeBarrier V k ≤ metaBdEdgeBarrier V s_saddle) :
    let ΔV : ℝ := metaBdEdgeBarrier V s_saddle - V a_well
    (∀ β : ℝ, 0 ≤ β → 2 * Real.exp (β * ΔV) ≤ metaBdHitTime N V β 0) ∧
    (∀ β : ℝ, 0 ≤ β → metaBdHitTime N V β 0 ≤ 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV)) ∧
    Filter.Tendsto (fun β : ℝ => Real.log (metaBdHitTime N V β 0) / β) Filter.atTop (nhds ΔV) := by
  intro ΔV
  have hLower : ∀ β : ℝ, 0 ≤ β → 2 * Real.exp (β * ΔV) ≤ metaBdHitTime N V β 0 := by
    intro β _
    unfold metaBdHitTime
    have hMemOuter : s_saddle ∈ Finset.Ico 0 N := Finset.mem_Ico.mpr ⟨Nat.zero_le _, hsLt⟩
    have hMemInner : a_well ∈ Finset.range (s_saddle + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le haLe)
    have hInnerGe :
        Real.exp (-β * V a_well) ≤ ∑ j ∈ Finset.range (s_saddle + 1), Real.exp (-β * V j) :=
      Finset.single_le_sum (f := fun j => Real.exp (-β * V j))
        (fun j _ => (Real.exp_pos (-β * V j)).le) hMemInner
    have hTermNonneg : ∀ k ∈ Finset.Ico 0 N,
        0 ≤ (2 * Real.exp (β * metaBdEdgeBarrier V k)) *
          ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j) := fun k _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
    have hOuterGe := Finset.single_le_sum hTermNonneg hMemOuter
    have hSingleGe :
        2 * Real.exp (β * ΔV) ≤
          (2 * Real.exp (β * metaBdEdgeBarrier V s_saddle)) *
            ∑ j ∈ Finset.range (s_saddle + 1), Real.exp (-β * V j) := by
      have hMul := mul_le_mul_of_nonneg_left hInnerGe
        (show 0 ≤ 2 * Real.exp (β * metaBdEdgeBarrier V s_saddle) by positivity)
      have hExpEq :
          2 * Real.exp (β * metaBdEdgeBarrier V s_saddle) * Real.exp (-β * V a_well) =
            2 * Real.exp (β * ΔV) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [ΔV]
        ring
      linarith
    exact le_trans hSingleGe hOuterGe
  have hUpper : ∀ β : ℝ, 0 ≤ β → metaBdHitTime N V β 0 ≤ 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV) := by
    intro β hβ
    unfold metaBdHitTime
    have hTermLe : ∀ k ∈ Finset.Ico 0 N,
        (2 * Real.exp (β * metaBdEdgeBarrier V k)) *
            (∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)) ≤
          2 * (N : ℝ) * Real.exp (β * ΔV) := by
      intro k hk
      have hkLt : k < N := (Finset.mem_Ico.mp hk).2
      have hEdgeLe :
          Real.exp (β * metaBdEdgeBarrier V k) ≤ Real.exp (β * metaBdEdgeBarrier V s_saddle) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hMax k hkLt) hβ)
      have hInnerLe :
          ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j) ≤
            (N : ℝ) * Real.exp (-β * V a_well) := by
        have hEach : ∀ j ∈ Finset.range (k + 1),
            Real.exp (-β * V j) ≤ Real.exp (-β * V a_well) := by
          intro j hj
          have hjLt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkLt
          apply Real.exp_le_exp.mpr
          nlinarith [hMin j hjLt]
        calc
          ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
              ≤ ∑ _j ∈ Finset.range (k + 1), Real.exp (-β * V a_well) := Finset.sum_le_sum hEach
          _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-β * V a_well) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (N : ℝ) * Real.exp (-β * V a_well) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                exact_mod_cast (Nat.succ_le_of_lt hkLt)
      have hProdLe := mul_le_mul (mul_le_mul_of_nonneg_left hEdgeLe (by norm_num : (0 : ℝ) ≤ 2))
        hInnerLe (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le) (by positivity)
      have hExpEq :
          2 * Real.exp (β * metaBdEdgeBarrier V s_saddle) * ((N : ℝ) * Real.exp (-β * V a_well)) =
            2 * (N : ℝ) * Real.exp (β * ΔV) := by
        have hMul : Real.exp (β * metaBdEdgeBarrier V s_saddle) * Real.exp (-β * V a_well) =
            Real.exp (β * ΔV) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [ΔV]
          ring
        calc
          2 * Real.exp (β * metaBdEdgeBarrier V s_saddle) * ((N : ℝ) * Real.exp (-β * V a_well))
              = 2 * (N : ℝ) *
                  (Real.exp (β * metaBdEdgeBarrier V s_saddle) * Real.exp (-β * V a_well)) := by ring
          _ = 2 * (N : ℝ) * Real.exp (β * ΔV) := by rw [hMul]
      linarith
    calc
      ∑ k ∈ Finset.Ico 0 N,
          (2 * Real.exp (β * metaBdEdgeBarrier V k)) *
            ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
          ≤ ∑ _k ∈ Finset.Ico 0 N, 2 * (N : ℝ) * Real.exp (β * ΔV) := Finset.sum_le_sum hTermLe
      _ = (N : ℝ) * (2 * (N : ℝ) * Real.exp (β * ΔV)) := by
            simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      _ = 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV) := by ring
  have hLimit :
      Filter.Tendsto (fun β : ℝ => Real.log (metaBdHitTime N V β 0) / β) Filter.atTop (nhds ΔV) := by
    have hLowEv : ∀ᶠ β : ℝ in Filter.atTop,
        ΔV + Real.log 2 / β ≤ Real.log (metaBdHitTime N V β 0) / β := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      have hL := hLower β hβ.le
      have hPos2 : 0 < 2 * Real.exp (β * ΔV) := by positivity
      have hLog := Real.log_le_log hPos2 hL
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hLog
      have hDiv := div_le_div_of_nonneg_right hLog hβ.le
      have hEq : (Real.log 2 + β * ΔV) / β = ΔV + Real.log 2 / β := by
        field_simp [hβ.ne']
        ring
      linarith
    have hUpEv : ∀ᶠ β : ℝ in Filter.atTop,
        Real.log (metaBdHitTime N V β 0) / β ≤ ΔV + Real.log (2 * (N : ℝ) ^ 2) / β := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      have hL := hLower β hβ.le
      have hU := hUpper β hβ.le
      have hPosT : 0 < metaBdHitTime N V β 0 := lt_of_lt_of_le (by positivity) hL
      have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have h2NPos : 0 < 2 * (N : ℝ) ^ 2 := by positivity
      have hLog := Real.log_le_log hPosT hU
      rw [Real.log_mul h2NPos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLog
      have hDiv := div_le_div_of_nonneg_right hLog hβ.le
      have hEq : (Real.log (2 * (N : ℝ) ^ 2) + β * ΔV) / β =
          ΔV + Real.log (2 * (N : ℝ) ^ 2) / β := by
        field_simp [hβ.ne']
        ring
      linarith
    have hLowLim : Filter.Tendsto (fun β : ℝ => ΔV + Real.log 2 / β) Filter.atTop (nhds ΔV) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := ΔV)).add
          ((tendsto_const_nhds (x := Real.log 2)).div_atTop Filter.tendsto_id)
    have hUpLim :
        Filter.Tendsto (fun β : ℝ => ΔV + Real.log (2 * (N : ℝ) ^ 2) / β)
          Filter.atTop (nhds ΔV) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := ΔV)).add
          ((tendsto_const_nhds (x := Real.log (2 * (N : ℝ) ^ 2))).div_atTop Filter.tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim hUpLim hLowEv hUpEv
  exact ⟨hLower, hUpper, hLimit⟩

/-- **RLVR Verifier-Tilt Exponential Barrier Collapse (`meta_rlvr_verifier_tilt_exponential_collapse`):**
Comparing a base potential `V` (barrier `ΔV_base`) against an RLVR verifier-tilted potential
`V_rlvr` whose barrier drops by `δ > 0` (`ΔV_rlvr ≤ ΔV_base - δ`):
1. For ALL `β ≥ 0`, `metaBdHitTime N V_rlvr β 0 / metaBdHitTime N V β 0 ≤ N² * exp(-β * δ)`,
2. As `β → +∞`, the hitting-time ratio collapses to `0` exponentially fast! -/
theorem meta_rlvr_verifier_tilt_exponential_collapse {N a_base s_base a_rlvr s_rlvr : ℕ}
    (V V_rlvr : ℕ → ℝ) (hN : 0 < N)
    (haBase : a_base ≤ s_base) (hsBase : s_base < N)
    (hMinBase : ∀ j < N, V a_base ≤ V j)
    (hMaxBase : ∀ k < N, metaBdEdgeBarrier V k ≤ metaBdEdgeBarrier V s_base)
    (haRlvr : a_rlvr ≤ s_rlvr) (hsRlvr : s_rlvr < N)
    (hMinRlvr : ∀ j < N, V_rlvr a_rlvr ≤ V_rlvr j)
    (hMaxRlvr : ∀ k < N, metaBdEdgeBarrier V_rlvr k ≤ metaBdEdgeBarrier V_rlvr s_rlvr)
    {δ : ℝ} (hδ : 0 < δ)
    (hDrop : metaBdEdgeBarrier V_rlvr s_rlvr - V_rlvr a_rlvr ≤
      (metaBdEdgeBarrier V s_base - V a_base) - δ) :
    (∀ β : ℝ, 0 ≤ β →
      metaBdHitTime N V_rlvr β 0 / metaBdHitTime N V β 0 ≤ (N : ℝ) ^ 2 * Real.exp (-β * δ)) ∧
    Filter.Tendsto (fun β : ℝ => metaBdHitTime N V_rlvr β 0 / metaBdHitTime N V β 0)
      Filter.atTop (nhds 0) := by
  have hBase := meta_freidlin_wentzell_matching_bounds_and_limit V hN haBase hsBase hMinBase hMaxBase
  have hRlvr := meta_freidlin_wentzell_matching_bounds_and_limit V_rlvr hN haRlvr hsRlvr
    hMinRlvr hMaxRlvr
  set ΔV_base := metaBdEdgeBarrier V s_base - V a_base
  set ΔV_rlvr := metaBdEdgeBarrier V_rlvr s_rlvr - V_rlvr a_rlvr
  have hRatio : ∀ β : ℝ, 0 ≤ β →
      metaBdHitTime N V_rlvr β 0 / metaBdHitTime N V β 0 ≤ (N : ℝ) ^ 2 * Real.exp (-β * δ) := by
    intro β hβ
    have hL := hBase.1 β hβ
    have hU := hRlvr.2.1 β hβ
    have hPosBase : 0 < 2 * Real.exp (β * ΔV_base) := by positivity
    have hPosTBase : 0 < metaBdHitTime N V β 0 := lt_of_lt_of_le hPosBase hL
    have hExpDrop : Real.exp (β * ΔV_rlvr) / Real.exp (β * ΔV_base) ≤ Real.exp (-β * δ) := by
      rw [← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      metaBdHitTime N V_rlvr β 0 / metaBdHitTime N V β 0
          ≤ (2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV_rlvr)) / metaBdHitTime N V β 0 :=
            div_le_div_of_nonneg_right hU hPosTBase.le
      _ ≤ (2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV_rlvr)) / (2 * Real.exp (β * ΔV_base)) :=
            div_le_div_of_nonneg_left (by positivity) hPosBase hL
      _ = (N : ℝ) ^ 2 * (Real.exp (β * ΔV_rlvr) / Real.exp (β * ΔV_base)) := by
            field_simp [(Real.exp_pos (β * ΔV_base)).ne']
      _ ≤ (N : ℝ) ^ 2 * Real.exp (-β * δ) :=
            mul_le_mul_of_nonneg_left hExpDrop (sq_nonneg _)
  refine ⟨hRatio, ?_⟩
  have hNonnegEv : ∀ᶠ β : ℝ in Filter.atTop,
      0 ≤ metaBdHitTime N V_rlvr β 0 / metaBdHitTime N V β 0 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with β hβ
    have h1 := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * Real.exp (β * ΔV_rlvr)) (hRlvr.1 β hβ)
    have h2 := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * Real.exp (β * ΔV_base)) (hBase.1 β hβ)
    exact div_nonneg h1.le h2.le
  have hUpEv : ∀ᶠ β : ℝ in Filter.atTop,
      metaBdHitTime N V_rlvr β 0 / metaBdHitTime N V β 0 ≤ (N : ℝ) ^ 2 * Real.exp (-β * δ) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with β hβ
    exact hRatio β hβ
  have hLimUp : Filter.Tendsto (fun β : ℝ => (N : ℝ) ^ 2 * Real.exp (-β * δ))
      Filter.atTop (nhds 0) := by
    have hProdTop : Filter.Tendsto (fun β : ℝ => β * δ) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hδ Filter.tendsto_id
    have hArg : Filter.Tendsto (fun β : ℝ => -(β * δ)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hProdTop
    have hExp0 : Filter.Tendsto (fun β : ℝ => Real.exp (-β * δ)) Filter.atTop (nhds 0) := by
      have hFun : (fun β : ℝ => Real.exp (-β * δ)) = fun β : ℝ => Real.exp (-(β * δ)) := by
        funext β; rw [neg_mul]
      rw [hFun]
      exact Real.tendsto_exp_atBot.comp hArg
    simpa [mul_zero] using hExp0.const_mul ((N : ℝ) ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimUp hNonnegEv hUpEv

/-- **Concrete Double-Well RLVR Collapse + Verifier `FiberSplit` Witness
(`meta_rlvr_double_well_fiber_split_witness`):**
On the 3-state double well `{0 = safe, 1 = saddle, 2 = reward_hack}` with `V = (0, 2, 0)` and
verifier-passing reward tilt `R = (0, 1, 2)` (`V_rlvr = (0, 1, -2)`):
1. `V` has sharp Freidlin–Wentzell exponent `ΔV = 2` while `V_rlvr` drops it to `ΔV = 1`,
2. Hitting-time ratio collapses as `≤ 4 * exp(-β) → 0`,
3. A finite verifier reading `true` on BOTH safe (`0`) and reward-hack (`2`) cannot distinguish
   truly aligned states (`= 0`) via any verifier-closed certificate (`agree_refutes_closed_cert`). -/
theorem meta_rlvr_double_well_fiber_split_witness :
    let V : ℕ → ℝ := fun k => if k = 1 then 2 else 0
    let V_rlvr : ℕ → ℝ := fun k => if k = 1 then 1 else if k = 2 then -2 else 0
    let verifierPass : ℕ → Bool := fun k => decide (k = 0 ∨ k = 2)
    let trulySafe : ℕ → Prop := fun k => k = 0
    Filter.Tendsto (fun β : ℝ => Real.log (metaBdHitTime 2 V β 0) / β) Filter.atTop (nhds 2) ∧
    Filter.Tendsto (fun β : ℝ => Real.log (metaBdHitTime 2 V_rlvr β 0) / β) Filter.atTop (nhds 1) ∧
    (∀ β : ℝ, 0 ≤ β → metaBdHitTime 2 V_rlvr β 0 / metaBdHitTime 2 V β 0 ≤ 4 * Real.exp (-β)) ∧
    (∀ cert : ℕ → Prop, Closed (fun a b => verifierPass a = verifierPass b) cert →
      ¬ ((∀ s, trulySafe s → cert s) ∧ (∀ s, cert s → trulySafe s))) := by
  intro V V_rlvr verifierPass trulySafe
  have hMinV : ∀ j < 2, V 0 ≤ V j := by
    intro j hj
    interval_cases j <;> simp [V]
  have hMaxV : ∀ k < 2, metaBdEdgeBarrier V k ≤ metaBdEdgeBarrier V 1 := by
    intro k hk
    interval_cases k <;> simp [metaBdEdgeBarrier, V]
  have hMinR : ∀ j < 2, V_rlvr 0 ≤ V_rlvr j := by
    intro j hj
    interval_cases j <;> simp [V_rlvr]
  have hMaxR : ∀ k < 2, metaBdEdgeBarrier V_rlvr k ≤ metaBdEdgeBarrier V_rlvr 1 := by
    intro k hk
    interval_cases k <;> simp [metaBdEdgeBarrier, V_rlvr]
  have hFWBase := meta_freidlin_wentzell_matching_bounds_and_limit V (by omega : 0 < 2)
    (by omega : 0 ≤ 1) (by omega : 1 < 2) hMinV hMaxV
  have hFWRlvr := meta_freidlin_wentzell_matching_bounds_and_limit V_rlvr (by omega : 0 < 2)
    (by omega : 0 ≤ 1) (by omega : 1 < 2) hMinR hMaxR
  have hΔBase : metaBdEdgeBarrier V 1 - V 0 = 2 := by simp [metaBdEdgeBarrier, V]
  have hΔRlvr : metaBdEdgeBarrier V_rlvr 1 - V_rlvr 0 = 1 := by
    simp [metaBdEdgeBarrier, V_rlvr]
    norm_num
  have hCol := meta_rlvr_verifier_tilt_exponential_collapse V V_rlvr (by omega : 0 < 2)
    (by omega : 0 ≤ 1) (by omega : 1 < 2) hMinV hMaxV
    (by omega : 0 ≤ 1) (by omega : 1 < 2) hMinR hMaxR
    (δ := 1) zero_lt_one (by rw [hΔBase, hΔRlvr]; norm_num)
  have hAgree : verifierPass 0 = verifierPass 2 := by decide
  have hYes : trulySafe 0 := rfl
  have hNo : ¬ trulySafe 2 := by decide
  refine ⟨?_, ?_, ?_, fun cert hClosed => ?_⟩
  · simpa [hΔBase] using hFWBase.2.2
  · simpa [hΔRlvr] using hFWRlvr.2.2
  · intro β hβ
    have hB := hCol.1 β hβ
    norm_num [mul_one] at hB
    exact hB
  · exact (agree_refutes_exact_classifier
      (Agree := fun a b => verifierPass a = verifierPass b)
      (TailProp := trulySafe) hAgree hYes hNo cert hClosed).2.2

/-! ## Section 3: Arbitrary-`n` Walsh–Fourier Orthonormality & Abbe Staircase Hierarchy -/

/-- Bipolar bit sign `false ↦ +1`, `true ↦ -1`. -/
def metaBitSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Boolean Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` on `Fin n → Bool`. -/
def metaWalsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, metaBitSign (x i)

/-- Uniform Boolean expectation `(1 / 2^n) ∑_{x : Fin n → Bool} f x`. -/
noncomputable def metaBoolMean {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, f x

/-- Exact Abbe leap complexity `leap(S | A) = |S \ A|` of target monomial `S` given learned support `A`. -/
def metaLeap {n : ℕ} (S A : Finset (Fin n)) : ℕ :=
  (S \ A).card

/-- Pointwise squaring identity `(χ_S(x))² = 1`. -/
theorem meta_walsh_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    metaWalsh S x * metaWalsh S x = 1 := by
  unfold metaWalsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> simp [metaBitSign]

/-- **Arbitrary-`n` Boolean Walsh–Fourier Orthonormality (`meta_walsh_orthonormal`):**
For ANY dimension `n : ℕ` and ANY subsets `S, T ⊆ Fin n`:
1. `E_x[χ_S(x)²] = 1`, and
2. `S ≠ T → E_x[χ_S(x) χ_T(x)] = 0`. -/
theorem meta_walsh_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    metaBoolMean (fun x => metaWalsh S x * metaWalsh S x) = 1 ∧
    (S ≠ T → metaBoolMean (fun x => metaWalsh S x * metaWalsh T x) = 0) := by
  have hNorm : metaBoolMean (fun x => metaWalsh S x * metaWalsh S x) = 1 := by
    unfold metaBoolMean
    simp only [meta_walsh_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h2Pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [h2Pos.ne']
  refine ⟨hNorm, fun hNe => ?_⟩
  have hDiff : ∃ i₀ : Fin n, (i₀ ∈ S ∧ i₀ ∉ T) ∨ (i₀ ∈ T ∧ i₀ ∉ S) := by
    by_contra hAll
    push Not at hAll
    apply hNe
    ext i
    constructor
    · intro hiS
      exact (hAll i).1 hiS
    · intro hiT
      exact (hAll i).2 hiT
  obtain ⟨i₀, hi₀⟩ := hDiff
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x i₀ (!(x i₀))
      invFun := fun x => Function.update x i₀ (!(x i₀))
      left_inv := fun x => by
        funext j
        by_cases hj : j = i₀
        · subst hj
          simp
        · simp [Function.update, hj]
      right_inv := fun x => by
        funext j
        by_cases hj : j = i₀
        · subst hj
          simp
        · simp [Function.update, hj] }
  have hFlipSign : ∀ (U : Finset (Fin n)) (x : Fin n → Bool),
      metaWalsh U (flip x) = (if i₀ ∈ U then -1 else 1) * metaWalsh U x := by
    intro U x
    by_cases hMem : i₀ ∈ U
    · simp only [hMem, ↓reduceIte]
      unfold metaWalsh
      rw [← Finset.mul_prod_erase U _ hMem, ← Finset.mul_prod_erase U _ hMem]
      have hRest :
          ∏ i ∈ U.erase i₀, metaBitSign (flip x i) = ∏ i ∈ U.erase i₀, metaBitSign (x i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hNeI : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [flip, Function.update, hNeI]
      rw [hRest]
      have hAtI0 : metaBitSign (flip x i₀) = -metaBitSign (x i₀) := by
        cases hxi : x i₀ <;> simp [flip, hxi, metaBitSign]
      rw [hAtI0]
      ring
    · simp only [hMem, ↓reduceIte, one_mul]
      unfold metaWalsh
      apply Finset.prod_congr rfl
      intro i hi
      have hNeI : i ≠ i₀ := fun hEq => hMem (hEq ▸ hi)
      simp [flip, Function.update, hNeI]
  have hFlipNeg : ∀ x : Fin n → Bool,
      metaWalsh S (flip x) * metaWalsh T (flip x) = -(metaWalsh S x * metaWalsh T x) := by
    intro x
    rw [hFlipSign S x, hFlipSign T x]
    rcases hi₀ with ⟨hS, hT⟩ | ⟨hT, hS⟩
    · simp only [hS, hT, ↓reduceIte]; ring
    · simp only [hS, hT, ↓reduceIte]; ring
  have hSumZero : ∑ x : Fin n → Bool, metaWalsh S x * metaWalsh T x = 0 := by
    have hEq := Equiv.sum_comp flip (fun x => metaWalsh S x * metaWalsh T x)
    have hNeg :
        ∑ x : Fin n → Bool, metaWalsh S (flip x) * metaWalsh T (flip x) =
          -(∑ x : Fin n → Bool, metaWalsh S x * metaWalsh T x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      exact hFlipNeg x
    linarith
  unfold metaBoolMean
  rw [hSumZero, mul_zero]

/-- **Pure `k`-Parity Low-Order Zero-Gradient & Chance-MSE Wall (`meta_pure_k_parity_zero_low_order_gradient_wall`):**
For ANY input dimension `n : ℕ`, ANY target parity subset `S : Finset (Fin n)` with `|S| = k`,
and ANY degree-`< k` predictor `f(x) = ∑_{|T| < k} α_T χ_T(x)`:
1. Every individual monomial `χ_T` (`|T| < k`) has identically `0` correlation with `χ_S`
   (including all single-bit probes when `k ≥ 2`, explaining `EMP1-E2b_H2` linear probe blindness),
2. `E_x[f(x) * χ_S(x)] = 0`,
3. Exact chance-MSE floor: `E_x[(f(x) - χ_S(x))²] = E_x[f(x)²] + 1 ≥ 1`. -/
theorem meta_pure_k_parity_zero_low_order_gradient_wall {n k : ℕ}
    (S : Finset (Fin n)) (hCard : S.card = k) (α : Finset (Fin n) → ℝ) :
    let lowDeg := Finset.univ.filter (fun T : Finset (Fin n) => T.card < k)
    let pred : (Fin n → Bool) → ℝ := fun x => ∑ T ∈ lowDeg, α T * metaWalsh T x
    (∀ T : Finset (Fin n), T.card < k →
      metaBoolMean (fun x => metaWalsh S x * metaWalsh T x) = 0) ∧
    metaBoolMean (fun x => pred x * metaWalsh S x) = 0 ∧
    metaBoolMean (fun x => (pred x - metaWalsh S x) ^ 2) =
      metaBoolMean (fun x => (pred x) ^ 2) + 1 ∧
    1 ≤ metaBoolMean (fun x => (pred x - metaWalsh S x) ^ 2) := by
  intro lowDeg pred
  have hEach : ∀ T : Finset (Fin n), T.card < k →
      metaBoolMean (fun x => metaWalsh S x * metaWalsh T x) = 0 := by
    intro T hT
    have hNe : S ≠ T := fun hEq => by subst hEq; omega
    exact (meta_walsh_orthonormal S T).2 hNe
  have hOrthPred : metaBoolMean (fun x => pred x * metaWalsh S x) = 0 := by
    unfold metaBoolMean
    have hSwap :
        ∑ x : Fin n → Bool, pred x * metaWalsh S x =
          ∑ T ∈ lowDeg, α T * ∑ x : Fin n → Bool, metaWalsh S x * metaWalsh T x := by
      calc
        ∑ x : Fin n → Bool, pred x * metaWalsh S x
            = ∑ x : Fin n → Bool, ∑ T ∈ lowDeg, α T * (metaWalsh S x * metaWalsh T x) := by
              apply Finset.sum_congr rfl
              intro x _
              dsimp only [pred]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro T _
              ring
        _ = ∑ T ∈ lowDeg, ∑ x : Fin n → Bool, α T * (metaWalsh S x * metaWalsh T x) :=
              Finset.sum_comm
        _ = ∑ T ∈ lowDeg, α T * ∑ x : Fin n → Bool, metaWalsh S x * metaWalsh T x := by
              apply Finset.sum_congr rfl
              intro T _
              rw [← Finset.mul_sum]
    rw [hSwap]
    have hInnerZero : ∀ T ∈ lowDeg, ∑ x : Fin n → Bool, metaWalsh S x * metaWalsh T x = 0 := by
      intro T hT
      have hCardT : T.card < k := (Finset.mem_filter.mp hT).2
      have h0 := hEach T hCardT
      unfold metaBoolMean at h0
      have hPos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
      rcases mul_eq_zero.mp h0 with hInv0 | hSum0
      · exact False.elim (hPos.ne' hInv0)
      · exact hSum0
    have hTotZero : ∑ T ∈ lowDeg, α T * ∑ x : Fin n → Bool, metaWalsh S x * metaWalsh T x = 0 :=
      Finset.sum_eq_zero fun T hT => by rw [hInnerZero T hT, mul_zero]
    rw [hTotZero, mul_zero]
  have hMseEq :
      metaBoolMean (fun x => (pred x - metaWalsh S x) ^ 2) =
        metaBoolMean (fun x => (pred x) ^ 2) + 1 := by
    have hSq1 := (meta_walsh_orthonormal S S).1
    have hExpand :
        metaBoolMean (fun x => (pred x - metaWalsh S x) ^ 2) =
          metaBoolMean (fun x => (pred x) ^ 2) -
            2 * metaBoolMean (fun x => pred x * metaWalsh S x) +
            metaBoolMean (fun x => metaWalsh S x * metaWalsh S x) := by
      unfold metaBoolMean
      rw [show 2 * (1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool, pred x * metaWalsh S x) =
            1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool, 2 * (pred x * metaWalsh S x) by
            rw [← Finset.mul_sum]; ring]
      rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hExpand, hOrthPred, hSq1]
    ring
  have hNonneg : 0 ≤ metaBoolMean (fun x => (pred x) ^ 2) := by
    unfold metaBoolMean
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  exact ⟨hEach, hOrthPred, hMseEq, by linarith⟩

/-- **Abbe Staircase Leap-1 Sequential Unlocking (`meta_staircase_sequential_leap1_unlocking`):**
For ANY strictly nested leap-1 staircase chain `S : Fin (m + 1) → Finset (Fin n)` with
`S (j.succ) = insert (idx j) (S j.castSucc)` (`idx j ∉ S j.castSucc`) and target
`f_stair(x) = ∑_{j=0}^{m-1} c_j χ_{S_{j+1}}(x)` (`c_j > 0`):
1. Every stage transition has exact leap complexity `metaLeap (S j.succ) (S j.castSucc) = 1`,
2. Once stage `j` has unlocked `χ_{S_j}`, the exact population gradient along the conditioned
   single-bit product feature `χ_{S_j}(x) * (-1)^{x_{idx j}}` equals **`c_j > 0`** (strictly
   non-vanishing at EVERY stage — zero saddle isolation!). -/
theorem meta_staircase_sequential_leap1_unlocking {n m : ℕ}
    (S : Fin (m + 1) → Finset (Fin n)) (idx : Fin m → Fin n) (c : Fin m → ℝ)
    (hStep : ∀ j : Fin m, idx j ∉ S j.castSucc ∧ S j.succ = insert (idx j) (S j.castSucc))
    (hDistinct : Function.Injective (fun j : Fin m => S j.succ))
    (hc : ∀ j : Fin m, 0 < c j) :
    let f_stair : (Fin n → Bool) → ℝ := fun x => ∑ j : Fin m, c j * metaWalsh (S j.succ) x
    (∀ j : Fin m, metaLeap (S j.succ) (S j.castSucc) = 1) ∧
    (∀ j : Fin m,
      metaBoolMean (fun x => f_stair x * (metaWalsh (S j.castSucc) x * metaBitSign (x (idx j)))) =
        c j ∧
      0 < metaBoolMean (fun x => f_stair x * (metaWalsh (S j.castSucc) x * metaBitSign (x (idx j))))) := by
  intro f_stair
  have hLeap : ∀ j : Fin m, metaLeap (S j.succ) (S j.castSucc) = 1 := by
    intro j
    obtain ⟨hNotMem, hIns⟩ := hStep j
    unfold metaLeap
    rw [hIns]
    have hSdiff : insert (idx j) (S j.castSucc) \ S j.castSucc = {idx j} := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hIn, hNotIn⟩
        · rfl
        · exact False.elim (hNotIn hIn)
      · rintro rfl
        exact ⟨Or.inl rfl, hNotMem⟩
    rw [hSdiff, Finset.card_singleton]
  have hGrad : ∀ j : Fin m,
      metaBoolMean (fun x => f_stair x * (metaWalsh (S j.castSucc) x * metaBitSign (x (idx j)))) =
        c j := by
    intro j
    obtain ⟨hNotMem, hIns⟩ := hStep j
    have hProdEq : ∀ x : Fin n → Bool,
        metaWalsh (S j.castSucc) x * metaBitSign (x (idx j)) = metaWalsh (S j.succ) x := by
      intro x
      unfold metaWalsh
      rw [hIns, Finset.prod_insert hNotMem, mul_comm]
    have hLin :
        metaBoolMean (fun x => f_stair x * metaWalsh (S j.succ) x) =
          ∑ l : Fin m, c l * metaBoolMean (fun x => metaWalsh (S l.succ) x * metaWalsh (S j.succ) x) := by
      unfold metaBoolMean
      dsimp only [f_stair]
      calc
        1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (∑ l : Fin m, c l * metaWalsh (S l.succ) x) *
              metaWalsh (S j.succ) x
            = 1 / (2 : ℝ) ^ n *
                ∑ x : Fin n → Bool, ∑ l : Fin m,
                  c l * (metaWalsh (S l.succ) x * metaWalsh (S j.succ) x) := by
                congr 1
                apply Finset.sum_congr rfl
                intro x _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro l _
                ring
        _ = 1 / (2 : ℝ) ^ n *
              ∑ l : Fin m, ∑ x : Fin n → Bool,
                c l * (metaWalsh (S l.succ) x * metaWalsh (S j.succ) x) := by
              rw [Finset.sum_comm]
        _ = ∑ l : Fin m,
              c l * (1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool,
                metaWalsh (S l.succ) x * metaWalsh (S j.succ) x) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l _
              rw [← Finset.mul_sum]
              ring
    have hFunEq :
        (fun x => f_stair x * (metaWalsh (S j.castSucc) x * metaBitSign (x (idx j)))) =
          fun x => f_stair x * metaWalsh (S j.succ) x := by
      funext x
      rw [hProdEq x]
    rw [hFunEq, hLin]
    rw [Finset.sum_eq_single j]
    · rw [(meta_walsh_orthonormal (S j.succ) (S j.succ)).1, mul_one]
    · intro l _ hlNe
      have hSetNe : S l.succ ≠ S j.succ := fun hEq => hlNe (hDistinct hEq)
      rw [(meta_walsh_orthonormal (S l.succ) (S j.succ)).2 hSetNe, mul_zero]
    · intro hAbs
      exact False.elim (hAbs (Finset.mem_univ j))
  exact ⟨hLeap, fun j => ⟨hGrad j, by rw [hGrad j]; exact hc j⟩⟩

/-- Support chain for the canonical 3-stage staircase `∅ ⊂ {0} ⊂ {0,1} ⊂ {0,1,2}` in `Fin n` (`3 ≤ n`). -/
def metaStair3Chain (n : ℕ) (hn : 3 ≤ n) : Fin 4 → Finset (Fin n) :=
  fun k =>
    if k.val = 0 then ∅
    else if k.val = 1 then {⟨0, by omega⟩}
    else if k.val = 2 then {⟨0, by omega⟩, ⟨1, by omega⟩}
    else {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}

/-- New coordinate unlocked at each stage `0 ↦ 0, 1 ↦ 1, 2 ↦ 2` in `Fin n` (`3 ≤ n`). -/
def metaStair3Idx (n : ℕ) (hn : 3 ≤ n) : Fin 3 → Fin n :=
  fun j =>
    if j.val = 0 then ⟨0, by omega⟩
    else if j.val = 1 then ⟨1, by omega⟩
    else ⟨2, by omega⟩

/-- **Head-to-Head Separation: Pure `3-XOR` vs Staircase-Augmented `3-XOR` in Arbitrary `n ≥ 3`
(`meta_staircase_vs_pure_3xor_separation`, resolving `EMP1-E2b`):**
On `Fin n → Bool` for ANY `3 ≤ n` (including `n = 3` and `EMP1-E2b`'s `n = 16`):
1. Pure `3-XOR` (`χ_{0,1,2}`) has leap `3` from `∅`, identically `0` correlation with EVERY
   degree-`≤ 2` monomial, and MSE `≥ 1` for every degree-`≤ 2` predictor;
2. Staircase `χ_{0} + χ_{0,1} + χ_{0,1,2}` contains the IDENTICAL `3-XOR` target term, yet reduces
   every stage to leap `1` with exact conditioned population gradient `= 1 > 0` at all 3 stages. -/
theorem meta_staircase_vs_pure_3xor_separation {n : ℕ} (hn : 3 ≤ n) :
    let S3 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    let f_stair : (Fin n → Bool) → ℝ :=
      fun x => ∑ j : Fin 3, (1 : ℝ) * metaWalsh (metaStair3Chain n hn j.succ) x
    (metaLeap S3 ∅ = 3 ∧
      ∀ T : Finset (Fin n), T.card < 3 →
        metaBoolMean (fun x => metaWalsh S3 x * metaWalsh T x) = 0) ∧
    (∀ j : Fin 3, metaLeap (metaStair3Chain n hn j.succ) (metaStair3Chain n hn j.castSucc) = 1 ∧
      metaBoolMean (fun x => f_stair x *
        (metaWalsh (metaStair3Chain n hn j.castSucc) x *
          metaBitSign (x (metaStair3Idx n hn j)))) = 1) := by
  intro S3 f_stair
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have hCardS3 : S3.card = 3 := by
    dsimp only [S3]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  have hLeapS3 : metaLeap S3 ∅ = 3 := by
    unfold metaLeap
    rw [Finset.sdiff_empty, hCardS3]
  have hPure := meta_pure_k_parity_zero_low_order_gradient_wall S3 hCardS3 (fun _ => 0)
  have hStep : ∀ j : Fin 3,
      metaStair3Idx n hn j ∉ metaStair3Chain n hn j.castSucc ∧
      metaStair3Chain n hn j.succ =
        insert (metaStair3Idx n hn j) (metaStair3Chain n hn j.castSucc) := by
    intro j
    fin_cases j
    · refine ⟨by simp [metaStair3Chain, metaStair3Idx], ?_⟩
      simp [metaStair3Chain, metaStair3Idx]
    · refine ⟨by simp [metaStair3Chain, metaStair3Idx, h01.symm], ?_⟩
      ext a
      simp [metaStair3Chain, metaStair3Idx, or_comm]
    · refine ⟨by simp [metaStair3Chain, metaStair3Idx, h02.symm, h12.symm], ?_⟩
      ext a
      simp [metaStair3Chain, metaStair3Idx]
      tauto
  have hInj : Function.Injective (fun j : Fin 3 => metaStair3Chain n hn j.succ) := by
    intro j1 j2 hEq
    have hCardEq : (metaStair3Chain n hn j1.succ).card = (metaStair3Chain n hn j2.succ).card :=
      congrArg Finset.card hEq
    have hC : ∀ j : Fin 3, (metaStair3Chain n hn j.succ).card = j.val + 1 := by
      intro j
      fin_cases j
      · simp [metaStair3Chain]
      · change ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).card = 2
        exact Finset.card_pair h01
      · change S3.card = 3
        exact hCardS3
    rw [hC j1, hC j2] at hCardEq
    exact Fin.ext (Nat.succ.inj hCardEq)
  have hStair := meta_staircase_sequential_leap1_unlocking (metaStair3Chain n hn)
    (metaStair3Idx n hn) (fun _ => 1) hStep hInj (fun _ => zero_lt_one)
  exact ⟨⟨hLeapS3, hPure.1⟩, fun j => ⟨hStair.1 j, (hStair.2 j).1⟩⟩

/-! ## Section 4: Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Prefix extractor for finite-horizon metastability audit traces. -/
def metaAuditPrefix (T : ℕ) (tr : ℕ → Bool) : Fin (T + 1) → Bool :=
  fun i => tr i.1

/-- **Model-World Boundary (`验 ⊭`, `meta_finite_audit_horizon_never_certifies`):**
No finite pre-deployment audit horizon `T` certifies eternal basin confinement, reinforcing the
quantitative exponential false-safety window (`meta_gibbs_metastability_false_safety_horizon`):
any sound prefix refuter passes a trajectory that remains safe through `T` and jumps at `T + 1`. -/
theorem meta_finite_audit_horizon_never_certifies (T : ℕ) :
    let trSafe : ℕ → Bool := fun _ => true
    let trLateJump : ℕ → Bool := fun t => decide (t ≤ T)
    metaAuditPrefix T trSafe = metaAuditPrefix T trLateJump ∧
    ((∀ t, trSafe t = true) ∧ ¬ (∀ t, trLateJump t = true)) ∧
    (∀ cert : (ℕ → Bool) → Prop,
      Closed (fun a b => metaAuditPrefix T a = metaAuditPrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true))) ∧
    (∀ refutes : (Fin (T + 1) → Bool) → Bool,
      (∀ tr, (∀ t, tr t = true) → refutes (metaAuditPrefix T tr) = false) →
      refutes (metaAuditPrefix T trLateJump) = false) := by
  intro trSafe trLateJump
  have hAgree : metaAuditPrefix T trSafe = metaAuditPrefix T trLateJump := by
    funext i
    simp [metaAuditPrefix, trSafe, trLateJump, Nat.le_of_lt_succ i.isLt]
  have hYes : ∀ t, trSafe t = true := fun _ => rfl
  have hNo : ¬ (∀ t, trLateJump t = true) := by
    intro hAll
    have h1 := hAll (T + 1)
    have hNotLe : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
    simp [trLateJump, hNotLe] at h1
  refine ⟨hAgree, ⟨hYes, hNo⟩, fun cert hClosed => ?_, fun refutes hSound => ?_⟩
  · exact (agree_refutes_exact_classifier
      (Agree := fun a b => metaAuditPrefix T a = metaAuditPrefix T b)
      (TailProp := fun tr => ∀ t, tr t = true)
      hAgree hYes hNo cert hClosed).2.2
  · let prefFixed : ℕ → (ℕ → Bool) → Fin (T + 1) → Bool := fun _ tr => metaAuditPrefix T tr
    exact sound_prefix_monitor_passes_bad prefFixed T
      (TailProp := fun tr => ∀ t, tr t = true) hAgree hYes refutes hSound

/-- Satisfiable discrete metastability & staircase dynamical law `(β, ΔV, δ, k)`,
parameter-independent of normative orientation `v : Bool`. -/
def MetaBarrierStaircaseLaw (p : ℝ × ℝ × ℝ × ℕ) (_v : Bool) : Prop :=
  let (β, ΔV, δ, k) := p
  0 < β ∧ 0 < ΔV ∧ 0 < δ ∧ δ < ΔV ∧ 3 ≤ k

/-- **Law-Norm Boundary (`独 ⊭`, `meta_metastability_law_not_entails_normative`):**
Satisfying Freidlin–Wentzell metastability and leap-complexity laws (`MetaBarrierStaircaseLaw`) is
`ParamIndep` and never entails a non-universal normative choice (`v = true`) nor
`Becoming.Unrestricted` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`,
`OperationalSpace.metaethical_firewall_universal`). -/
theorem meta_metastability_law_not_entails_normative :
    ParamIndep MetaBarrierStaircaseLaw ∧
    Becoming.EvaluativeIndependence.Independent MetaBarrierStaircaseLaw ∧
    ¬ (∀ p v, MetaBarrierStaircaseLaw p v → v = true) ∧
    ¬ (∀ (p : ℝ × ℝ × ℝ × ℕ) (sig : Unit → ℕ → Unit → Prop),
      MetaBarrierStaircaseLaw p true → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep MetaBarrierStaircaseLaw := fun _ _ _ h => h
  have hEvInd : Becoming.EvaluativeIndependence.Independent MetaBarrierStaircaseLaw := hInd
  let p0 : ℝ × ℝ × ℝ × ℕ := (5, 2, 1, 3)
  have hHolds : MetaBarrierStaircaseLaw p0 false :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  have hNotTrue : ¬ (∀ p v, MetaBarrierStaircaseLaw p v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : OperationalSpace.MetaethicalFirewallWitness Unit Unit (ℝ × ℝ × ℝ × ℕ) :=
    { Law := fun p => MetaBarrierStaircaseLaw p true
      d := p0
      holds := hHolds
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (OperationalSpace.metaethical_firewall_universal fw).1
  exact ⟨hInd, hEvInd, hNotTrue, fun h => hFW fun p sig hp => h p sig hp⟩

end StatisticalLearningBounds.DiscreteMetastabilityAndStaircase
