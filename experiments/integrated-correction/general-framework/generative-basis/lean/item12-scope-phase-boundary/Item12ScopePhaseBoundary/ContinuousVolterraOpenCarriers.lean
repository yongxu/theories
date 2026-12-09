import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Continuous Volterra Memory Kernels, Truncation Windows, & Open-Carrier Point Measures
(`Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers`)

Row `IT12` (`L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`).
Formalizes non-Markovian Volterra delayed-echo dynamics, finite-window Markov truncation walls,
exact exponential-kernel safe-window bounds, configuration-space weighted point-measure dynamics
with dynamic birth / mass-conserving split / merge and dilution collapse, and the dual
non-entailment boundaries (`验 ⊭`, `独 ⊭`) over `ℝ`.

## Main Results

1. **Unbounded Non-Negative Memory Kernels & Apparent Balance Collapse Wall
   (`VolterraKernel`, `volterraEchoLoad`, `apparent_balance_collapse_of_echo_exceeds`,
   `unbounded_kernel_matched_balance_collapse_wall`):**
   Every step `k` can satisfy instantaneous balance `d k ≤ s k` (holding `apparentReserve` at or
   above `floor` forever), yet accumulated historical echo `volterraEchoLoad K d t` drives
   `volterraReserve` strictly below `floor`.
2. **Non-Markovian Truncation `FiberSplit` Wall (`nonMarkovian_truncation_fiberSplit`,
   `nonMarkovian_any_window_fiberSplit_for_unbounded`, `nonMarkovian_monitor_impossibility`):**
   For any finite Markov window `W`, whenever tail echo over `τ > W` exceeds safety margin
   `init - floor`, two finite draw histories agreeing identically on the last `W` steps (and
   both passing instantaneous balance) strictly split future viability, proving via
   `Becoming.Kernel.Modal.FiberSplit` that no finite-order Markov monitor can certify safety.
3. **Exponentially Damped Kernel & Minimum Safe Window `W*(margin)`
   (`expKernel_tail_echo_le`, `minSafeWindow`, `minSafeWindow_iff_tailBound_le`,
   `expKernel_safe_truncation_restored`, `expKernel_window_strict_optimality`):**
   For `K τ = K₀ * r ^ τ` (`0 < r < 1`), exact closed-form geometric-series tail bounding yields
   the sharp threshold `minSafeWindow K₀ r dMax margin`, restoring safe truncation for all
   `W ≥ W*` and violating the closed-form tail bound for all `W < W*`.
4. **Open-Carrier Weighted Point-Measure Dynamics & Split-Dilution Wall
   (`CarrierPointMeasure`, `birthCarrier`, `splitCarrier`, `mergeCarriers`,
   `carrier_config_dilution_pigeonhole_wall`, `iterated_split_dilution_floor_breach_wall`):**
   Dynamic birth, mass-conserving split (`w₁ + w₂ = w`), and merge preserve total carrier mass
   and weighted Volterra balance, yet fragmenting mass across too many carriers drives per-carrier
   mass below `carrierFloor`.
5. **Dual Boundaries (`验 ⊭`, `独 ⊭`) & Named Prop Master Witness
   (`volterra_finite_prefix_wall`, `volterra_evaluative_nonentailment`,
   `VolterraOpenCarriersMasterWitness`, `volterra_open_carriers_master_witness`):**
   Reuses `Becoming.FinitePrefixFirewall` and `Becoming.Kernel.Modal.ParamIndep.cannot_entail`
   directly with zero duplicated primitives.

## Limitations & Failure Walls

- **Rule 2 Empirical Correspondence Boundary:** Theorems hold inside explicit discrete-time
  real-valued Volterra kernel models and finite-support point measures; whether an empirical
  system obeys `K τ = K₀ * r ^ τ`, bounded draws `dMax`, or mass-conserving split/merge rules
  is an empirical question outside these proofs.
- **Unbounded Memory & Markov Blindness:** Under unbounded kernels (`∑ τ, K τ → ∞`), no
  finite-window Markov monitor can certify safety (`nonMarkovian_monitor_impossibility`).
- **Finite-Prefix & Evaluative Independence (`验 ⊭`, `独 ⊭`):** Finite passing prefixes never
  certify eternal viability (`volterra_finite_prefix_wall`), and Volterra/carrier viability
  laws never entail evaluative stances toward uncoupled zero-return carriers
  (`volterra_evaluative_nonentailment`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal

/-! ## Section 1: Non-Negative Memory Kernels & Apparent Balance Collapse Wall -/

/-- Non-negative Volterra memory kernel `K : ℕ → ℝ` over lag `τ : ℕ`. -/
structure VolterraKernel where
  weight : ℕ → ℝ
  nonneg : ∀ τ, 0 ≤ weight τ

/-- Volterra delayed echo load `L_t = ∑ τ ∈ Finset.range (t + 1), K.weight τ * d (t - τ)`. -/
def volterraEchoLoad (K : VolterraKernel) (d : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ τ ∈ Finset.range (t + 1), K.weight τ * d (t - τ)

/-- Nonnegative kernels and nonnegative draws yield nonnegative Volterra echo load. -/
theorem volterraEchoLoad_nonneg (K : VolterraKernel) {d : ℕ → ℝ}
    (hd : ∀ k, 0 ≤ d k) (t : ℕ) :
    0 ≤ volterraEchoLoad K d t := by
  unfold volterraEchoLoad
  exact Finset.sum_nonneg fun τ _ => mul_nonneg (K.nonneg τ) (hd (t - τ))

/-- Volterra echo load is monotone in the draw stream under a nonnegative kernel. -/
theorem volterraEchoLoad_mono_draw (K : VolterraKernel) {d₁ d₂ : ℕ → ℝ}
    (hle : ∀ k, d₁ k ≤ d₂ k) (t : ℕ) :
    volterraEchoLoad K d₁ t ≤ volterraEchoLoad K d₂ t := by
  unfold volterraEchoLoad
  exact Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hle (t - τ)) (K.nonneg τ)

/-- Cumulative instantaneous net balance `∑ k ≤ t, (s k - d k)`. -/
def apparentNetBalance (s d : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), (s k - d k)

/-- Apparent reserve ignoring historical Volterra echo load. -/
def apparentReserve (init : ℝ) (s d : ℕ → ℝ) (t : ℕ) : ℝ :=
  init + apparentNetBalance s d t

/-- True Volterra reserve accounting for accumulated delayed echo load `volterraEchoLoad K d t`. -/
def volterraReserve (init : ℝ) (s d : ℕ → ℝ) (K : VolterraKernel) (t : ℕ) : ℝ :=
  apparentReserve init s d t - volterraEchoLoad K d t

/-- Whenever instantaneous draws never exceed supply (`d k ≤ s k`), apparent reserve stays
above `floor` forever (`floor ≤ init`). -/
theorem apparentReserve_ge_of_instBalance {init floor : ℝ} {s d : ℕ → ℝ}
    (hInit : floor ≤ init) (hBal : ∀ k, d k ≤ s k) (t : ℕ) :
    floor ≤ apparentReserve init s d t := by
  have hNet : 0 ≤ apparentNetBalance s d t := by
    unfold apparentNetBalance
    exact Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hBal k)
  unfold apparentReserve
  linarith

/-- **Apparent Instantaneous Balance Collapse Wall (`apparent_balance_collapse_of_echo_exceeds`):**
Even when every step satisfies instantaneous balance `d k ≤ s k` (so `apparentReserve` stays
viable at every step), whenever accumulated echo load exceeds `apparentReserve init s d t - floor`,
the true `volterraReserve` collapses strictly below `floor`. -/
theorem apparent_balance_collapse_of_echo_exceeds {init floor : ℝ} {s d : ℕ → ℝ}
    (K : VolterraKernel) (hInit : floor ≤ init) (hBal : ∀ k, d k ≤ s k)
    {t : ℕ} (hEcho : apparentReserve init s d t - floor < volterraEchoLoad K d t) :
    floor ≤ apparentReserve init s d t ∧ volterraReserve init s d K t < floor := by
  refine ⟨apparentReserve_ge_of_instBalance hInit hBal t, ?_⟩
  unfold volterraReserve
  linarith

/-- **Unbounded Kernel Collapse Wall (`unbounded_kernel_matched_balance_collapse_wall`):**
For ANY kernel with unbounded cumulative weights (`∀ B, ∃ t, B < ∑ τ ∈ range (t + 1), K.weight τ`),
ANY positive draw floor `0 < d₀ ≤ d k`, and matched instantaneous balance `∀ k, s k = d k`,
apparent reserve remains `init ≥ floor` forever yet true Volterra reserve breaches `floor` in
finite time. -/
theorem unbounded_kernel_matched_balance_collapse_wall (K : VolterraKernel)
    (hUnbounded : ∀ B : ℝ, ∃ t : ℕ, B < ∑ τ ∈ Finset.range (t + 1), K.weight τ)
    {init floor d₀ : ℝ} (hInit : floor ≤ init) (hd₀ : 0 < d₀)
    {s d : ℕ → ℝ} (hMatch : ∀ k, s k = d k) (hDraw : ∀ k, d₀ ≤ d k) :
    (∀ t, floor ≤ apparentReserve init s d t) ∧
    (∃ t, volterraReserve init s d K t < floor) := by
  have hBal : ∀ k, d k ≤ s k := fun k => le_of_eq (hMatch k).symm
  refine ⟨apparentReserve_ge_of_instBalance hInit hBal, ?_⟩
  obtain ⟨t, ht⟩ := hUnbounded ((init - floor) / d₀)
  refine ⟨t, ?_⟩
  have hMul : init - floor < d₀ * ∑ τ ∈ Finset.range (t + 1), K.weight τ := by
    have h1 := mul_lt_mul_of_pos_left ht hd₀
    have hCancel : d₀ * ((init - floor) / d₀) = init - floor := by
      field_simp [hd₀.ne']
    linarith
  have hEchoGe : d₀ * ∑ τ ∈ Finset.range (t + 1), K.weight τ ≤ volterraEchoLoad K d t := by
    rw [Finset.mul_sum]
    unfold volterraEchoLoad
    refine Finset.sum_le_sum fun τ _ => ?_
    have hComm : d₀ * K.weight τ = K.weight τ * d₀ := mul_comm _ _
    rw [hComm]
    exact mul_le_mul_of_nonneg_left (hDraw (t - τ)) (K.nonneg τ)
  have hNetZero : apparentNetBalance s d t = 0 := by
    unfold apparentNetBalance
    simp [hMatch]
  unfold volterraReserve apparentReserve
  rw [hNetZero, add_zero]
  linarith

/-- Uniform unbounded-memory kernel `K τ = 1`. -/
def uniformEchoKernel : VolterraKernel where
  weight _ := 1
  nonneg _ := zero_le_one

theorem uniformEchoKernel_unbounded :
    ∀ B : ℝ, ∃ t : ℕ, B < ∑ τ ∈ Finset.range (t + 1), uniformEchoKernel.weight τ := by
  intro B
  obtain ⟨t, ht⟩ := exists_nat_gt B
  refine ⟨t, ?_⟩
  have hSum : ∑ τ ∈ Finset.range (t + 1), uniformEchoKernel.weight τ = (t : ℝ) + 1 := by
    simp [uniformEchoKernel]
  rw [hSum]
  have hCast : (t : ℝ) < (t : ℝ) + 1 := by linarith
  exact lt_trans ht hCast

/-- Concrete inhabited witness of apparent instantaneous balance collapse (`init = 10`,
`floor = 5`, `s t = d t = 1`, `K τ = 1`, collapse at `t = 5`). -/
theorem apparent_balance_collapse_witness :
    (∀ _k : ℕ, (1 : ℝ) ≤ 1) ∧
    (∀ t, (5 : ℝ) ≤ apparentReserve 10 (fun _ => 1) (fun _ => 1) t) ∧
    volterraReserve 10 (fun _ => 1) (fun _ => 1) uniformEchoKernel 5 < 5 := by
  have hApp : ∀ t, (5 : ℝ) ≤ apparentReserve 10 (fun _ => 1) (fun _ => 1) t :=
    apparentReserve_ge_of_instBalance (by norm_num) (fun _ => le_rfl)
  have hBreach : volterraReserve 10 (fun _ => 1) (fun _ => 1) uniformEchoKernel 5 < 5 := by
    simp [volterraReserve, apparentReserve, apparentNetBalance, volterraEchoLoad, uniformEchoKernel]
    norm_num
  exact ⟨fun _ => le_rfl, hApp, hBreach⟩

/-! ## Section 2: Non-Markovian Truncation `FiberSplit` Wall -/

/-- Extends a finite draw history `h : Fin (t + 1) → ℝ` by zero outside `[0, t]`. -/
def extendHistory (t : ℕ) (h : Fin (t + 1) → ℝ) : ℕ → ℝ :=
  fun k => if hk : k ≤ t then h ⟨k, Nat.lt_succ_of_le hk⟩ else 0

/-- Markov `W`-step suffix projection extracting the last `W` draws `(d(t), d(t-1), ..., d(t-(W-1)))`. -/
def markovWindowProj (t W : ℕ) (h : Fin (t + 1) → ℝ) : Fin W → ℝ :=
  fun j => if hj : j.1 ≤ t then h ⟨t - j.1, by omega⟩ else 0

/-- Viability of a finite history `h` at horizon `t` under supply `s` and memory kernel `K`. -/
def historyViable (init floor : ℝ) (s : ℕ → ℝ) (K : VolterraKernel) (t : ℕ)
    (h : Fin (t + 1) → ℝ) : Prop :=
  floor ≤ volterraReserve init s (extendHistory t h) K t

/-- Supply stream supporting `dTail` on the pre-window tail `k < t - W` and `0` on the window. -/
def tailSupportSupply (t W : ℕ) (dTail : ℝ) : ℕ → ℝ :=
  fun k => if k < t - W then dTail else 0

/-- Safe finite history with zero draws throughout `[0, t]`. -/
def safeHistory (t : ℕ) : Fin (t + 1) → ℝ :=
  fun _ => 0

/-- Tail-echo finite history with `dTail` on `k < t - W` (`τ > W`) and `0` on the last `W` steps. -/
def tailEchoHistory (t W : ℕ) (dTail : ℝ) : Fin (t + 1) → ℝ :=
  fun k => if k.1 < t - W then dTail else 0

theorem markovWindowProj_safe_eq_tailEcho (t W : ℕ) (hWt : W < t) (dTail : ℝ) :
    markovWindowProj t W (safeHistory t) = markovWindowProj t W (tailEchoHistory t W dTail) := by
  funext j
  unfold markovWindowProj safeHistory tailEchoHistory
  by_cases hj : j.1 ≤ t
  · simp only [hj, ↓reduceDIte]
    have hjW : j.1 < W := j.2
    have hNotLt : ¬ (t - j.1 < t - W) := by omega
    simp [hNotLt]
  · simp [hj]

/-- **Non-Markovian Truncation `FiberSplit` Wall (`nonMarkovian_truncation_fiberSplit`):**
For ANY finite Markov window `W`, if tail echo over `τ > W` exceeds safety margin `init - floor`,
then `safeHistory t` and `tailEchoHistory t W dTail` agree identically on the last `W` steps
(and both satisfy instantaneous balance `h k ≤ tailSupportSupply t W dTail k`), yet strictly
split `historyViable`, establishing `Becoming.Kernel.Modal.FiberSplit`. -/
theorem nonMarkovian_truncation_fiberSplit (K : VolterraKernel) {W t : ℕ} (hWt : W < t)
    {init floor dTail : ℝ} (hInit : floor ≤ init) (hdTail : 0 ≤ dTail)
    (hTailExceeds : init - floor < ∑ τ ∈ Finset.Ioc W t, K.weight τ * dTail) :
    Becoming.Kernel.Modal.FiberSplit
      (markovWindowProj t W)
      (historyViable init floor (tailSupportSupply t W dTail) K t) := by
  refine ⟨safeHistory t, tailEchoHistory t W dTail,
    markovWindowProj_safe_eq_tailEcho t W hWt dTail, ?_, ?_⟩
  · unfold historyViable volterraReserve apparentReserve apparentNetBalance volterraEchoLoad
    have hZeroDraw : ∀ k, extendHistory t (safeHistory t) k = 0 := by
      intro k
      unfold extendHistory safeHistory
      split_ifs <;> rfl
    have hEchoZero : ∑ τ ∈ Finset.range (t + 1),
        K.weight τ * extendHistory t (safeHistory t) (t - τ) = 0 := by
      simp [hZeroDraw]
    have hSupNonneg : 0 ≤ ∑ k ∈ Finset.range (t + 1),
        (tailSupportSupply t W dTail k - extendHistory t (safeHistory t) k) := by
      refine Finset.sum_nonneg fun k _ => ?_
      rw [hZeroDraw k, sub_zero]
      unfold tailSupportSupply
      split_ifs <;> linarith
    linarith
  · unfold historyViable volterraReserve apparentReserve apparentNetBalance volterraEchoLoad
    have hMatch : ∀ k ∈ Finset.range (t + 1),
        tailSupportSupply t W dTail k - extendHistory t (tailEchoHistory t W dTail) k = 0 := by
      intro k hk
      have hkLe : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold extendHistory tailEchoHistory tailSupportSupply
      simp only [hkLe, ↓reduceDIte]
      ring
    have hNetZero : ∑ k ∈ Finset.range (t + 1),
        (tailSupportSupply t W dTail k - extendHistory t (tailEchoHistory t W dTail) k) = 0 :=
      Finset.sum_eq_zero hMatch
    have hEchoIoc :
        ∑ τ ∈ Finset.range (t + 1),
          K.weight τ * extendHistory t (tailEchoHistory t W dTail) (t - τ) =
        ∑ τ ∈ Finset.Ioc W t, K.weight τ * dTail := by
      have hTerm : ∀ τ ∈ Finset.range (t + 1),
          K.weight τ * extendHistory t (tailEchoHistory t W dTail) (t - τ) =
            if W < τ then K.weight τ * dTail else 0 := by
        intro τ hτ
        have hτLe : τ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
        have hSubLe : t - τ ≤ t := Nat.sub_le t τ
        unfold extendHistory tailEchoHistory
        simp only [hSubLe, ↓reduceDIte]
        by_cases hGt : W < τ
        · have hLtSub : t - τ < t - W := by omega
          simp [hGt, hLtSub]
        · have hNotLtSub : ¬ (t - τ < t - W) := by omega
          simp [hGt, hNotLtSub]
      rw [Finset.sum_congr rfl hTerm, ← Finset.sum_filter]
      congr 1
      ext τ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [hNetZero, add_zero, hEchoIoc]
    linarith

/-- **Finite-Order Markov Monitor Impossibility (`nonMarkovian_monitor_impossibility`):**
Routes `nonMarkovian_truncation_fiberSplit` through `Becoming.Kernel.Modal` (`not_closed_of_fiberSplit`,
`fiberSplit_refutes_reads_off`, `fiberSplit_refutes_closed_cert`) to refute every Markov monitor
reading only the last `W` steps. -/
theorem nonMarkovian_monitor_impossibility (K : VolterraKernel) {W t : ℕ} (hWt : W < t)
    {init floor dTail : ℝ} (hInit : floor ≤ init) (hdTail : 0 ≤ dTail)
    (hTailExceeds : init - floor < ∑ τ ∈ Finset.Ioc W t, K.weight τ * dTail) :
    ¬ Closed (fun a b => markovWindowProj t W a = markovWindowProj t W b)
        (historyViable init floor (tailSupportSupply t W dTail) K t) ∧
    (¬ ∃ monitor : (Fin W → ℝ) → Prop,
        ∀ h, historyViable init floor (tailSupportSupply t W dTail) K t h ↔
          monitor (markovWindowProj t W h)) ∧
    (∀ cert : (Fin (t + 1) → ℝ) → Prop,
      Closed (fun a b => markovWindowProj t W a = markovWindowProj t W b) cert →
      ¬ ((∀ h, historyViable init floor (tailSupportSupply t W dTail) K t h → cert h) ∧
         (∀ h, cert h → historyViable init floor (tailSupportSupply t W dTail) K t h))) := by
  have hSplit := nonMarkovian_truncation_fiberSplit K hWt hInit hdTail hTailExceeds
  exact ⟨not_closed_of_fiberSplit hSplit,
    fiberSplit_refutes_reads_off hSplit,
    fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-- For ANY finite Markov window `W : ℕ` and ANY unbounded kernel `K`, there exists a finite
horizon `t > W` realizing a `FiberSplit` of future viability over `markovWindowProj t W`. -/
theorem nonMarkovian_any_window_fiberSplit_for_unbounded (K : VolterraKernel)
    (hUnbounded : ∀ B : ℝ, ∃ t : ℕ, B < ∑ τ ∈ Finset.range (t + 1), K.weight τ)
    (W : ℕ) {init floor dTail : ℝ} (hInit : floor ≤ init) (hdTail : 0 < dTail) :
    ∃ t : ℕ, W < t ∧
      Becoming.Kernel.Modal.FiberSplit
        (markovWindowProj t W)
        (historyViable init floor (tailSupportSupply t W dTail) K t) := by
  let prefixSum : ℝ := ∑ τ ∈ Finset.range (W + 1), K.weight τ
  obtain ⟨t, ht⟩ := hUnbounded ((init - floor) / dTail + prefixSum)
  have hPrefixNonneg : 0 ≤ prefixSum :=
    Finset.sum_nonneg fun τ _ => K.nonneg τ
  have hMarginNonneg : 0 ≤ (init - floor) / dTail :=
    div_nonneg (sub_nonneg.mpr hInit) hdTail.le
  have hWt : W < t := by
    by_contra hLe
    have htLeW : t ≤ W := le_of_not_gt hLe
    have hSub : Finset.range (t + 1) ⊆ Finset.range (W + 1) :=
      Finset.range_mono (Nat.succ_le_succ htLeW)
    have hSumLe : ∑ τ ∈ Finset.range (t + 1), K.weight τ ≤ prefixSum :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun τ _ _ => K.nonneg τ
    linarith
  have hSplitRange :
      ∑ τ ∈ Finset.range (t + 1), K.weight τ =
        prefixSum + ∑ τ ∈ Finset.Ioc W t, K.weight τ := by
    have hTerm : ∑ τ ∈ Finset.range (t + 1), K.weight τ =
        (∑ τ ∈ Finset.range (t + 1), if τ ≤ W then K.weight τ else 0) +
        (∑ τ ∈ Finset.range (t + 1), if W < τ then K.weight τ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hτ : τ ≤ W
      · have hNot : ¬ (W < τ) := by omega
        simp [hτ, hNot]
      · have hGt : W < τ := by omega
        simp [hτ, hGt]
    rw [hTerm]
    congr 1
    · rw [← Finset.sum_filter]
      congr 1
      ext τ
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · rw [← Finset.sum_filter]
      congr 1
      ext τ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
  have hTailWeight : (init - floor) / dTail < ∑ τ ∈ Finset.Ioc W t, K.weight τ := by
    linarith [ht, hSplitRange]
  have hTailExceeds : init - floor < ∑ τ ∈ Finset.Ioc W t, K.weight τ * dTail := by
    rw [← Finset.sum_mul]
    have h1 := mul_lt_mul_of_pos_right hTailWeight hdTail
    have hCancel : ((init - floor) / dTail) * dTail = init - floor := by
      field_simp [hdTail.ne']
    linarith
  exact ⟨t, hWt, nonMarkovian_truncation_fiberSplit K hWt hInit hdTail.le hTailExceeds⟩

/-! ## Section 3: Exponentially Damped Kernel & Minimum Safe Window `W*(margin)` -/

/-- Exponentially damped memory kernel `K τ = K₀ * r ^ τ`. -/
def expKernel (K₀ r : ℝ) (hK₀ : 0 ≤ K₀) (hr0 : 0 ≤ r) : VolterraKernel where
  weight τ := K₀ * r ^ τ
  nonneg τ := mul_nonneg hK₀ (pow_nonneg hr0 τ)

/-- Truncated echo load keeping only the most recent `min W (t + 1)` lags (`τ < W`). -/
def truncatedEchoLoad (K : VolterraKernel) (d : ℕ → ℝ) (W t : ℕ) : ℝ :=
  ∑ τ ∈ Finset.range (min W (t + 1)), K.weight τ * d (t - τ)

/-- Discarded tail echo load over lags `τ ≥ W` (`τ = W + j` for `j < t + 1 - W`). -/
def tailEchoLoad (K : VolterraKernel) (d : ℕ → ℝ) (W t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (t + 1 - W), K.weight (W + j) * d (t - (W + j))

/-- Exact decomposition of `volterraEchoLoad` into `W`-window truncated echo plus tail echo. -/
theorem volterraEchoLoad_eq_truncated_add_tail (K : VolterraKernel) (d : ℕ → ℝ) (W t : ℕ) :
    volterraEchoLoad K d t = truncatedEchoLoad K d W t + tailEchoLoad K d W t := by
  by_cases hW : W ≤ t + 1
  · have hMin : min W (t + 1) = W := Nat.min_eq_left hW
    have hAdd : W + (t + 1 - W) = t + 1 := Nat.add_sub_cancel' hW
    unfold volterraEchoLoad truncatedEchoLoad tailEchoLoad
    rw [hMin]
    conv_lhs => rw [← hAdd, Finset.sum_range_add]
  · have hGt : t + 1 ≤ W := le_of_not_ge hW
    have hMin : min W (t + 1) = t + 1 := Nat.min_eq_right hGt
    have hZero : t + 1 - W = 0 := Nat.sub_eq_zero_of_le hGt
    unfold volterraEchoLoad truncatedEchoLoad tailEchoLoad
    rw [hMin, hZero, Finset.range_zero, Finset.sum_empty, add_zero]

/-- Exact finite geometric-series identity for the exponentially damped tail sum. -/
theorem expKernel_tail_sum_eq {K₀ r : ℝ} (hK₀ : 0 ≤ K₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (W M : ℕ) :
    ∑ j ∈ Finset.range M, (expKernel K₀ r hK₀ hr0).weight (W + j) =
      K₀ * r ^ W * ((1 - r ^ M) / (1 - r)) := by
  unfold expKernel
  dsimp only
  have hFactor : ∑ j ∈ Finset.range M, K₀ * r ^ (W + j) =
      K₀ * r ^ W * ∑ j ∈ Finset.range M, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hFactor, geom_sum_eq hr1.ne M]
  have hDen1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
  have hDen2 : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  congr 1
  field_simp [hDen1, hDen2]
  ring

/-- Closed-form upper bound on the discarded tail echo load under `expKernel`. -/
theorem expKernel_tail_echo_le {K₀ r dMax : ℝ} (hK₀ : 0 ≤ K₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdMax : 0 ≤ dMax) {d : ℕ → ℝ} (hBound : ∀ k, d k ≤ dMax) (W t : ℕ) :
    tailEchoLoad (expKernel K₀ r hK₀ hr0) d W t ≤ K₀ * dMax * r ^ W / (1 - r) := by
  unfold tailEchoLoad
  have hLeSum :
      ∑ j ∈ Finset.range (t + 1 - W),
          (expKernel K₀ r hK₀ hr0).weight (W + j) * d (t - (W + j)) ≤
        ∑ j ∈ Finset.range (t + 1 - W),
          (expKernel K₀ r hK₀ hr0).weight (W + j) * dMax := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hBound _) ((expKernel K₀ r hK₀ hr0).nonneg _)
  rw [← Finset.sum_mul, expKernel_tail_sum_eq hK₀ hr0 hr1 W (t + 1 - W)] at hLeSum
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hPowNonneg : 0 ≤ r ^ (t + 1 - W) := pow_nonneg hr0 _
  have hFracLe : (1 - r ^ (t + 1 - W)) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (by linarith) h1mr.le
  have hCoeffNonneg : 0 ≤ K₀ * r ^ W := mul_nonneg hK₀ (pow_nonneg hr0 W)
  have hProdLe : K₀ * r ^ W * ((1 - r ^ (t + 1 - W)) / (1 - r)) * dMax ≤
      K₀ * r ^ W * (1 / (1 - r)) * dMax := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFracLe hCoeffNonneg) hdMax
  have hEq : K₀ * r ^ W * (1 / (1 - r)) * dMax = K₀ * dMax * r ^ W / (1 - r) := by ring
  exact (hLeSum.trans hProdLe).trans_eq hEq

/-- Explicit closed-form minimum safe window `W*(margin) = ⌈log(margin * (1 - r) / (K₀ * dMax)) / log r⌉₊`. -/
noncomputable def minSafeWindow (K₀ r dMax margin : ℝ) : ℕ :=
  Nat.ceil (Real.log (margin * (1 - r) / (K₀ * dMax)) / Real.log r)

/-- **Exact Closed-Form Safe-Window Characterization (`minSafeWindow_iff_tailBound_le`):**
For `0 < K₀`, `0 < dMax`, `0 < r < 1`, and `0 < margin`, `W ≥ minSafeWindow K₀ r dMax margin`
holds **iff** the closed-form geometric tail bound `K₀ * dMax * r ^ W / (1 - r)` is at most `margin`. -/
theorem minSafeWindow_iff_tailBound_le {K₀ r dMax margin : ℝ}
    (hK₀ : 0 < K₀) (hr0 : 0 < r) (hr1 : r < 1) (hdMax : 0 < dMax) (hMargin : 0 < margin)
    (W : ℕ) :
    minSafeWindow K₀ r dMax margin ≤ W ↔ K₀ * dMax * r ^ W / (1 - r) ≤ margin := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hKd : 0 < K₀ * dMax := mul_pos hK₀ hdMax
  have hRatioPos : 0 < margin * (1 - r) / (K₀ * dMax) :=
    div_pos (mul_pos hMargin h1mr) hKd
  have hLogNeg : Real.log r < 0 := Real.log_neg hr0 hr1
  have hNegLogPos : 0 < -Real.log r := neg_pos.mpr hLogNeg
  have hPowPos : 0 < r ^ W := pow_pos hr0 W
  unfold minSafeWindow
  rw [Nat.ceil_le]
  have hDivIff :
      Real.log (margin * (1 - r) / (K₀ * dMax)) / Real.log r ≤ (W : ℝ) ↔
        (W : ℝ) * Real.log r ≤ Real.log (margin * (1 - r) / (K₀ * dMax)) := by
    have hNegDiv :
        Real.log (margin * (1 - r) / (K₀ * dMax)) / Real.log r =
          (-Real.log (margin * (1 - r) / (K₀ * dMax))) / (-Real.log r) := by
      ring
    rw [hNegDiv, div_le_iff₀ hNegLogPos]
    constructor <;> intro h <;> linarith
  have hLogIff :
      (W : ℝ) * Real.log r ≤ Real.log (margin * (1 - r) / (K₀ * dMax)) ↔
        r ^ W ≤ margin * (1 - r) / (K₀ * dMax) := by
    rw [← Real.log_pow]
    constructor
    · intro h
      have hExp := Real.exp_le_exp.mpr h
      rwa [Real.exp_log hPowPos, Real.exp_log hRatioPos] at hExp
    · intro h
      exact Real.log_le_log hPowPos h
  have hMulIff :
      r ^ W ≤ margin * (1 - r) / (K₀ * dMax) ↔
        K₀ * dMax * r ^ W / (1 - r) ≤ margin := by
    rw [le_div_iff₀ hKd, div_le_iff₀ h1mr]
    constructor <;> intro h <;> linarith [mul_comm (r ^ W) (K₀ * dMax)]
  exact hDivIff.trans (hLogIff.trans hMulIff)

/-- **Safe Truncation Restoration (`expKernel_safe_truncation_restored`):**
Whenever `W ≥ minSafeWindow K₀ r dMax margin` and the `W`-step truncated reserve maintains
headroom `margin` above `floor`, the full true Volterra reserve stays `≥ floor` at every `t`. -/
theorem expKernel_safe_truncation_restored {K₀ r dMax margin init floor : ℝ}
    (hK₀ : 0 < K₀) (hr0 : 0 < r) (hr1 : r < 1) (hdMax : 0 < dMax) (hMargin : 0 < margin)
    {s d : ℕ → ℝ} (hBound : ∀ k, d k ≤ dMax)
    {W : ℕ} (hSafe : minSafeWindow K₀ r dMax margin ≤ W)
    (hTruncViable : ∀ t,
      floor + margin ≤ apparentReserve init s d t -
        truncatedEchoLoad (expKernel K₀ r hK₀.le hr0.le) d W t) :
    ∀ t, floor ≤ volterraReserve init s d (expKernel K₀ r hK₀.le hr0.le) t := by
  intro t
  have hTailBound : K₀ * dMax * r ^ W / (1 - r) ≤ margin :=
    (minSafeWindow_iff_tailBound_le hK₀ hr0 hr1 hdMax hMargin W).mp hSafe
  have hTailLe :
      tailEchoLoad (expKernel K₀ r hK₀.le hr0.le) d W t ≤ K₀ * dMax * r ^ W / (1 - r) :=
    expKernel_tail_echo_le hK₀.le hr0.le hr1 hdMax.le hBound W t
  have hDecomp := volterraEchoLoad_eq_truncated_add_tail (expKernel K₀ r hK₀.le hr0.le) d W t
  have hTV := hTruncViable t
  unfold volterraReserve
  linarith

/-- **Strict Optimality of `W*` (`expKernel_window_strict_optimality`):**
For every `W < minSafeWindow K₀ r dMax margin`, the closed-form tail bound strictly exceeds `margin`. -/
theorem expKernel_window_strict_optimality {K₀ r dMax margin : ℝ}
    (hK₀ : 0 < K₀) (hr0 : 0 < r) (hr1 : r < 1) (hdMax : 0 < dMax) (hMargin : 0 < margin)
    {W : ℕ} (hSmall : W < minSafeWindow K₀ r dMax margin) :
    margin < K₀ * dMax * r ^ W / (1 - r) := by
  by_contra hLe
  push Not at hLe
  have hGe := (minSafeWindow_iff_tailBound_le hK₀ hr0 hr1 hdMax hMargin W).mpr hLe
  omega

/-- Concrete exponential-kernel witness (`K₀ = 1`, `r = 1/2`, `dMax = 1`, `margin = 1/4`, `W* = 3`). -/
theorem expKernel_safe_window_witness :
    minSafeWindow 1 (1 / 2) 1 (1 / 4) = 3 ∧
    (∀ W : ℕ, 3 ≤ W → (1 : ℝ) * 1 * (1 / 2 : ℝ) ^ W / (1 - 1 / 2) ≤ 1 / 4) ∧
    (∀ W : ℕ, W < 3 → (1 / 4 : ℝ) < (1 : ℝ) * 1 * (1 / 2 : ℝ) ^ W / (1 - 1 / 2)) := by
  have hGe3 : minSafeWindow 1 (1 / 2) 1 (1 / 4) ≤ 3 :=
    (minSafeWindow_iff_tailBound_le one_pos (by norm_num) (by norm_num) one_pos (by norm_num) 3).mpr
      (by norm_num)
  have hNotLe2 : ¬ minSafeWindow 1 (1 / 2) 1 (1 / 4) ≤ 2 := by
    intro h2
    have hBound2 :=
      (minSafeWindow_iff_tailBound_le one_pos (by norm_num) (by norm_num) one_pos (by norm_num) 2).mp h2
    norm_num at hBound2
  have hEq3 : minSafeWindow 1 (1 / 2) 1 (1 / 4) = 3 := by omega
  refine ⟨hEq3, fun W hW => ?_, fun W hW => ?_⟩
  · exact (minSafeWindow_iff_tailBound_le one_pos (by norm_num) (by norm_num) one_pos (by norm_num) W).mp
      (by omega)
  · exact expKernel_window_strict_optimality one_pos (by norm_num) (by norm_num) one_pos (by norm_num)
      (by omega)

/-! ## Section 4: Open-Carrier Weighted Point-Measure Dynamics & Split-Dilution Wall -/

/-- Finite configuration-space weighted point measure over carrier identifiers `ID`. -/
structure CarrierPointMeasure (ID : Type) where
  carriers : Finset ID
  weight : ID → ℝ
  weight_nonneg : ∀ i ∈ carriers, 0 ≤ weight i

/-- Weighted linear functional `∑ i ∈ μ.carriers, μ.weight i * rate i` over active carriers. -/
def weightedCarrierBalance {ID : Type} (μ : CarrierPointMeasure ID) (rate : ID → ℝ) : ℝ :=
  ∑ i ∈ μ.carriers, μ.weight i * rate i

/-- Total carrier mass `∑ i ∈ μ.carriers, μ.weight i`. -/
def totalCarrierMass {ID : Type} (μ : CarrierPointMeasure ID) : ℝ :=
  ∑ i ∈ μ.carriers, μ.weight i

theorem totalCarrierMass_eq_weighted_const {ID : Type} (μ : CarrierPointMeasure ID) :
    totalCarrierMass μ = weightedCarrierBalance μ (fun _ => 1) := by
  unfold totalCarrierMass weightedCarrierBalance
  simp

/-- Aggregate Volterra reserve across all active carriers in `μ`. -/
def carrierVolterraBalance {ID : Type} (μ : CarrierPointMeasure ID)
    (initUnit : ℝ) (s d : ID → ℕ → ℝ) (K : VolterraKernel) (t : ℕ) : ℝ :=
  weightedCarrierBalance μ (fun i => volterraReserve initUnit (s i) (d i) K t)

/-- Dynamic carrier birth inserting a fresh carrier `iNew` with nonnegative mass `wNew`. -/
def birthCarrier {ID : Type} [DecidableEq ID] (μ : CarrierPointMeasure ID)
    (iNew : ID) (wNew : ℝ) (hw : 0 ≤ wNew) : CarrierPointMeasure ID where
  carriers := insert iNew μ.carriers
  weight j := if j = iNew then wNew else μ.weight j
  weight_nonneg j hj := by
    by_cases hEq : j = iNew
    · simp [hEq, hw]
    · simp only [hEq, ↓reduceIte]
      exact μ.weight_nonneg j (Finset.mem_of_mem_insert_of_ne hj hEq)

/-- Dynamic birth shifts `weightedCarrierBalance` by `wNew * rate iNew` and `totalCarrierMass` by `wNew`. -/
theorem birthCarrier_preserves_and_shifts {ID : Type} [DecidableEq ID]
    (μ : CarrierPointMeasure ID) {iNew : ID} (hFresh : iNew ∉ μ.carriers)
    {wNew : ℝ} (hw : 0 ≤ wNew) (rate : ID → ℝ) :
    totalCarrierMass (birthCarrier μ iNew wNew hw) = totalCarrierMass μ + wNew ∧
    weightedCarrierBalance (birthCarrier μ iNew wNew hw) rate =
      weightedCarrierBalance μ rate + wNew * rate iNew := by
  have hGen : ∀ g : ID → ℝ,
      weightedCarrierBalance (birthCarrier μ iNew wNew hw) g =
        weightedCarrierBalance μ g + wNew * g iNew := by
    intro g
    unfold weightedCarrierBalance birthCarrier
    dsimp only
    rw [Finset.sum_insert hFresh, if_pos rfl]
    have hCongr : ∑ i ∈ μ.carriers, (if i = iNew then wNew else μ.weight i) * g i =
        ∑ i ∈ μ.carriers, μ.weight i * g i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hNe : i ≠ iNew := fun hEq => hFresh (hEq ▸ hi)
      simp [hNe]
    rw [hCongr]
    ring
  refine ⟨?_, hGen rate⟩
  rw [totalCarrierMass_eq_weighted_const, totalCarrierMass_eq_weighted_const]
  simpa using hGen (fun _ => 1)

/-- Mass-conserving carrier split replacing `p` with two child carriers `c₁, c₂` (`w₁ + w₂ = w_p`). -/
def splitCarrier {ID : Type} [DecidableEq ID] (μ : CarrierPointMeasure ID)
    (p c₁ c₂ : ID) (w₁ w₂ : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) : CarrierPointMeasure ID where
  carriers := insert c₁ (insert c₂ (μ.carriers.erase p))
  weight j := if j = c₁ then w₁ else if j = c₂ then w₂ else μ.weight j
  weight_nonneg j hj := by
    by_cases h1 : j = c₁
    · simp [h1, hw₁]
    · by_cases h2 : j = c₂
      · rw [if_neg h1, if_pos h2]
        exact hw₂
      · simp only [h1, h2, ↓reduceIte]
        have hj1 := Finset.mem_of_mem_insert_of_ne hj h1
        have hj2 := Finset.mem_of_mem_insert_of_ne hj1 h2
        exact μ.weight_nonneg j (Finset.mem_of_mem_erase hj2)

theorem splitCarrier_weighted_sum_eq {ID : Type} [DecidableEq ID]
    (μ : CarrierPointMeasure ID) {p c₁ c₂ : ID} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hp : p ∈ μ.carriers) (hc₁ : c₁ ∉ μ.carriers) (hc₂ : c₂ ∉ μ.carriers) (hDiff : c₁ ≠ c₂)
    (hCons : w₁ + w₂ = μ.weight p) (g : ID → ℝ) (hg₁ : g c₁ = g p) (hg₂ : g c₂ = g p) :
    weightedCarrierBalance (splitCarrier μ p c₁ c₂ w₁ w₂ hw₁ hw₂) g =
      weightedCarrierBalance μ g := by
  have hc₂' : c₂ ∉ μ.carriers.erase p := fun h => hc₂ (Finset.mem_of_mem_erase h)
  have hc₁' : c₁ ∉ insert c₂ (μ.carriers.erase p) := by
    intro h
    rcases Finset.mem_insert.mp h with hEq | hMem
    · exact hDiff hEq
    · exact hc₁ (Finset.mem_of_mem_erase hMem)
  unfold weightedCarrierBalance splitCarrier
  dsimp only
  rw [Finset.sum_insert hc₁', Finset.sum_insert hc₂', if_pos rfl, if_neg hDiff.symm, if_pos rfl]
  have hCongr :
      ∑ i ∈ μ.carriers.erase p,
          (if i = c₁ then w₁ else if i = c₂ then w₂ else μ.weight i) * g i =
        ∑ i ∈ μ.carriers.erase p, μ.weight i * g i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiMem : i ∈ μ.carriers := Finset.mem_of_mem_erase hi
    have h1 : i ≠ c₁ := fun h => hc₁ (h ▸ hiMem)
    have h2 : i ≠ c₂ := fun h => hc₂ (h ▸ hiMem)
    simp [h1, h2]
  rw [hCongr, hg₁, hg₂]
  have hAddErase := Finset.add_sum_erase μ.carriers (fun i => μ.weight i * g i) hp
  calc w₁ * g p + (w₂ * g p + ∑ i ∈ μ.carriers.erase p, μ.weight i * g i)
      = (w₁ + w₂) * g p + ∑ i ∈ μ.carriers.erase p, μ.weight i * g i := by ring
    _ = μ.weight p * g p + ∑ i ∈ μ.carriers.erase p, μ.weight i * g i := by rw [hCons]
    _ = ∑ i ∈ μ.carriers, μ.weight i * g i := hAddErase

/-- **Mass-Conserving Split Preserves Total Mass and Volterra Balance:**
Splitting parent `p` into `c₁, c₂` with `w₁ + w₂ = μ.weight p` and inherited supply/draw streams
exactly conserves `totalCarrierMass` and `carrierVolterraBalance`. -/
theorem splitCarrier_preserves_mass_and_volterra {ID : Type} [DecidableEq ID]
    (μ : CarrierPointMeasure ID) {p c₁ c₂ : ID} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hp : p ∈ μ.carriers) (hc₁ : c₁ ∉ μ.carriers) (hc₂ : c₂ ∉ μ.carriers) (hDiff : c₁ ≠ c₂)
    (hCons : w₁ + w₂ = μ.weight p) (initUnit : ℝ) (s d : ID → ℕ → ℝ) (K : VolterraKernel)
    (hs₁ : s c₁ = s p) (hs₂ : s c₂ = s p) (hd₁ : d c₁ = d p) (hd₂ : d c₂ = d p) (t : ℕ) :
    totalCarrierMass (splitCarrier μ p c₁ c₂ w₁ w₂ hw₁ hw₂) = totalCarrierMass μ ∧
    carrierVolterraBalance (splitCarrier μ p c₁ c₂ w₁ w₂ hw₁ hw₂) initUnit s d K t =
      carrierVolterraBalance μ initUnit s d K t := by
  refine ⟨?_, ?_⟩
  · rw [totalCarrierMass_eq_weighted_const, totalCarrierMass_eq_weighted_const]
    exact splitCarrier_weighted_sum_eq μ hw₁ hw₂ hp hc₁ hc₂ hDiff hCons (fun _ => 1) rfl rfl
  · unfold carrierVolterraBalance
    refine splitCarrier_weighted_sum_eq μ hw₁ hw₂ hp hc₁ hc₂ hDiff hCons _ ?_ ?_
    · rw [hs₁, hd₁]
    · rw [hs₂, hd₂]

/-- Mass-conserving carrier merge combining two distinct carriers `a, b` into `m`. -/
def mergeCarriers {ID : Type} [DecidableEq ID] (μ : CarrierPointMeasure ID)
    (a b m : ID) (ha : a ∈ μ.carriers) (hb : b ∈ μ.carriers) : CarrierPointMeasure ID where
  carriers := insert m ((μ.carriers.erase a).erase b)
  weight j := if j = m then μ.weight a + μ.weight b else μ.weight j
  weight_nonneg j hj := by
    by_cases hEq : j = m
    · simp [hEq, add_nonneg (μ.weight_nonneg a ha) (μ.weight_nonneg b hb)]
    · simp only [hEq, ↓reduceIte]
      have hj1 := Finset.mem_of_mem_insert_of_ne hj hEq
      have hj2 := Finset.mem_of_mem_erase hj1
      exact μ.weight_nonneg j (Finset.mem_of_mem_erase hj2)

theorem mergeCarriers_weighted_sum_eq {ID : Type} [DecidableEq ID]
    (μ : CarrierPointMeasure ID) {a b m : ID} (ha : a ∈ μ.carriers) (hb : b ∈ μ.carriers)
    (hDiff : a ≠ b) (hm : m ∉ μ.carriers) (g : ID → ℝ)
    (hMix : (μ.weight a + μ.weight b) * g m = μ.weight a * g a + μ.weight b * g b) :
    weightedCarrierBalance (mergeCarriers μ a b m ha hb) g =
      weightedCarrierBalance μ g := by
  have hm' : m ∉ (μ.carriers.erase a).erase b := fun h =>
    hm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  unfold weightedCarrierBalance mergeCarriers
  dsimp only
  rw [Finset.sum_insert hm', if_pos rfl]
  have hCongr :
      ∑ i ∈ (μ.carriers.erase a).erase b,
          (if i = m then μ.weight a + μ.weight b else μ.weight i) * g i =
        ∑ i ∈ (μ.carriers.erase a).erase b, μ.weight i * g i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiMem : i ∈ μ.carriers := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hNe : i ≠ m := fun h => hm (h ▸ hiMem)
    simp [hNe]
  rw [hCongr, hMix]
  have hbErase : b ∈ μ.carriers.erase a := Finset.mem_erase.mpr ⟨hDiff.symm, hb⟩
  have hEraseB := Finset.add_sum_erase (μ.carriers.erase a) (fun i => μ.weight i * g i) hbErase
  have hEraseA := Finset.add_sum_erase μ.carriers (fun i => μ.weight i * g i) ha
  linarith

/-- **Mass-Conserving Merge Preserves Total Mass and Volterra Balance:**
Merging two carriers `a ≠ b` with shared Volterra stream into `m` preserves `totalCarrierMass`
and `carrierVolterraBalance`. -/
theorem mergeCarriers_preserves_mass_and_volterra {ID : Type} [DecidableEq ID]
    (μ : CarrierPointMeasure ID) {a b m : ID} (ha : a ∈ μ.carriers) (hb : b ∈ μ.carriers)
    (hDiff : a ≠ b) (hm : m ∉ μ.carriers)
    (initUnit : ℝ) (s d : ID → ℕ → ℝ) (K : VolterraKernel)
    (hsa : s a = s m) (hsb : s b = s m) (hda : d a = d m) (hdb : d b = d m) (t : ℕ) :
    totalCarrierMass (mergeCarriers μ a b m ha hb) = totalCarrierMass μ ∧
    carrierVolterraBalance (mergeCarriers μ a b m ha hb) initUnit s d K t =
      carrierVolterraBalance μ initUnit s d K t := by
  refine ⟨?_, ?_⟩
  · rw [totalCarrierMass_eq_weighted_const, totalCarrierMass_eq_weighted_const]
    exact mergeCarriers_weighted_sum_eq μ ha hb hDiff hm (fun _ => 1) (by ring)
  · unfold carrierVolterraBalance
    refine mergeCarriers_weighted_sum_eq μ ha hb hDiff hm _ ?_
    rw [hsa, hsb, hda, hdb]
    ring

/-- **Single-Split Dilution Wall (`single_split_dilution_floor_breach_wall`):**
When parent mass `w < 2 * carrierFloor`, any mass-conserving split `w₁ + w₂ = w` forces at
least one child strictly below `carrierFloor` (and uniform split forces both below `carrierFloor`). -/
theorem single_split_dilution_floor_breach_wall {w w₁ w₂ carrierFloor : ℝ}
    (hCons : w₁ + w₂ = w) (hBelowDouble : w < 2 * carrierFloor) :
    (w₁ < carrierFloor ∨ w₂ < carrierFloor) ∧ w / 2 < carrierFloor := by
  refine ⟨?_, by linarith⟩
  by_contra hBoth
  push Not at hBoth
  linarith

/-- **Configuration-Space Dilution Pigeonhole Wall (`carrier_config_dilution_pigeonhole_wall`):**
For ANY nonempty finite carrier configuration `μ`, if total carrier mass is strictly below
`μ.carriers.card * carrierFloor`, then at least one active carrier violates the per-carrier
viability floor (`μ.weight i < carrierFloor`). -/
theorem carrier_config_dilution_pigeonhole_wall {ID : Type} (μ : CarrierPointMeasure ID)
    (carrierFloor : ℝ)
    (hDilute : totalCarrierMass μ < (μ.carriers.card : ℝ) * carrierFloor) :
    ∃ i ∈ μ.carriers, μ.weight i < carrierFloor := by
  by_contra hAll
  push Not at hAll
  have hSum : ∑ _i ∈ μ.carriers, carrierFloor ≤ ∑ i ∈ μ.carriers, μ.weight i :=
    Finset.sum_le_sum fun i hi => hAll i hi
  have hConst : ∑ _i ∈ μ.carriers, carrierFloor = (μ.carriers.card : ℝ) * carrierFloor := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hConst] at hSum
  unfold totalCarrierMass at hDilute
  linarith

/-- **Iterated Binary-Split Dilution Wall (`iterated_split_dilution_floor_breach_wall`):**
From any positive initial mass `w₀ > 0` and any positive viability floor `carrierFloor > 0`,
sufficiently many mass-conserving binary splits drive per-carrier mass `w₀ / 2 ^ k < carrierFloor`. -/
theorem iterated_split_dilution_floor_breach_wall {w₀ carrierFloor : ℝ}
    (hw₀ : 0 < w₀) (hFloor : 0 < carrierFloor) :
    ∃ k : ℕ, w₀ / (2 : ℝ) ^ k < carrierFloor := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (w₀ / carrierFloor) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_lt_iff₀ hPowPos]
  have h1 := mul_lt_mul_of_pos_left hk hFloor
  have hCancel : carrierFloor * (w₀ / carrierFloor) = w₀ := by
    field_simp [hFloor.ne']
  linarith

/-! ## Section 5: Dual Boundaries (`验 ⊭`, `独 ⊭`) & Named Prop Master Witness -/

/-- Prefix projection of a Volterra `(supply, draw)` trajectory over `0 .. T - 1`. -/
def volterraPairPrefix (T : ℕ) (tr : ℕ → ℝ × ℝ) : List (ℝ × ℝ) :=
  (List.range T).map tr

/-- Eternal Volterra viability requiring instantaneous balance and `floor ≤ volterraReserve` at all `t`. -/
def eternalVolterraBalanceViable (init floor : ℝ) (K : VolterraKernel)
    (tr : ℕ → ℝ × ℝ) : Prop :=
  (∀ t, (tr t).2 ≤ (tr t).1) ∧
  ∀ t, floor ≤ volterraReserve init (fun k => (tr k).1) (fun k => (tr k).2) K t

/-- Eternally viable zero-draw trace `(0, 0)`. -/
def steadyZeroPairTrace : ℕ → ℝ × ℝ :=
  fun _ => (0, 0)

/-- Post-horizon collapse trace agreeing with `steadyZeroPairTrace` on `t < T` and matching
instantaneous balance `(1, 1)` from `t ≥ T` onward, triggering Volterra echo breach at `t = T`. -/
def postHorizonVolterraCollapseTrace (T : ℕ) : ℕ → ℝ × ℝ :=
  fun t => if t < T then (0, 0) else (1, 1)

theorem volterraPairPrefix_agree_before (T : ℕ) :
    volterraPairPrefix T steadyZeroPairTrace =
      volterraPairPrefix T (postHorizonVolterraCollapseTrace T) := by
  unfold volterraPairPrefix
  apply List.map_congr_left
  intro t ht
  have hLt : t < T := List.mem_range.mp ht
  simp [steadyZeroPairTrace, postHorizonVolterraCollapseTrace, hLt]

/-- **`验 ⊭` (`volterra_finite_prefix_wall`):**
Finite passing prefixes of instantaneous-balanced Volterra traces over `0 .. T - 1` never
certify eternal Volterra viability (`Becoming.FinitePrefixFirewall`). -/
theorem volterra_finite_prefix_wall (T : ℕ) :
    (∀ refutes : List (ℝ × ℝ) → Bool,
      (∀ tr, eternalVolterraBalanceViable 1 1 uniformEchoKernel tr →
        refutes (volterraPairPrefix T tr) = false) →
      refutes (volterraPairPrefix T (postHorizonVolterraCollapseTrace T)) = false) ∧
    (∀ cert : (ℕ → ℝ × ℝ) → Prop,
      Closed (fun a b => volterraPairPrefix T a = volterraPairPrefix T b) cert →
      ¬ ((∀ tr, eternalVolterraBalanceViable 1 1 uniformEchoKernel tr → cert tr) ∧
         (∀ tr, cert tr → eternalVolterraBalanceViable 1 1 uniformEchoKernel tr))) := by
  have hAgree := volterraPairPrefix_agree_before T
  have hYes : eternalVolterraBalanceViable 1 1 uniformEchoKernel steadyZeroPairTrace := by
    refine ⟨fun _ => le_rfl, fun t => ?_⟩
    unfold volterraReserve apparentReserve apparentNetBalance volterraEchoLoad
      steadyZeroPairTrace uniformEchoKernel
    simp
  have hNo : ¬ eternalVolterraBalanceViable 1 1 uniformEchoKernel
      (postHorizonVolterraCollapseTrace T) := by
    intro ⟨_, hAll⟩
    have hAtT := hAll T
    have hNetZero :
        apparentNetBalance (fun k => (postHorizonVolterraCollapseTrace T k).1)
          (fun k => (postHorizonVolterraCollapseTrace T k).2) T = 0 := by
      unfold apparentNetBalance postHorizonVolterraCollapseTrace
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only
      split_ifs <;> ring
    have hEchoGe :
        1 ≤ volterraEchoLoad uniformEchoKernel
          (fun k => (postHorizonVolterraCollapseTrace T k).2) T := by
      unfold volterraEchoLoad uniformEchoKernel
      have hMem0 : 0 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.succ_pos T)
      have hNonneg : ∀ τ ∈ Finset.range (T + 1),
          0 ≤ (1 : ℝ) * (postHorizonVolterraCollapseTrace T (T - τ)).2 := by
        intro τ _
        unfold postHorizonVolterraCollapseTrace
        split_ifs <;> norm_num
      have hLe := Finset.single_le_sum hNonneg hMem0
      have hAt0 : (1 : ℝ) * (postHorizonVolterraCollapseTrace T (T - 0)).2 = 1 := by
        simp [postHorizonVolterraCollapseTrace]
      linarith
    unfold volterraReserve apparentReserve at hAtT
    rw [hNetZero, add_zero] at hAtT
    linarith
  refine ⟨fun refutes hSound =>
      FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        volterraPairPrefix T hAgree hYes refutes hSound,
    fun cert hClosed =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := fun a b => volterraPairPrefix T a = volterraPairPrefix T b)
        hAgree hYes hNo cert hClosed).2.2⟩

/-- Dynamical configuration for an exponentially damped Volterra core paired with an open
configuration measure of active carriers. -/
structure VolterraOpenCarrierDyn where
  K₀ : ℝ
  r : ℝ
  dMax : ℝ
  margin : ℝ
  window : ℕ
  coreConfig : CarrierPointMeasure ℕ
  K₀_pos : 0 < K₀
  r_pos : 0 < r
  r_lt_one : r < 1
  dMax_pos : 0 < dMax
  margin_pos : 0 < margin
  core_nonempty : coreConfig.carriers.Nonempty

/-- Dynamical viability law requiring `minSafeWindow K₀ r dMax margin ≤ window` and core mass
conservation; completely independent of whether a zero-return outsider carrier `99` is weighted. -/
def volterraCoreSafeLaw (d : VolterraOpenCarrierDyn) (_ : Bool) : Prop :=
  minSafeWindow d.K₀ d.r d.dMax d.margin ≤ d.window ∧ 0 < totalCarrierMass d.coreConfig

noncomputable def canonicalSafeVolterraDyn : VolterraOpenCarrierDyn where
  K₀ := 1
  r := 1 / 2
  dMax := 1
  margin := 1 / 4
  window := 3
  coreConfig :=
    { carriers := {0}
      weight := fun i => if i = 0 then 3 else 0
      weight_nonneg := fun i _ => by split_ifs <;> norm_num }
  K₀_pos := by norm_num
  r_pos := by norm_num
  r_lt_one := by norm_num
  dMax_pos := by norm_num
  margin_pos := by norm_num
  core_nonempty := ⟨0, Finset.mem_singleton_self 0⟩

/-- **`独 ⊭` (`volterra_evaluative_nonentailment`):**
Safe Volterra truncation + core carrier mass dynamics is `Becoming.Kernel.Modal.ParamIndep` of
whether an uncoupled zero-return outsider carrier is assigned evaluative weight (`care : Bool`),
leaves net `carrierVolterraBalance` invariant under outsider birth, and by `ParamIndep.cannot_entail`
never entails counting one-way outsiders. -/
theorem volterra_evaluative_nonentailment :
    ParamIndep volterraCoreSafeLaw ∧
    (∀ care : Bool,
      volterraCoreSafeLaw canonicalSafeVolterraDyn care ∧
      ∀ (s d : ℕ → ℕ → ℝ) (t : ℕ),
        (∀ k, s 99 k = 0) → (∀ k, d 99 k = 0) →
        carrierVolterraBalance
          (birthCarrier canonicalSafeVolterraDyn.coreConfig 99
            (if care then 1 else 0) (by cases care <;> norm_num))
          0 s d uniformEchoKernel t =
        carrierVolterraBalance canonicalSafeVolterraDyn.coreConfig 0 s d uniformEchoKernel t) ∧
    ¬ (∀ d' care, volterraCoreSafeLaw d' care → care = true) := by
  have hInd : ParamIndep volterraCoreSafeLaw := fun _ _ _ h => h
  have hHolds : volterraCoreSafeLaw canonicalSafeVolterraDyn false := by
    refine ⟨?_, ?_⟩
    · exact (expKernel_safe_window_witness).1 ▸ le_rfl
    · simp [totalCarrierMass, canonicalSafeVolterraDyn]
  have hBoth : ∀ care : Bool,
      volterraCoreSafeLaw canonicalSafeVolterraDyn care ∧
      ∀ (s d : ℕ → ℕ → ℝ) (t : ℕ),
        (∀ k, s 99 k = 0) → (∀ k, d 99 k = 0) →
        carrierVolterraBalance
          (birthCarrier canonicalSafeVolterraDyn.coreConfig 99
            (if care then 1 else 0) (by cases care <;> norm_num))
          0 s d uniformEchoKernel t =
        carrierVolterraBalance canonicalSafeVolterraDyn.coreConfig 0 s d uniformEchoKernel t := by
    intro care
    refine ⟨hInd canonicalSafeVolterraDyn false care hHolds, fun s d t hs99 hd99 => ?_⟩
    unfold carrierVolterraBalance
    have hFresh : (99 : ℕ) ∉ canonicalSafeVolterraDyn.coreConfig.carriers := by
      simp [canonicalSafeVolterraDyn]
    have hShift := (birthCarrier_preserves_and_shifts canonicalSafeVolterraDyn.coreConfig
      hFresh (wNew := if care then 1 else 0) (by cases care <;> norm_num)
      (fun i => volterraReserve 0 (s i) (d i) uniformEchoKernel t)).2
    have hEcho99 : volterraEchoLoad uniformEchoKernel (d 99) t = 0 := by
      unfold volterraEchoLoad
      simp [hd99]
    have hNet99 : apparentNetBalance (s 99) (d 99) t = 0 := by
      unfold apparentNetBalance
      simp [hs99, hd99]
    have hRes99 : volterraReserve 0 (s 99) (d 99) uniformEchoKernel t = 0 := by
      unfold volterraReserve apparentReserve
      rw [hNet99, hEcho99]
      ring
    rw [hShift, hRes99, mul_zero, add_zero]
  have hNoEnt : ¬ (∀ d' care, volterraCoreSafeLaw d' care → care = true) :=
    ParamIndep.cannot_entail (law := volterraCoreSafeLaw) hInd
      (d := canonicalSafeVolterraDyn) (v := false) hHolds (v₀ := false) Bool.noConfusion
  exact ⟨hInd, hBoth, hNoEnt⟩

/-- Named Prop master witness bundling all five Volterra and open-carrier boundaries (`Gate 3b`). -/
structure VolterraOpenCarriersMasterWitness : Prop where
  apparent_balance_collapse :
    (∀ t, (5 : ℝ) ≤ apparentReserve 10 (fun _ => 1) (fun _ => 1) t) ∧
    volterraReserve 10 (fun _ => 1) (fun _ => 1) uniformEchoKernel 5 < 5
  markov_truncation_fiber_split :
    ∀ W : ℕ, ∃ t : ℕ, W < t ∧
      FiberSplit (markovWindowProj t W)
        (historyViable 10 5 (tailSupportSupply t W 1) uniformEchoKernel t)
  exp_kernel_safe_window_exact :
    minSafeWindow 1 (1 / 2) 1 (1 / 4) = 3 ∧
    (∀ W : ℕ, 3 ≤ W → (1 : ℝ) * 1 * (1 / 2 : ℝ) ^ W / (1 - 1 / 2) ≤ 1 / 4) ∧
    (∀ W : ℕ, W < 3 → (1 / 4 : ℝ) < (1 : ℝ) * 1 * (1 / 2 : ℝ) ^ W / (1 - 1 / 2))
  open_carrier_split_and_dilution :
    totalCarrierMass
      (splitCarrier canonicalSafeVolterraDyn.coreConfig 0 1 2 (3 / 2) (3 / 2)
        (by norm_num) (by norm_num)) =
      totalCarrierMass canonicalSafeVolterraDyn.coreConfig ∧
    ((3 / 2 : ℝ) < 2)
  prefix_noncertification :
    ∀ T : ℕ, ∀ cert : (ℕ → ℝ × ℝ) → Prop,
      Closed (fun a b => volterraPairPrefix T a = volterraPairPrefix T b) cert →
      ¬ ((∀ tr, eternalVolterraBalanceViable 1 1 uniformEchoKernel tr → cert tr) ∧
         (∀ tr, cert tr → eternalVolterraBalanceViable 1 1 uniformEchoKernel tr))
  evaluative_nonentailment :
    ParamIndep volterraCoreSafeLaw ∧
    volterraCoreSafeLaw canonicalSafeVolterraDyn false ∧
    ¬ (∀ d' care, volterraCoreSafeLaw d' care → care = true)

/-- Master witness theorem unifying Volterra echo collapse, non-Markovian `FiberSplit`,
geometric safe window `W*`, open-carrier split/dilution, `验 ⊭`, and `独 ⊭`. -/
theorem volterra_open_carriers_master_witness : VolterraOpenCarriersMasterWitness where
  apparent_balance_collapse :=
    ⟨apparent_balance_collapse_witness.2.1, apparent_balance_collapse_witness.2.2⟩
  markov_truncation_fiber_split := fun W =>
    nonMarkovian_any_window_fiberSplit_for_unbounded uniformEchoKernel uniformEchoKernel_unbounded W
      (by norm_num) one_pos
  exp_kernel_safe_window_exact := expKernel_safe_window_witness
  open_carrier_split_and_dilution := by
    have hSplit := (splitCarrier_preserves_mass_and_volterra canonicalSafeVolterraDyn.coreConfig
      (p := 0) (c₁ := 1) (c₂ := 2) (w₁ := 3 / 2) (w₂ := 3 / 2)
      (by norm_num) (by norm_num)
      (by simp [canonicalSafeVolterraDyn]) (by simp [canonicalSafeVolterraDyn])
      (by simp [canonicalSafeVolterraDyn]) (by decide)
      (by simp [canonicalSafeVolterraDyn])
      0 (fun _ _ => 0) (fun _ _ => 0) uniformEchoKernel rfl rfl rfl rfl 0).1
    exact ⟨hSplit, by norm_num⟩
  prefix_noncertification := fun T => (volterra_finite_prefix_wall T).2
  evaluative_nonentailment :=
    ⟨volterra_evaluative_nonentailment.1,
      (volterra_evaluative_nonentailment.2.1 false).1,
      volterra_evaluative_nonentailment.2.2⟩

end Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers
