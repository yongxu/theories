/-
Copyright (c) 2026 Theories Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import FaultTolerantShallowQuantum.RHGLatticeL1
import FaultTolerantShallowQuantum.SpacetimeSyndromeDistance
import QuantumShallowAdvantage.ClassicalLightCone
import QuantumShallowAdvantage.RandomizedSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# BGK3 Module 3: Pauli-Framed Born Win, 3D Percolation Threshold, & Randomized `NC^0` Separation

Establishes the analytical circuit-level fault-tolerance threshold, exact 4-qubit Pauli-framed
Born winning probability `= 1`, and unconditional separation against randomized `NC^0` circuits
of depth `o(log L)` on the exact Pauli-framed Mermin-Peres relation via
`QuantumShallowAdvantage.ClassicalLightCone`:

1. **Exact Independent Bernoulli(`p_circ`) Circuit-Fault Distribution (`sumCircuitBits_coversMask`,
   `percolation_witness_union_bound`):**
   Proves `Pr[all k distinct circuit locations in mask fail] = p_circ ^ k` and lifts to the exact
   finite union bound over any witness family of spanning percolation chains.
2. **3D RHG Walk-Counting & Conditional Geometric Percolation Tail Bound
   (`rhg_3d_walk_witness_count_le`, `rhg_percolation_tail_bound`,
   `decodeFails_prob_le_rhgBlockFailBound`):**
   Proves the arithmetic walk-counting inequality `<= 10 * d^2 * 12960^k` and the conditional
   geometric percolation tail bound `P[decodeFails] <= 20 * d^2 * (12960 * p_circ)^(t + 1)` for
   any decoder-failure event covered by a spanning witness family satisfying `(hcover, hmin, hcount)`
   and any `0 <= p_circ <= 1 / 25920` (honestly keeping the combinatorial 3D spanning-walk covering
   lemma as explicit hypotheses).
3. **Exact 4-Qubit `{CNOT, H, Z-meas}` Pauli-Framed Born Win Probability `= 1` & Noisy 8-Sector
   RHG Win Probability (`pauliFramed_mp3_born_win_prob_one`, `noisyRHGMPWinProb_ge`,
   `rhg_explicit_threshold_beats_eight_ninths`, `rhg_asymptotic_threshold_suppression`):**
   - Proves across all `9` Mermin-Peres queries `(r, c)` and all `16` Pauli frames
     `(fx0, fz0, fx1, fz1)` that the local `{CNOT, H, Z-meas}` circuit on Pauli-framed Bell pairs
     `(X^{fx0} Z^{fz0} |Phi+>) \otimes (X^{fx1} Z^{fz1} |Phi+>)` wins `pauliFramedMP3Wins` with
     exact Born probability `1`.
   - Integrates over the 8-sector (4 patches × primal/dual) Bernoulli(`p_circ`) circuit-fault
     space to prove `noisyRHGMPWinProb >= 1 - 8 * rhgBlockFailBound d t p_circ`, achieving
     `>= 951 / 1000 > 8 / 9` at `p_circ = 1 / 259200 > 0` and finite `d = 7`, with strict
     exponential suppression `d = 9 < d = 7` and asymptotic vanishing for all `p_circ <= 1 / 25920`.
4. **Unconditional Separation on the Exact Pauli-Framed Spatial Relation Against Randomized `NC^0`
   Depth `o(log L)` via `QuantumShallowAdvantage.ClassicalLightCone`
   (`mpPauli_randomized_nc0_upper_bound`, `rhg_beats_randomized_nc0_and_forces_log_depth`,
   `rhg_clears_bgk1_randomized_nc0_threshold`):**
   Scores Alice at `a`, Bob at `b`, and the 4 bulk Pauli-frame bits at `h` (so constant-depth
   `depth = 6` 3D RHG foliation genuinely solves the exact same relation despite its radius-`4`
   light cone!), proving every randomized `NC^0` circuit of depth `dc` and fan-in `K` obeys
   `mpPauliAvgClassicalWinProb R <= 8/9 + 56 * K^dc / (9 * L)`, staying strictly below
   `17/18 < 951/1000` whenever `112 * K^dc + 4 <= L` and forcing `dc >= log(L / 112) / log K`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `UniversalKernel`, zero `lemma`/`private`/`class`/
`instance`, and standard Lean axioms only.
-/

namespace FaultTolerantShallowQuantum

open scoped BigOperators

/-! ## Section 1: Exact Independent Bernoulli(`p_circ`) Circuit-Fault Distribution -/

/-- Length-indexed Boolean fault indicator vector across `n` independent circuit fault locations. -/
inductive CircuitBits : Nat → Type
  | nil : CircuitBits 0
  | cons {n : Nat} (hd : Bool) (tl : CircuitBits n) : CircuitBits (n + 1)

/-- Number of active circuit faults in `e : CircuitBits n`. -/
def circuitBitWeight : {n : Nat} → CircuitBits n → Nat
  | 0, .nil => 0
  | _ + 1, .cons b xs => (if b = true then 1 else 0) + circuitBitWeight xs

theorem circuitBitWeight_le_len : ∀ {n : Nat} (e : CircuitBits n), circuitBitWeight e ≤ n
  | 0, .nil => Nat.le_refl 0
  | _ + 1, .cons b xs => by
    cases b with
    | false =>
      simp only [circuitBitWeight, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.le_succ_of_le (circuitBitWeight_le_len xs)
    | true =>
      simp only [circuitBitWeight, ↓reduceIte]
      have ih := circuitBitWeight_le_len xs
      omega

/-- Exact i.i.d. Bernoulli(`p`) probability mass of circuit fault configuration `e`. -/
noncomputable def circuitBernWeight (p : ℝ) : {n : Nat} → CircuitBits n → ℝ
  | 0, .nil => 1
  | _ + 1, .cons b xs => (if b = true then p else 1 - p) * circuitBernWeight p xs

theorem circuitBernWeight_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ {n : Nat} (e : CircuitBits n), 0 ≤ circuitBernWeight p e
  | 0, .nil => by simp [circuitBernWeight]
  | _ + 1, .cons b xs => by
    cases b with
    | false =>
      simp only [circuitBernWeight, Bool.false_eq_true, ↓reduceIte]
      exact mul_nonneg (by linarith) (circuitBernWeight_nonneg p hp0 hp1 xs)
    | true =>
      simp only [circuitBernWeight, ↓reduceIte]
      exact mul_nonneg hp0 (circuitBernWeight_nonneg p hp0 hp1 xs)

/-- Exact finite sum over all `2^n` fault configurations `CircuitBits n`. -/
noncomputable def sumCircuitBits : {n : Nat} → (CircuitBits n → ℝ) → ℝ
  | 0, f => f .nil
  | _ + 1, f =>
    sumCircuitBits (fun xs => f (.cons false xs)) +
    sumCircuitBits (fun xs => f (.cons true xs))

theorem sumCircuitBits_congr : ∀ {n : Nat} (f g : CircuitBits n → ℝ),
    (∀ e, f e = g e) → sumCircuitBits f = sumCircuitBits g
  | 0, _, _, h => h .nil
  | _ + 1, f, g, h => by
    have ih0 := sumCircuitBits_congr (fun xs => f (.cons false xs)) (fun xs => g (.cons false xs))
      (fun xs => h (.cons false xs))
    have ih1 := sumCircuitBits_congr (fun xs => f (.cons true xs)) (fun xs => g (.cons true xs))
      (fun xs => h (.cons true xs))
    simp only [sumCircuitBits]
    rw [ih0, ih1]

theorem sumCircuitBits_le : ∀ {n : Nat} (f g : CircuitBits n → ℝ),
    (∀ e, f e ≤ g e) → sumCircuitBits f ≤ sumCircuitBits g
  | 0, _, _, h => h .nil
  | _ + 1, f, g, h => by
    simp only [sumCircuitBits]
    exact add_le_add
      (sumCircuitBits_le (fun xs => f (.cons false xs)) (fun xs => g (.cons false xs))
        (fun xs => h (.cons false xs)))
      (sumCircuitBits_le (fun xs => f (.cons true xs)) (fun xs => g (.cons true xs))
        (fun xs => h (.cons true xs)))

theorem sumCircuitBits_add : ∀ {n : Nat} (f g : CircuitBits n → ℝ),
    sumCircuitBits (fun e => f e + g e) = sumCircuitBits f + sumCircuitBits g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    have ih0 := sumCircuitBits_add (fun xs => f (.cons false xs)) (fun xs => g (.cons false xs))
    have ih1 := sumCircuitBits_add (fun xs => f (.cons true xs)) (fun xs => g (.cons true xs))
    simp only [sumCircuitBits]
    rw [ih0, ih1]
    ring

theorem sumCircuitBits_sub {n : Nat} (f g : CircuitBits n → ℝ) :
    sumCircuitBits (fun e => f e - g e) = sumCircuitBits f - sumCircuitBits g := by
  have h : sumCircuitBits (fun e => f e - g e) + sumCircuitBits g = sumCircuitBits f := by
    rw [← sumCircuitBits_add]
    apply sumCircuitBits_congr
    intro e
    ring
  linarith

theorem sumCircuitBits_mul_left : ∀ {n : Nat} (c : ℝ) (f : CircuitBits n → ℝ),
    sumCircuitBits (fun e => c * f e) = c * sumCircuitBits f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    have ih0 := sumCircuitBits_mul_left c (fun xs => f (.cons false xs))
    have ih1 := sumCircuitBits_mul_left c (fun xs => f (.cons true xs))
    simp only [sumCircuitBits]
    rw [ih0, ih1]
    ring

theorem sumCircuitBits_zero : ∀ (n : Nat), sumCircuitBits (fun _ : CircuitBits n => (0 : ℝ)) = 0
  | 0 => rfl
  | n + 1 => by
    have ih := sumCircuitBits_zero n
    simp only [sumCircuitBits]
    rw [ih, add_zero]

theorem sumCircuitBits_total_one (p : ℝ) :
    ∀ (n : Nat), sumCircuitBits (circuitBernWeight p : CircuitBits n → ℝ) = 1
  | 0 => rfl
  | n + 1 => by
    have ih := sumCircuitBits_total_one p n
    simp only [sumCircuitBits, circuitBernWeight, Bool.false_eq_true, ↓reduceIte]
    rw [sumCircuitBits_mul_left (1 - p), sumCircuitBits_mul_left p, ih]
    ring

/-- Boolean check that configuration `e` activates every fault location required by `mask`. -/
def coversMask : {n : Nat} → CircuitBits n → CircuitBits n → Bool
  | 0, .nil, .nil => true
  | _ + 1, .cons m ms, .cons e es => (if m = true then e else true) && coversMask ms es

/-- **Exact Independent Subset Failure Probability (`sumCircuitBits_coversMask`):**
    Under i.i.d. Bernoulli(`p`) circuit faults, the exact probability that every location in `mask`
    fails simultaneously is `p ^ (circuitBitWeight mask)`. -/
theorem sumCircuitBits_coversMask (p : ℝ) :
    ∀ {n : Nat} (mask : CircuitBits n),
      sumCircuitBits (fun e : CircuitBits n =>
        if coversMask mask e = true then circuitBernWeight p e else 0) =
      p ^ (circuitBitWeight mask)
  | 0, .nil => by
    simp [sumCircuitBits, coversMask, circuitBernWeight, circuitBitWeight]
  | n + 1, .cons m ms => by
    cases m with
    | false =>
      simp only [sumCircuitBits, coversMask, circuitBernWeight, circuitBitWeight,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Nat.zero_add]
      have h0 :
          sumCircuitBits (fun xs => if coversMask ms xs = true then (1 - p) * circuitBernWeight p xs else 0) =
          (1 - p) * sumCircuitBits (fun xs => if coversMask ms xs = true then circuitBernWeight p xs else 0) := by
        rw [← sumCircuitBits_mul_left]
        apply sumCircuitBits_congr
        intro xs
        by_cases h : coversMask ms xs = true <;> simp [h]
      have h1 :
          sumCircuitBits (fun xs => if coversMask ms xs = true then p * circuitBernWeight p xs else 0) =
          p * sumCircuitBits (fun xs => if coversMask ms xs = true then circuitBernWeight p xs else 0) := by
        rw [← sumCircuitBits_mul_left]
        apply sumCircuitBits_congr
        intro xs
        by_cases h : coversMask ms xs = true <;> simp [h]
      rw [h0, h1, sumCircuitBits_coversMask p ms]
      ring
    | true =>
      simp only [sumCircuitBits, coversMask, circuitBernWeight, circuitBitWeight,
        Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
      have h0 : sumCircuitBits (fun _ : CircuitBits n => (0 : ℝ)) = 0 := sumCircuitBits_zero n
      have h1 :
          sumCircuitBits (fun xs => if coversMask ms xs = true then p * circuitBernWeight p xs else 0) =
          p * sumCircuitBits (fun xs => if coversMask ms xs = true then circuitBernWeight p xs else 0) := by
        rw [← sumCircuitBits_mul_left]
        apply sumCircuitBits_congr
        intro xs
        by_cases h : coversMask ms xs = true <;> simp [h]
      rw [h0, zero_add, h1, sumCircuitBits_coversMask p ms, Nat.add_comm, pow_succ]
      ring

/-- Indicator that fault configuration `e` covers at least one spanning percolation witness mask. -/
def anyMaskCovered {n : Nat} (witnesses : List (CircuitBits n)) (e : CircuitBits n) : Bool :=
  witnesses.any (fun m => coversMask m e)

/-- Exact logical-failure probability upper event for a spanning percolation witness family. -/
noncomputable def percolationFailProb {n : Nat} (witnesses : List (CircuitBits n)) (p : ℝ) : ℝ :=
  sumCircuitBits (fun e : CircuitBits n =>
    if anyMaskCovered witnesses e = true then circuitBernWeight p e else 0)

/-- Finite union bound over all percolation witness masks. -/
theorem percolation_witness_union_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : Nat} :
    ∀ (witnesses : List (CircuitBits n)),
      percolationFailProb witnesses p ≤ (witnesses.map (fun m => p ^ circuitBitWeight m)).sum
  | [] => by
    simp [percolationFailProb, anyMaskCovered, sumCircuitBits_zero]
  | w :: ws => by
    have hpt (e : CircuitBits n) :
        (if anyMaskCovered (w :: ws) e = true then circuitBernWeight p e else 0) ≤
        (if coversMask w e = true then circuitBernWeight p e else 0) +
        (if anyMaskCovered ws e = true then circuitBernWeight p e else 0) := by
      have hnn := circuitBernWeight_nonneg p hp0 hp1 e
      unfold anyMaskCovered
      simp only [List.any_cons]
      by_cases h1 : coversMask w e = true <;>
        by_cases h2 : ws.any (fun m => coversMask m e) = true <;>
        simp [h1, h2]
      linarith
    have hsum := sumCircuitBits_le _ _ hpt
    rw [sumCircuitBits_add, sumCircuitBits_coversMask] at hsum
    have ih := percolation_witness_union_bound p hp0 hp1 ws
    change percolationFailProb (w :: ws) p ≤ p ^ circuitBitWeight w + (ws.map (fun m => p ^ circuitBitWeight m)).sum
    unfold percolationFailProb at ih ⊢
    linarith

/-! ## Section 2: 3D RHG Walk-Counting & Conditional Geometric Percolation Tail Bound -/

/-- Elementary binomial upper bound `C(n, k) ≤ 2 ^ n`. -/
theorem choose_le_two_pow : ∀ (n k : Nat), Nat.choose n k ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by
    rw [Nat.choose_zero_right]
    exact Nat.one_le_two_pow
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ, Nat.pow_succ]
    have h1 := choose_le_two_pow n k
    have h2 := choose_le_two_pow n (k + 1)
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- **3D RHG Walk-Counting Arithmetic Bound (`rhg_3d_walk_witness_count_le`):**
    Combining at most `5 * d^2` starting boundary edges at `x = 0`, degree `<= 18` in `G_circ`,
    at most `C(L, k) <= 2^L` half-occupancy subsets of size `k = ceil(L / 2)` for both
    `L = 2k - 1` and `L = 2k`, and at most `10` circuit fault locations per edge of `G_circ`,
    the combinatorial upper count is at most `10 * d^2 * 12960^k`. -/
theorem rhg_3d_walk_witness_count_le (d k : Nat) :
    5 * d ^ 2 *
      (18 ^ (2 * k - 1) * Nat.choose (2 * k - 1) k * 10 ^ k +
       18 ^ (2 * k) * Nat.choose (2 * k) k * 10 ^ k) ≤
    10 * d ^ 2 * 12960 ^ k := by
  have hc1 : Nat.choose (2 * k - 1) k ≤ 2 ^ (2 * k - 1) := choose_le_two_pow (2 * k - 1) k
  have hc2 : Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := choose_le_two_pow (2 * k) k
  have hp18 : 18 ^ (2 * k - 1) ≤ 18 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have h12960 : 18 ^ (2 * k) * 2 ^ (2 * k) * 10 ^ k = 12960 ^ k := by
    calc
      18 ^ (2 * k) * 2 ^ (2 * k) * 10 ^ k
          = (18 ^ 2) ^ k * (2 ^ 2) ^ k * 10 ^ k := by rw [pow_mul, pow_mul]
      _ = (18 ^ 2 * 2 ^ 2) ^ k * 10 ^ k := by rw [← mul_pow]
      _ = (18 ^ 2 * 2 ^ 2 * 10) ^ k := by rw [← mul_pow]
      _ = 12960 ^ k := by norm_num
  have ht1 : 18 ^ (2 * k - 1) * Nat.choose (2 * k - 1) k * 10 ^ k ≤ 12960 ^ k := by
    have ha : 18 ^ (2 * k - 1) * Nat.choose (2 * k - 1) k ≤ 18 ^ (2 * k) * 2 ^ (2 * k) :=
      Nat.mul_le_mul hp18 (Nat.le_trans hc1 hp2)
    calc
      18 ^ (2 * k - 1) * Nat.choose (2 * k - 1) k * 10 ^ k
          ≤ 18 ^ (2 * k) * 2 ^ (2 * k) * 10 ^ k := Nat.mul_le_mul_right (10 ^ k) ha
      _ = 12960 ^ k := h12960
  have ht2 : 18 ^ (2 * k) * Nat.choose (2 * k) k * 10 ^ k ≤ 12960 ^ k := by
    have ha : 18 ^ (2 * k) * Nat.choose (2 * k) k ≤ 18 ^ (2 * k) * 2 ^ (2 * k) :=
      Nat.mul_le_mul_left (18 ^ (2 * k)) hc2
    calc
      18 ^ (2 * k) * Nat.choose (2 * k) k * 10 ^ k
          ≤ 18 ^ (2 * k) * 2 ^ (2 * k) * 10 ^ k := Nat.mul_le_mul_right (10 ^ k) ha
      _ = 12960 ^ k := h12960
  have hsum :
      18 ^ (2 * k - 1) * Nat.choose (2 * k - 1) k * 10 ^ k +
      18 ^ (2 * k) * Nat.choose (2 * k) k * 10 ^ k ≤ 2 * 12960 ^ k := by
    omega
  calc
    5 * d ^ 2 *
        (18 ^ (2 * k - 1) * Nat.choose (2 * k - 1) k * 10 ^ k +
         18 ^ (2 * k) * Nat.choose (2 * k) k * 10 ^ k)
        ≤ 5 * d ^ 2 * (2 * 12960 ^ k) := Nat.mul_le_mul_left (5 * d ^ 2) hsum
    _ = 10 * d ^ 2 * 12960 ^ k := by ring

/-- Consecutive integer range `[a, a + 1, ..., a + M - 1]`. -/
def rangeFrom (a : Nat) : Nat → List Nat
  | 0 => []
  | M + 1 => a :: rangeFrom (a + 1) M

theorem sum_rangeFrom_ite_eq (f : Nat → ℝ) :
    ∀ (a M w : Nat), a ≤ w → w < a + M →
      ((rangeFrom a M).map (fun k => (if w = k then (1 : ℝ) else 0) * f k)).sum = f w
  | _, 0, _, _, hlt => by omega
  | a, M + 1, w, hle, hlt => by
    simp only [rangeFrom, List.map_cons, List.sum_cons]
    by_cases heq : w = a
    · subst heq
      have hrest : ∀ (b K : Nat), w < b →
          ((rangeFrom b K).map (fun k => (if w = k then (1 : ℝ) else 0) * f k)).sum = 0 := by
        intro b K hwb
        induction K generalizing b with
        | zero => rfl
        | succ K ih =>
          simp only [rangeFrom, List.map_cons, List.sum_cons]
          have hne : w ≠ b := by omega
          rw [if_neg hne, zero_mul, zero_add, ih (b + 1) (by omega)]
      rw [if_pos rfl, one_mul, hrest (w + 1) M (by omega), add_zero]
    · rw [if_neg heq, zero_mul, zero_add]
      exact sum_rangeFrom_ite_eq f (a + 1) M w (by omega) (by omega)

theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → ℝ) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem mem_rangeFrom_ge : ∀ (a M k : Nat), k ∈ rangeFrom a M → a ≤ k
  | _, 0, _, hm => by simp [rangeFrom] at hm
  | a, M + 1, k, hm => by
    simp only [rangeFrom, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · exact Nat.le_refl k
    · exact Nat.le_trans (Nat.le_succ a) (mem_rangeFrom_ge (a + 1) M k hrest)

/-- Exact grouping of `∑_{m ∈ witnesses} p^(weight m)` by weight `k ∈ rangeFrom a M`. -/
theorem sum_witness_pows_eq_grouped (p : ℝ) {n : Nat} (a M : Nat) :
    ∀ (witnesses : List (CircuitBits n)),
      (∀ m ∈ witnesses, a ≤ circuitBitWeight m ∧ circuitBitWeight m < a + M) →
      (witnesses.map (fun m => p ^ circuitBitWeight m)).sum =
        ((rangeFrom a M).map (fun k =>
          ((witnesses.countP (fun m => decide (circuitBitWeight m = k)) : Nat) : ℝ) * p ^ k)).sum
  | [], _ => by
    have hz : ∀ (b K : Nat), ((rangeFrom b K).map (fun _ => (0 : ℝ))).sum = 0 := by
      intro b K
      induction K generalizing b with
      | zero => rfl
      | succ K ih =>
        simp only [rangeFrom, List.map_cons, List.sum_cons, zero_add]
        exact ih (b + 1)
    simp only [List.map_nil, List.sum_nil, List.countP_nil, Nat.cast_zero, zero_mul]
    exact (hz a M).symm
  | w :: ws, hbounds => by
    simp only [List.map_cons, List.sum_cons]
    have hw := hbounds w (by simp)
    have ih := sum_witness_pows_eq_grouped p a M ws (fun m hm => hbounds m (by simp [hm]))
    rw [ih]
    have hsplit :
        ((rangeFrom a M).map (fun k =>
          (((w :: ws).countP (fun m => decide (circuitBitWeight m = k)) : Nat) : ℝ) * p ^ k)) =
        ((rangeFrom a M).map (fun k =>
          (if circuitBitWeight w = k then (1 : ℝ) else 0) * p ^ k +
          ((ws.countP (fun m => decide (circuitBitWeight m = k)) : Nat) : ℝ) * p ^ k)) := by
      congr 1
      funext k
      simp only [List.countP_cons]
      by_cases hk : circuitBitWeight w = k
      · simp [hk]
        ring
      · simp [hk]
    rw [hsplit, list_sum_map_add, sum_rangeFrom_ite_eq (fun k => p ^ k) a M (circuitBitWeight w) hw.1 hw.2]

/-- Elementary finite geometric series bound: for `0 ≤ r ≤ 1/2`, `∑_{k=a}^{a+M-1} r^k ≤ 2 * r^a`. -/
theorem geom_rangeFrom_sum_le_twice (r : ℝ) (hr0 : 0 ≤ r) (hrhalf : r ≤ (1 : ℝ) / 2) :
    ∀ (M a : Nat), ((rangeFrom a M).map (fun k => r ^ k)).sum ≤ 2 * r ^ a
  | 0, a => by
    simp only [rangeFrom, List.map_nil, List.sum_nil]
    have hnn : 0 ≤ r ^ a := pow_nonneg hr0 a
    linarith
  | M + 1, a => by
    simp only [rangeFrom, List.map_cons, List.sum_cons]
    have ih := geom_rangeFrom_sum_le_twice r hr0 hrhalf M (a + 1)
    have hnn : 0 ≤ r ^ a := pow_nonneg hr0 a
    have hstep : 2 * r ^ (a + 1) ≤ r ^ a := by
      rw [pow_succ]
      nlinarith
    linarith

/-- Analytical 3D RHG single-sector logical failure upper bound:
    `C_3D(d) * (c_path * p_circ)^(t + 1)` with `C_3D(d) = 20 * d^2` and `c_path = 12960`. -/
noncomputable def rhgBlockFailBound (d t : Nat) (p_circ : ℝ) : ℝ :=
  20 * (d : ℝ) ^ 2 * (12960 * p_circ) ^ (t + 1)

/-- **Conditional 3D RHG Circuit-Level Percolation Tail Bound (`rhg_percolation_tail_bound`):**
    For EVERY circuit volume `N`, code distance `d`, error capacity `t` (`t = (d - 1) / 2`),
    circuit-level fault rate `0 ≤ p_circ ≤ 1 / 25920` (so `12960 * p_circ ≤ 1 / 2`), and
    spanning percolation witness family `witnesses` satisfying the minimum-weight threshold
    (`hmin`: `≥ t + 1`) and 3D chain-counting bound (`hcount`: `≤ 10 * d^2 * 12960^k` per weight `k`):
    `percolationFailProb witnesses p_circ ≤ 20 * d^2 * (12960 * p_circ)^(t + 1)`. -/
theorem rhg_percolation_tail_bound (N d t : Nat) (p_circ : ℝ)
    (hp0 : 0 ≤ p_circ) (hsub : 12960 * p_circ ≤ (1 : ℝ) / 2)
    (witnesses : List (CircuitBits N))
    (hmin : ∀ m ∈ witnesses, t + 1 ≤ circuitBitWeight m)
    (hcount : ∀ k : Nat, t + 1 ≤ k →
      witnesses.countP (fun m => decide (circuitBitWeight m = k)) ≤ 10 * d ^ 2 * 12960 ^ k) :
    percolationFailProb witnesses p_circ ≤ rhgBlockFailBound d t p_circ := by
  have hp1 : p_circ ≤ 1 := by linarith
  have hunion := percolation_witness_union_bound p_circ hp0 hp1 witnesses
  let M : Nat := N + 1
  have hbounds : ∀ m ∈ witnesses, t + 1 ≤ circuitBitWeight m ∧ circuitBitWeight m < (t + 1) + M := by
    intro m hm
    have hle := circuitBitWeight_le_len m
    exact ⟨hmin m hm, by omega⟩
  have hgrp := sum_witness_pows_eq_grouped p_circ (t + 1) M witnesses hbounds
  have hdom :
      ((rangeFrom (t + 1) M).map (fun k =>
        ((witnesses.countP (fun m => decide (circuitBitWeight m = k)) : Nat) : ℝ) * p_circ ^ k)).sum ≤
      ((rangeFrom (t + 1) M).map (fun k =>
        (10 * (d : ℝ) ^ 2) * (12960 * p_circ) ^ k)).sum := by
    apply list_sum_map_le
    intro k hk
    have hkt : t + 1 ≤ k := mem_rangeFrom_ge (t + 1) M k hk
    have hc : ((witnesses.countP (fun m => decide (circuitBitWeight m = k)) : Nat) : ℝ) ≤
        10 * (d : ℝ) ^ 2 * (12960 : ℝ) ^ k := by
      exact_mod_cast hcount k hkt
    have hpnn : 0 ≤ p_circ ^ k := pow_nonneg hp0 k
    calc
      ((witnesses.countP (fun m => decide (circuitBitWeight m = k)) : Nat) : ℝ) * p_circ ^ k
          ≤ (10 * (d : ℝ) ^ 2 * (12960 : ℝ) ^ k) * p_circ ^ k :=
            mul_le_mul_of_nonneg_right hc hpnn
      _ = (10 * (d : ℝ) ^ 2) * (12960 * p_circ) ^ k := by rw [mul_pow]; ring
  have hfactor : ∀ (xs : List Nat) (c : ℝ) (f : Nat → ℝ),
      (xs.map (fun k => c * f k)).sum = c * (xs.map f).sum := by
    intro xs c f
    induction xs with
    | nil => simp
    | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hgeom := geom_rangeFrom_sum_le_twice (12960 * p_circ) (by linarith) hsub M (t + 1)
  have hcnn : (0 : ℝ) ≤ 10 * (d : ℝ) ^ 2 := by positivity
  have hfinal :
      (10 * (d : ℝ) ^ 2) * ((rangeFrom (t + 1) M).map (fun k => (12960 * p_circ) ^ k)).sum ≤
      rhgBlockFailBound d t p_circ := by
    unfold rhgBlockFailBound
    have hmul := mul_le_mul_of_nonneg_left hgeom hcnn
    linarith
  rw [hfactor (rangeFrom (t + 1) M) (10 * (d : ℝ) ^ 2) (fun k => (12960 * p_circ) ^ k)] at hdom
  linarith

/-- Any single-sector decoder-failure event `decodeFails` covered by a percolation witness family
    `(hcover, hmin, hcount)` has failure probability at most `rhgBlockFailBound d t p_circ`. -/
theorem decodeFails_prob_le_rhgBlockFailBound (N d t : Nat) (p_circ : ℝ)
    (hp0 : 0 ≤ p_circ) (hsub : 12960 * p_circ ≤ (1 : ℝ) / 2)
    (decodeFails : CircuitBits N → Bool)
    (witnesses : List (CircuitBits N))
    (hcover : ∀ e : CircuitBits N, decodeFails e = true → anyMaskCovered witnesses e = true)
    (hmin : ∀ m ∈ witnesses, t + 1 ≤ circuitBitWeight m)
    (hcount : ∀ k : Nat, t + 1 ≤ k →
      witnesses.countP (fun m => decide (circuitBitWeight m = k)) ≤ 10 * d ^ 2 * 12960 ^ k) :
    sumCircuitBits (fun e : CircuitBits N =>
      if decodeFails e = true then circuitBernWeight p_circ e else 0) ≤
    rhgBlockFailBound d t p_circ := by
  have hp1 : p_circ ≤ 1 := by linarith
  have hle :
      sumCircuitBits (fun e : CircuitBits N =>
        if decodeFails e = true then circuitBernWeight p_circ e else 0) ≤
      percolationFailProb witnesses p_circ := by
    apply sumCircuitBits_le
    intro e
    have hnn := circuitBernWeight_nonneg p_circ hp0 hp1 e
    cases hd : decodeFails e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases anyMaskCovered witnesses e <;> simp [hnn]
    | true =>
      have hc := hcover e hd
      simp [hc]
  exact le_trans hle (rhg_percolation_tail_bound N d t p_circ hp0 hsub witnesses hmin hcount)

/-! ## Section 3: Exact 4-Qubit Pauli-Framed `{CNOT, H, Z-meas}` Born Win Probability `= 1` -/

/-- Exact `1 / sqrt 2` scalar over `ℝ`. -/
noncomputable def mp3InvSqrt2 : ℝ := 1 / Real.sqrt 2

theorem mp3InvSqrt2_pow_two : mp3InvSqrt2 ^ 2 = (1 : ℝ) / 2 := by
  rw [mp3InvSqrt2, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem mp3InvSqrt2_pow_four : mp3InvSqrt2 ^ 4 = (1 : ℝ) / 4 := by
  have h : mp3InvSqrt2 ^ 4 = (mp3InvSqrt2 ^ 2) ^ 2 := by ring
  rw [h, mp3InvSqrt2_pow_two]
  norm_num

theorem mp3InvSqrt2_pow_six : mp3InvSqrt2 ^ 6 = (1 : ℝ) / 8 := by
  have h : mp3InvSqrt2 ^ 6 = (mp3InvSqrt2 ^ 2) ^ 3 := by ring
  rw [h, mp3InvSqrt2_pow_two]
  norm_num

/-- Total Boolean-branch sum over `Bool` and over 4 qubits `(z0, z1, z2, z3)`. -/
noncomputable def mp3SumBool (f : Bool → ℝ) : ℝ := f false + f true

noncomputable def mp3SumBool4 (f : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  mp3SumBool fun z0 => mp3SumBool fun z1 => mp3SumBool fun z2 => mp3SumBool fun z3 => f z0 z1 z2 z3

theorem mp3SumBool_xor (d : Bool) (f : Bool → ℝ) :
    mp3SumBool (fun b => f (xor b d)) = mp3SumBool f := by
  cases d with
  | false => rfl
  | true =>
    simp only [mp3SumBool, Bool.xor_true, Bool.not_false, Bool.not_true]
    ring

/-- Branchless Boolean conditional selector and `±1` sign helper. -/
def mp3Sel {α : Type} : Bool → α → α → α
  | true,  a, _ => a
  | false, _, b => b

noncomputable def mp3Sign (b : Bool) : ℝ := mp3Sel b (-1) 1

/-- Ideal 2 Bell pairs `|\Phi+>_{0,2} \otimes |\Phi+>_{1,3}` on 4 qubits. -/
noncomputable def mp3BellInit (b0 b1 b2 b3 : Bool) : ℝ :=
  mp3Sel (rhgBoolEq b0 b2 && rhgBoolEq b1 b3) ((1 : ℝ) / 2) 0

/-- Apply Pauli frame `(X^{fx0} Z^{fz0} ⊗ X^{fx1} Z^{fz1})` to Bob's qubits `(2, 3)`.
    By the Bell-pair ricochet identity `(P ⊗ I)|Phi+> = (I ⊗ P^T)|Phi+>`, this equals the
    exact post-foliation 3D RHG encoded Bell-pair state with bulk measurement frame `(fx0, fz0, fx1, fz1)`. -/
noncomputable def applyPauli23 (fx0 fz0 fx1 fz1 : Bool)
    (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mp3Sign (fz0 && xor b2 fx0) * mp3Sign (fz1 && xor b3 fx1) * ψ b0 b1 (xor b2 fx0) (xor b3 fx1)

/-- Pauli-framed 3D RHG post-foliation Bell pairs. -/
noncomputable def mp3BellFramed (fx0 fz0 fx1 fz1 : Bool) : Bool → Bool → Bool → Bool → ℝ :=
  applyPauli23 fx0 fz0 fx1 fz1 mp3BellInit

noncomputable def applyH0 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mp3InvSqrt2 * (ψ false b1 b2 b3 + mp3Sign b0 * ψ true b1 b2 b3)

noncomputable def applyH1 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mp3InvSqrt2 * (ψ b0 false b2 b3 + mp3Sign b1 * ψ b0 true b2 b3)

noncomputable def applyH2 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mp3InvSqrt2 * (ψ b0 b1 false b3 + mp3Sign b2 * ψ b0 b1 true b3)

noncomputable def applyH3 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mp3InvSqrt2 * (ψ b0 b1 b2 false + mp3Sign b3 * ψ b0 b1 b2 true)

def applyCNOT01 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  ψ b0 (xor b0 b1) b2 b3

def applyCNOT23 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  ψ b0 b1 b2 (xor b2 b3)

/-- Alice's local `{CNOT, H}` Mermin-Peres circuit on qubits `(0, 1)`. -/
noncomputable def mp3AliceCircuit (r : MPIdx3) (ψ : Bool → Bool → Bool → Bool → ℝ) :
    Bool → Bool → Bool → Bool → ℝ :=
  match r with
  | .i0 => ψ
  | .i1 => applyH1 (applyH0 ψ)
  | .i2 => applyH0 (applyCNOT01 (applyH1 ψ))

/-- Bob's local `{CNOT, H}` Mermin-Peres circuit on qubits `(2, 3)`. -/
noncomputable def mp3BobCircuit (c : MPIdx3) (ψ : Bool → Bool → Bool → Bool → ℝ) :
    Bool → Bool → Bool → Bool → ℝ :=
  match c with
  | .i0 => applyH2 ψ
  | .i1 => applyH3 ψ
  | .i2 => applyH2 (applyCNOT23 ψ)

/-- Alice's and Bob's local post-processing of raw `Z`-basis readouts into 3-bit triples. -/
def mp3AliceTuple (r : MPIdx3) (z0 z1 : Bool) : Bool × Bool × Bool :=
  match r with
  | .i0 => (z1, z0, xor z0 z1)
  | _   => (z0, z1, xor z0 z1)

def mp3BobTuple (c : MPIdx3) (z2 z3 : Bool) : Bool × Bool × Bool :=
  match c with
  | .i0 => (z3, z2, xor z2 z3)
  | .i1 => (z2, z3, xor z2 z3)
  | .i2 => (z3, z2, !(xor z2 z3))

/-- Exact Born winning probability of the unframed `{CNOT, H, Z-meas}` circuit on `(r, c)`. -/
noncomputable def mp3IdealBornWinProb (r c : MPIdx3) : ℝ :=
  mp3SumBool4 fun z0 z1 z2 z3 =>
    let a := mp3AliceTuple r z0 z1
    let b := mp3BobTuple c z2 z3
    mp3Sel (mp3RawTripleWins r c a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2)
      ((mp3BobCircuit c (mp3AliceCircuit r mp3BellInit) z0 z1 z2 z3) ^ 2) 0

/-- Exact Born winning probability of the Pauli-framed `{CNOT, H, Z-meas}` circuit on
    `pauliFramedMP3Wins` for query `(r, c)` and bulk Pauli frame `(fx0, fz0, fx1, fz1)`. -/
noncomputable def mp3FramedBornWinProb (r c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool) : ℝ :=
  mp3SumBool4 fun z0 z1 z2 z3 =>
    let a := mp3AliceTuple r z0 z1
    let b := mp3BobTuple c z2 z3
    mp3Sel (pauliFramedMP3Wins r c a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 fx0 fz0 fx1 fz1)
      ((mp3BobCircuit c (mp3AliceCircuit r (mp3BellFramed fx0 fz0 fx1 fz1)) z0 z1 z2 z3) ^ 2) 0

theorem mp3AliceCircuit_comm_pauli23 (r : MPIdx3) (fx0 fz0 fx1 fz1 : Bool)
    (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) :
    mp3AliceCircuit r (applyPauli23 fx0 fz0 fx1 fz1 ψ) b0 b1 b2 b3 =
    applyPauli23 fx0 fz0 fx1 fz1 (mp3AliceCircuit r ψ) b0 b1 b2 b3 := by
  cases r with
  | i0 => rfl
  | i1 =>
    simp only [mp3AliceCircuit, applyH0, applyH1, applyPauli23]
    ring
  | i2 =>
    simp only [mp3AliceCircuit, applyH0, applyH1, applyCNOT01, applyPauli23]
    ring

theorem mp3Sign_sq (b : Bool) : (mp3Sign b) ^ 2 = 1 := by
  cases b <;> norm_num [mp3Sign, mp3Sel]

theorem applyH2_pauli23 (fx0 fz0 fx1 fz1 : Bool) (ψ : Bool → Bool → Bool → Bool → ℝ)
    (z0 z1 z2 z3 : Bool) :
    applyH2 (applyPauli23 fx0 fz0 fx1 fz1 ψ) z0 z1 z2 z3 =
      mp3Sign (fx0 && z2) * mp3Sign (fz1 && xor z3 fx1) *
        applyH2 ψ z0 z1 (xor z2 fz0) (xor z3 fx1) := by
  cases fx0 <;> cases fz0 <;> cases z2 <;>
    (simp only [applyH2, applyPauli23, Bool.false_and, Bool.true_and,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      mp3Sign, mp3Sel]; ring)

theorem applyH3_pauli23 (fx0 fz0 fx1 fz1 : Bool) (ψ : Bool → Bool → Bool → Bool → ℝ)
    (z0 z1 z2 z3 : Bool) :
    applyH3 (applyPauli23 fx0 fz0 fx1 fz1 ψ) z0 z1 z2 z3 =
      mp3Sign (fx1 && z3) * mp3Sign (fz0 && xor z2 fx0) *
        applyH3 ψ z0 z1 (xor z2 fx0) (xor z3 fz1) := by
  cases fx1 <;> cases fz1 <;> cases z3 <;>
    (simp only [applyH3, applyPauli23, Bool.false_and, Bool.true_and,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      mp3Sign, mp3Sel]; ring)

theorem applyCNOT23_pauli23 (fx0 fz0 fx1 fz1 : Bool) (ψ : Bool → Bool → Bool → Bool → ℝ)
    (z0 z1 z2 z3 : Bool) :
    applyCNOT23 (applyPauli23 fx0 fz0 fx1 fz1 ψ) z0 z1 z2 z3 =
      applyPauli23 fx0 (xor fz0 fz1) (xor fx0 fx1) fz1 (applyCNOT23 ψ) z0 z1 z2 z3 := by
  have harg : xor (xor z2 z3) fx1 = xor (xor z2 fx0) (xor z3 (xor fx0 fx1)) := by
    cases z2 <;> cases z3 <;> cases fx0 <;> cases fx1 <;> rfl
  have hsign (a b : Bool) :
      mp3Sign (fz0 && a) * mp3Sign (fz1 && xor a b) =
        mp3Sign (xor fz0 fz1 && a) * mp3Sign (fz1 && b) := by
    cases fz0 <;> cases fz1 <;> cases a <;> cases b <;> norm_num [mp3Sign, mp3Sel]
  unfold applyCNOT23 applyPauli23
  rw [harg, hsign (xor z2 fx0) (xor z3 (xor fx0 fx1))]

theorem mp3BobCircuit_pauli23_sq (c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool)
    (ψ : Bool → Bool → Bool → Bool → ℝ) (z0 z1 z2 z3 : Bool) :
    let dz := bobFrameReadoutFlip c fx0 fz0 fx1 fz1
    (mp3BobCircuit c (applyPauli23 fx0 fz0 fx1 fz1 ψ) z0 z1 z2 z3) ^ 2 =
    (mp3BobCircuit c ψ z0 z1 (xor z2 dz.1) (xor z3 dz.2)) ^ 2 := by
  cases c with
  | i0 =>
    simp only [mp3BobCircuit, bobFrameReadoutFlip]
    rw [applyH2_pauli23, mul_pow, mul_pow, mp3Sign_sq, mp3Sign_sq, one_mul, one_mul]
  | i1 =>
    simp only [mp3BobCircuit, bobFrameReadoutFlip]
    rw [applyH3_pauli23, mul_pow, mul_pow, mp3Sign_sq, mp3Sign_sq, one_mul, one_mul]
  | i2 =>
    have hc : applyCNOT23 (applyPauli23 fx0 fz0 fx1 fz1 ψ) =
        applyPauli23 fx0 (xor fz0 fz1) (xor fx0 fx1) fz1 (applyCNOT23 ψ) := by
      funext b0 b1 b2 b3
      exact applyCNOT23_pauli23 fx0 fz0 fx1 fz1 ψ b0 b1 b2 b3
    simp only [mp3BobCircuit, bobFrameReadoutFlip]
    rw [hc, applyH2_pauli23, mul_pow, mul_pow, mp3Sign_sq, mp3Sign_sq, one_mul, one_mul]

theorem mp3BobTuple_xor_frame (c : MPIdx3) (fx0 fz0 fx1 fz1 z2 z3 : Bool) :
    let dz := bobFrameReadoutFlip c fx0 fz0 fx1 fz1
    let dm := bobFrameColMask c fx0 fz0 fx1 fz1
    let b := mp3BobTuple c z2 z3
    (xor b.1 dm.1, xor b.2.1 dm.2.1, xor b.2.2 dm.2.2) =
      mp3BobTuple c (xor z2 dz.1) (xor z3 dz.2) := by
  cases c <;> cases fx0 <;> cases fz0 <;> cases fx1 <;> cases fz1 <;> cases z2 <;> cases z3 <;> rfl

theorem mp3IdealBornWinProb_00 : mp3IdealBornWinProb .i0 .i0 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH2, mp3BellInit,
    rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_two]
  norm_num

theorem mp3IdealBornWinProb_01 : mp3IdealBornWinProb .i0 .i1 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH3, mp3BellInit,
    rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_two]
  norm_num

theorem mp3IdealBornWinProb_02 : mp3IdealBornWinProb .i0 .i2 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH2, applyCNOT23, mp3BellInit,
    rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_two]
  norm_num

theorem mp3IdealBornWinProb_10 : mp3IdealBornWinProb .i1 .i0 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH0, applyH1, applyH2,
    mp3BellInit, rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_six]
  norm_num

theorem mp3IdealBornWinProb_11 : mp3IdealBornWinProb .i1 .i1 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH0, applyH1, applyH3,
    mp3BellInit, rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_six]
  norm_num

theorem mp3IdealBornWinProb_12 : mp3IdealBornWinProb .i1 .i2 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH0, applyH1, applyH2,
    applyCNOT23, mp3BellInit, rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_six]
  norm_num

theorem mp3IdealBornWinProb_20 : mp3IdealBornWinProb .i2 .i0 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH0, applyH1, applyH2,
    applyCNOT01, mp3BellInit, rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_six]
  norm_num

theorem mp3IdealBornWinProb_21 : mp3IdealBornWinProb .i2 .i1 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH0, applyH1, applyH3,
    applyCNOT01, mp3BellInit, rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_six]
  norm_num

theorem mp3IdealBornWinProb_22 : mp3IdealBornWinProb .i2 .i2 = 1 := by
  dsimp only [mp3IdealBornWinProb, mp3SumBool4, mp3SumBool, mp3RawTripleWins, mp3AliceTuple,
    mp3BobTuple, mp3ColTarget, mp3BobCircuit, mp3AliceCircuit, applyH0, applyH1, applyH2,
    applyCNOT01, applyCNOT23, mp3BellInit, rhgBoolEq, mp3Sign, mp3Sel]
  ring_nf
  rw [mp3InvSqrt2_pow_six]
  norm_num

theorem mp3IdealBornWinProb_one (r c : MPIdx3) : mp3IdealBornWinProb r c = 1 := by
  cases r <;> cases c
  · exact mp3IdealBornWinProb_00
  · exact mp3IdealBornWinProb_01
  · exact mp3IdealBornWinProb_02
  · exact mp3IdealBornWinProb_10
  · exact mp3IdealBornWinProb_11
  · exact mp3IdealBornWinProb_12
  · exact mp3IdealBornWinProb_20
  · exact mp3IdealBornWinProb_21
  · exact mp3IdealBornWinProb_22

theorem mp3SumBool_congr {f g : Bool → ℝ} (h : ∀ b, f b = g b) :
    mp3SumBool f = mp3SumBool g := by
  unfold mp3SumBool
  rw [h false, h true]

/-- **Exact Pauli-Framed 4-Qubit Born Win Probability `= 1` (`pauliFramed_mp3_born_win_prob_one`):**
    For EVERY one of the `9` Mermin-Peres queries `(r, c)` and EVERY one of the `16` bulk
    3D RHG foliation Pauli frames `(fx0, fz0, fx1, fz1)`, the local `{CNOT, H, Z-meas}` circuit
    on the Pauli-framed Bell pairs wins `pauliFramedMP3Wins` with exact Born probability `1`. -/
theorem pauliFramed_mp3_born_win_prob_one (r c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool) :
    mp3FramedBornWinProb r c fx0 fz0 fx1 fz1 = 1 := by
  let dz := bobFrameReadoutFlip c fx0 fz0 fx1 fz1
  have hcomm :
      mp3AliceCircuit r (mp3BellFramed fx0 fz0 fx1 fz1) =
        applyPauli23 fx0 fz0 fx1 fz1 (mp3AliceCircuit r mp3BellInit) := by
    funext b0 b1 b2 b3
    exact mp3AliceCircuit_comm_pauli23 r fx0 fz0 fx1 fz1 mp3BellInit b0 b1 b2 b3
  have hpoint (z0 z1 z2 z3 : Bool) :
      mp3Sel (pauliFramedMP3Wins r c (mp3AliceTuple r z0 z1).1 (mp3AliceTuple r z0 z1).2.1
        (mp3AliceTuple r z0 z1).2.2 (mp3BobTuple c z2 z3).1 (mp3BobTuple c z2 z3).2.1
        (mp3BobTuple c z2 z3).2.2 fx0 fz0 fx1 fz1)
        ((mp3BobCircuit c (mp3AliceCircuit r (mp3BellFramed fx0 fz0 fx1 fz1)) z0 z1 z2 z3) ^ 2) 0 =
      mp3Sel (mp3RawTripleWins r c (mp3AliceTuple r z0 z1).1 (mp3AliceTuple r z0 z1).2.1
        (mp3AliceTuple r z0 z1).2.2 (mp3BobTuple c (xor z2 dz.1) (xor z3 dz.2)).1
        (mp3BobTuple c (xor z2 dz.1) (xor z3 dz.2)).2.1
        (mp3BobTuple c (xor z2 dz.1) (xor z3 dz.2)).2.2)
        ((mp3BobCircuit c (mp3AliceCircuit r mp3BellInit) z0 z1 (xor z2 dz.1) (xor z3 dz.2)) ^ 2) 0 := by
    rw [hcomm]
    have hsq := mp3BobCircuit_pauli23_sq c fx0 fz0 fx1 fz1 (mp3AliceCircuit r mp3BellInit) z0 z1 z2 z3
    have htup := mp3BobTuple_xor_frame c fx0 fz0 fx1 fz1 z2 z3
    dsimp only [pauliFramedMP3Wins]
    rw [hsq]
    have h1 : (xor (mp3BobTuple c z2 z3).1 (bobFrameColMask c fx0 fz0 fx1 fz1).1) =
        (mp3BobTuple c (xor z2 dz.1) (xor z3 dz.2)).1 := congrArg Prod.fst htup
    have h2 : (xor (mp3BobTuple c z2 z3).2.1 (bobFrameColMask c fx0 fz0 fx1 fz1).2.1) =
        (mp3BobTuple c (xor z2 dz.1) (xor z3 dz.2)).2.1 := congrArg (fun t => t.2.1) htup
    have h3 : (xor (mp3BobTuple c z2 z3).2.2 (bobFrameColMask c fx0 fz0 fx1 fz1).2.2) =
        (mp3BobTuple c (xor z2 dz.1) (xor z3 dz.2)).2.2 := congrArg (fun t => t.2.2) htup
    rw [h1, h2, h3]
  have heq : mp3FramedBornWinProb r c fx0 fz0 fx1 fz1 = mp3IdealBornWinProb r c := by
    unfold mp3FramedBornWinProb mp3IdealBornWinProb mp3SumBool4
    apply mp3SumBool_congr; intro z0
    apply mp3SumBool_congr; intro z1
    have hinner (z2 : Bool) :
        (mp3SumBool fun z3 =>
          mp3Sel (pauliFramedMP3Wins r c (mp3AliceTuple r z0 z1).1 (mp3AliceTuple r z0 z1).2.1
            (mp3AliceTuple r z0 z1).2.2 (mp3BobTuple c z2 z3).1 (mp3BobTuple c z2 z3).2.1
            (mp3BobTuple c z2 z3).2.2 fx0 fz0 fx1 fz1)
            ((mp3BobCircuit c (mp3AliceCircuit r (mp3BellFramed fx0 fz0 fx1 fz1)) z0 z1 z2 z3) ^ 2) 0) =
        (mp3SumBool fun z3 =>
          mp3Sel (mp3RawTripleWins r c (mp3AliceTuple r z0 z1).1 (mp3AliceTuple r z0 z1).2.1
            (mp3AliceTuple r z0 z1).2.2 (mp3BobTuple c (xor z2 dz.1) z3).1
            (mp3BobTuple c (xor z2 dz.1) z3).2.1 (mp3BobTuple c (xor z2 dz.1) z3).2.2)
            ((mp3BobCircuit c (mp3AliceCircuit r mp3BellInit) z0 z1 (xor z2 dz.1) z3) ^ 2) 0) := by
      rw [← mp3SumBool_xor dz.2 (fun z3 =>
          mp3Sel (mp3RawTripleWins r c (mp3AliceTuple r z0 z1).1 (mp3AliceTuple r z0 z1).2.1
            (mp3AliceTuple r z0 z1).2.2 (mp3BobTuple c (xor z2 dz.1) z3).1
            (mp3BobTuple c (xor z2 dz.1) z3).2.1 (mp3BobTuple c (xor z2 dz.1) z3).2.2)
            ((mp3BobCircuit c (mp3AliceCircuit r mp3BellInit) z0 z1 (xor z2 dz.1) z3) ^ 2) 0)]
      exact mp3SumBool_congr (fun z3 => hpoint z0 z1 z2 z3)
    rw [mp3SumBool_congr hinner]
    exact mp3SumBool_xor dz.1 (fun z2 => mp3SumBool fun z3 =>
        mp3Sel (mp3RawTripleWins r c (mp3AliceTuple r z0 z1).1 (mp3AliceTuple r z0 z1).2.1
          (mp3AliceTuple r z0 z1).2.2 (mp3BobTuple c z2 z3).1 (mp3BobTuple c z2 z3).2.1
          (mp3BobTuple c z2 z3).2.2)
          ((mp3BobCircuit c (mp3AliceCircuit r mp3BellInit) z0 z1 z2 z3) ^ 2) 0)
  rw [heq]
  exact mp3IdealBornWinProb_one r c

/-! ## Section 4: Noisy 8-Sector RHG Winning Probability, Explicit `p_circ > 0`, & Threshold -/

/-- Boolean indicator that all 8 RHG sectors (4 patches × primal/dual) decode cleanly. -/
def allEightSectorsClean {N : Nat} (sectorFails : Fin 8 → CircuitBits N → Bool)
    (e : CircuitBits N) : Bool :=
  (List.finRange 8).all (fun s => !sectorFails s e)

/-- Conservative expected winning probability of the noisy 8-sector 3D RHG Mermin-Peres protocol
    on query `(r, c)` and decoded bulk frame `(fx0, fz0, fx1, fz1)`: contributes the proved Born
    probability `mp3FramedBornWinProb r c fx0 fz0 fx1 fz1` (`= 1`) whenever all 8 sectors decode
    with zero logical flip, and `0` conservatively if any sector fails. -/
noncomputable def noisyRHGMPWinProb {N : Nat} (sectorFails : Fin 8 → CircuitBits N → Bool)
    (p_circ : ℝ) (r c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool) : ℝ :=
  sumCircuitBits (fun e : CircuitBits N =>
    if allEightSectorsClean sectorFails e = true then
      circuitBernWeight p_circ e * mp3FramedBornWinProb r c fx0 fz0 fx1 fz1
    else 0)

/-- Analytical lower bound `1 - 8 * rhgBlockFailBound d t p_circ`. -/
noncomputable def rhgMerminPeresWinLowerBound (d t : Nat) (p_circ : ℝ) : ℝ :=
  1 - 8 * rhgBlockFailBound d t p_circ

theorem sumCircuitBits_fin8_sum {N : Nat} (f : Fin 8 → CircuitBits N → ℝ) :
    sumCircuitBits (fun e : CircuitBits N => ∑ s : Fin 8, f s e) =
      ∑ s : Fin 8, sumCircuitBits (fun e : CircuitBits N => f s e) := by
  have h : ∀ (S : Finset (Fin 8)),
      sumCircuitBits (fun e : CircuitBits N => ∑ s ∈ S, f s e) =
        ∑ s ∈ S, sumCircuitBits (fun e : CircuitBits N => f s e) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact sumCircuitBits_zero N
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [sumCircuitBits_add, ih]
  exact h Finset.univ

/-- **Noisy 8-Sector 3D RHG Quantum Winning Probability Lower Bound (`noisyRHGMPWinProb_ge`):**
    Whenever each of the 8 RHG sectors (4 logical patches × primal/dual) has its decoder failure
    covered by a 3D percolation witness family obeying `(hcover, hmin, hcount)`, the expected
    Born winning probability of the noisy constant-depth 3D RHG protocol on `pauliFramedMP3Wins`
    satisfies `rhgMerminPeresWinLowerBound d t p_circ ≤ noisyRHGMPWinProb ...`. -/
theorem noisyRHGMPWinProb_ge (N d t : Nat) (p_circ : ℝ)
    (hp0 : 0 ≤ p_circ) (hsub : 12960 * p_circ ≤ (1 : ℝ) / 2)
    (sectorFails : Fin 8 → CircuitBits N → Bool)
    (witnesses : Fin 8 → List (CircuitBits N))
    (hcover : ∀ s : Fin 8, ∀ e : CircuitBits N,
      sectorFails s e = true → anyMaskCovered (witnesses s) e = true)
    (hmin : ∀ s : Fin 8, ∀ m ∈ witnesses s, t + 1 ≤ circuitBitWeight m)
    (hcount : ∀ s : Fin 8, ∀ k : Nat, t + 1 ≤ k →
      (witnesses s).countP (fun m => decide (circuitBitWeight m = k)) ≤ 10 * d ^ 2 * 12960 ^ k)
    (r c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool) :
    rhgMerminPeresWinLowerBound d t p_circ ≤
      noisyRHGMPWinProb sectorFails p_circ r c fx0 fz0 fx1 fz1 := by
  have hp1 : p_circ ≤ 1 := by linarith
  have hborn : mp3FramedBornWinProb r c fx0 fz0 fx1 fz1 = 1 :=
    pauliFramed_mp3_born_win_prob_one r c fx0 fz0 fx1 fz1
  have hpt (e : CircuitBits N) :
      circuitBernWeight p_circ e -
        (∑ s : Fin 8, if sectorFails s e = true then circuitBernWeight p_circ e else 0) ≤
      if allEightSectorsClean sectorFails e = true then
        circuitBernWeight p_circ e * mp3FramedBornWinProb r c fx0 fz0 fx1 fz1
      else 0 := by
    rw [hborn, mul_one]
    have hnn := circuitBernWeight_nonneg p_circ hp0 hp1 e
    cases hall : allEightSectorsClean sectorFails e with
    | true =>
      have hsum_nonneg :
          0 ≤ ∑ s : Fin 8, if sectorFails s e = true then circuitBernWeight p_circ e else 0 := by
        apply Finset.sum_nonneg
        intro s _
        cases sectorFails s e <;> simp [hnn]
      simp only [↓reduceIte]
      linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hex : ∃ s : Fin 8, sectorFails s e = true := by
        unfold allEightSectorsClean at hall
        have hnotall : ¬ (∀ s ∈ List.finRange 8, (!sectorFails s e) = true) := by
          intro h
          have ht : (List.finRange 8).all (fun s => !sectorFails s e) = true := List.all_eq_true.mpr h
          rw [ht] at hall
          exact Bool.noConfusion hall
        by_contra hnone
        push Not at hnone
        apply hnotall
        intro s _
        have hf : sectorFails s e = false := Bool.eq_false_iff.mpr (hnone s)
        simp [hf]
      rcases hex with ⟨s0, hs0⟩
      have hge :
          circuitBernWeight p_circ e ≤
            ∑ s : Fin 8, if sectorFails s e = true then circuitBernWeight p_circ e else 0 := by
        have hsingle :
            (if sectorFails s0 e = true then circuitBernWeight p_circ e else 0) ≤
              ∑ s : Fin 8, if sectorFails s e = true then circuitBernWeight p_circ e else 0 :=
          Finset.single_le_sum (f := fun s : Fin 8 => if sectorFails s e = true then circuitBernWeight p_circ e else 0)
            (fun s _ => by by_cases hs : sectorFails s e = true <;> simp [hs, hnn]) (Finset.mem_univ s0)
        rw [if_pos hs0] at hsingle
        exact hsingle
      linarith
  have hsum := sumCircuitBits_le _ _ hpt
  rw [sumCircuitBits_sub, sumCircuitBits_total_one, sumCircuitBits_fin8_sum] at hsum
  have hsec :
      (∑ s : Fin 8, sumCircuitBits (fun e : CircuitBits N =>
        if sectorFails s e = true then circuitBernWeight p_circ e else 0)) ≤
      8 * rhgBlockFailBound d t p_circ := by
    have hle :
        (∑ s : Fin 8, sumCircuitBits (fun e : CircuitBits N =>
          if sectorFails s e = true then circuitBernWeight p_circ e else 0)) ≤
        ∑ _ : Fin 8, rhgBlockFailBound d t p_circ :=
      Finset.sum_le_sum (fun s _ =>
        decodeFails_prob_le_rhgBlockFailBound N d t p_circ hp0 hsub (sectorFails s) (witnesses s)
          (hcover s) (hmin s) (hcount s))
    have hconst : (∑ _ : Fin 8, rhgBlockFailBound d t p_circ) = 8 * rhgBlockFailBound d t p_circ := by
      simp
    linarith
  unfold rhgMerminPeresWinLowerBound noisyRHGMPWinProb
  linarith

/-- Boolean-valued Mermin-Peres win indicator over `ℝ`. -/
noncomputable def mp3DetWinReal (s : DetMP3Strategy) (r c : MPIdx3) : ℝ :=
  if mp3DetWins s r c = true then 1 else 0

/-- Sum of a real function across all 9 Mermin-Peres queries. -/
noncomputable def mp3SumNine (f : MPIdx3 → MPIdx3 → ℝ) : ℝ :=
  f .i0 .i0 + f .i0 .i1 + f .i0 .i2 +
  f .i1 .i0 + f .i1 .i1 + f .i1 .i2 +
  f .i2 .i0 + f .i2 .i1 + f .i2 .i2

theorem mp3CountTrue_cast_sum (xs : List Bool) :
    ((mp3CountTrue xs : Nat) : ℝ) =
      (xs.map (fun b => if b = true then (1 : ℝ) else 0)).sum := by
  induction xs with
  | nil => simp [mp3CountTrue]
  | cons b xs ih =>
    cases b with
    | false => simp [mp3CountTrue, ih]
    | true => simp [mp3CountTrue, ih, add_comm]

theorem mp3DetWinCount_eq_sumNine (s : DetMP3Strategy) :
    ((mp3DetWinCount s : Nat) : ℝ) = mp3SumNine (mp3DetWinReal s) := by
  unfold mp3DetWinCount
  rw [mp3CountTrue_cast_sum]
  simp only [allMP3Queries, mp3SumNine, mp3DetWinReal, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  ring

/-- Randomized local hidden-variable strategy (convex mixture over deterministic strategies). -/
structure RandomizedMP3Strategy where
  numStrats : Nat
  strats : Fin numStrats → DetMP3Strategy
  weights : Fin numStrats → ℝ
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum_one : (∑ i : Fin numStrats, weights i) = 1

/-- Uniformly averaged 9-query winning probability of a randomized LHV Mermin-Peres strategy. -/
noncomputable def mp3RandomizedAvgWinProb (rng : RandomizedMP3Strategy) : ℝ :=
  ((1 : ℝ) / 9) * mp3SumNine (fun r c =>
    ∑ i : Fin rng.numStrats, rng.weights i * mp3DetWinReal (rng.strats i) r c)

/-- Every randomized local hidden-variable strategy wins at most `8 / 9` on Mermin-Peres. -/
theorem mp3_randomized_lhv_le_eight_ninths (rng : RandomizedMP3Strategy) :
    mp3RandomizedAvgWinProb rng ≤ (8 : ℝ) / 9 := by
  have hconv :
      mp3RandomizedAvgWinProb rng =
      ((1 : ℝ) / 9) * ∑ i : Fin rng.numStrats,
        rng.weights i * ((mp3DetWinCount (rng.strats i) : Nat) : ℝ) := by
    unfold mp3RandomizedAvgWinProb mp3SumNine
    congr 1
    simp_rw [mp3DetWinCount_eq_sumNine, mp3SumNine]
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hconv]
  have hsum :
      (∑ i : Fin rng.numStrats, rng.weights i * ((mp3DetWinCount (rng.strats i) : Nat) : ℝ)) ≤
        ∑ i : Fin rng.numStrats, rng.weights i * (8 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have hc : ((mp3DetWinCount (rng.strats i) : Nat) : ℝ) ≤ 8 := by
      exact_mod_cast rhg_mp_det_win_count_le_eight (rng.strats i)
    exact mul_le_mul_of_nonneg_left hc (rng.weights_nonneg i)
  have h8 :
      (∑ i : Fin rng.numStrats, rng.weights i * ((mp3DetWinCount (rng.strats i) : Nat) : ℝ)) ≤ 8 := by
    calc
      (∑ i : Fin rng.numStrats, rng.weights i * ((mp3DetWinCount (rng.strats i) : Nat) : ℝ))
          ≤ ∑ i : Fin rng.numStrats, rng.weights i * (8 : ℝ) := hsum
      _ = (∑ i : Fin rng.numStrats, rng.weights i) * 8 := by rw [← Finset.sum_mul]
      _ = 8 := by rw [rng.weights_sum_one, one_mul]
  linarith

/-- Explicit sub-threshold circuit-level noise rate `p_circ = 1 / 259200 > 0`. -/
noncomputable def rhgExplicitPCirc : ℝ := (1 : ℝ) / 259200

/-- **Explicit Circuit-Level Threshold Separation (`rhg_explicit_threshold_beats_eight_ninths`):**
    At `p_circ = 1 / 259200 > 0` (`12960 * p_circ = 1 / 20 <= 1 / 2`) and finite distance `d = 7`
    (`t = 3`):
    1. `0 < rhgExplicitPCirc` and `12960 * rhgExplicitPCirc <= 1 / 2`,
    2. `rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = 951 / 1000`,
    3. Strictly exceeds `8 / 9`, `17 / 18`, `7 / 8`, and every randomized LHV strategy, and
    4. Strictly suppresses logical failure exponentially from `d = 7` to `d = 9` at the same `p_circ`. -/
theorem rhg_explicit_threshold_beats_eight_ninths :
    0 < rhgExplicitPCirc ∧
    12960 * rhgExplicitPCirc ≤ (1 : ℝ) / 2 ∧
    rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (951 : ℝ) / 1000 ∧
    (8 : ℝ) / 9 < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ∧
    (17 : ℝ) / 18 < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ∧
    (7 : ℝ) / 8 < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ∧
    rhgBlockFailBound 9 4 rhgExplicitPCirc < rhgBlockFailBound 7 3 rhgExplicitPCirc ∧
    (∀ rng : RandomizedMP3Strategy,
      mp3RandomizedAvgWinProb rng < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc) := by
  have hval : rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (951 : ℝ) / 1000 := by
    unfold rhgMerminPeresWinLowerBound rhgBlockFailBound rhgExplicitPCirc
    norm_num
  have hmono : rhgBlockFailBound 9 4 rhgExplicitPCirc < rhgBlockFailBound 7 3 rhgExplicitPCirc := by
    unfold rhgBlockFailBound rhgExplicitPCirc
    norm_num
  refine ⟨by unfold rhgExplicitPCirc; norm_num,
          by unfold rhgExplicitPCirc; norm_num,
          hval,
          by rw [hval]; norm_num,
          by rw [hval]; norm_num,
          by rw [hval]; norm_num,
          hmono,
          fun rng => ?_⟩
  have hcl := mp3_randomized_lhv_le_eight_ninths rng
  rw [hval]
  linarith

theorem cube_le_two_pow_of_ge_ten : ∀ (k : Nat), (k + 10) ^ 3 ≤ 2 ^ (k + 10)
  | 0 => by norm_num
  | k + 1 => by
    have ih := cube_le_two_pow_of_ge_ten k
    have hstep : ((k + 1) + 10) ^ 3 ≤ 2 * (k + 10) ^ 3 := by
      have hid : ((k + 1) + 10) ^ 3 + (k ^ 3 + 27 * k ^ 2 + 237 * k + 669) = 2 * (k + 10) ^ 3 := by
        ring
      omega
    calc
      ((k + 1) + 10) ^ 3 ≤ 2 * (k + 10) ^ 3 := hstep
      _ ≤ 2 * 2 ^ (k + 10) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((k + 1) + 10) := by
        have heq : (k + 1) + 10 = (k + 10) + 1 := by omega
        rw [heq, pow_succ]
        ring

/-- **Asymptotic Circuit-Level Fault-Tolerance Threshold (`rhg_asymptotic_threshold_suppression`):**
    For EVERY circuit-level noise rate `0 ≤ p_circ ≤ 1 / 25920` (constant threshold `p_th = 1 / 25920`,
    strictly independent of code distance `d`) and EVERY target tolerance `ε > 0`, there exists `t₀`
    such that for all `t ≥ t₀` (`d = 2*t + 1`), the 8-sector RHG failure bound falls strictly below `ε`. -/
theorem rhg_asymptotic_threshold_suppression (p_circ : ℝ) (hp0 : 0 ≤ p_circ)
    (hsub : 12960 * p_circ ≤ (1 : ℝ) / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : Nat, ∀ t : Nat, t₀ ≤ t → 8 * rhgBlockFailBound (2 * t + 1) t p_circ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((640 : ℝ) / ε)
  refine ⟨max 10 N, fun t ht => ?_⟩
  have ht10 : 10 ≤ t := le_trans (le_max_left _ _) ht
  have htN : N ≤ t := le_trans (le_max_right _ _) ht
  have hpow : (12960 * p_circ) ^ (t + 1) ≤ ((1 : ℝ) / 2) ^ (t + 1) :=
    pow_le_pow_left₀ (by linarith) hsub (t + 1)
  have hd2Nat : (2 * t + 1) ^ 2 ≤ 4 * (t + 1) ^ 2 := by
    have hid : (2 * t + 1) ^ 2 + (4 * t + 3) = 4 * (t + 1) ^ 2 := by ring
    omega
  have hd2 : ((2 * t + 1 : Nat) : ℝ) ^ 2 ≤ 4 * ((t + 1 : Nat) : ℝ) ^ 2 := by
    exact_mod_cast hd2Nat
  have hcubeNat : (t + 1) ^ 3 ≤ 2 ^ (t + 1) := by
    have hk : t + 1 = (t - 9) + 10 := by omega
    rw [hk]
    exact cube_le_two_pow_of_ge_ten (t - 9)
  have hcube : ((t + 1 : Nat) : ℝ) ^ 3 ≤ (2 : ℝ) ^ (t + 1) := by
    exact_mod_cast hcubeNat
  have htpos : (0 : ℝ) < ((t + 1 : Nat) : ℝ) := by positivity
  have hinv : ((1 : ℝ) / 2) ^ (t + 1) ≤ 1 / ((t + 1 : Nat) : ℝ) ^ 3 := by
    rw [one_div, inv_pow, one_div]
    exact inv_anti₀ (by positivity) hcube
  have hbound : 8 * rhgBlockFailBound (2 * t + 1) t p_circ ≤ (640 : ℝ) / ((t + 1 : Nat) : ℝ) := by
    unfold rhgBlockFailBound
    have h1 : 8 * (20 * ((2 * t + 1 : Nat) : ℝ) ^ 2 * (12960 * p_circ) ^ (t + 1)) ≤
        160 * (4 * ((t + 1 : Nat) : ℝ) ^ 2) * (1 / ((t + 1 : Nat) : ℝ) ^ 3) := by
      have ha : ((2 * t + 1 : Nat) : ℝ) ^ 2 * (12960 * p_circ) ^ (t + 1) ≤
          (4 * ((t + 1 : Nat) : ℝ) ^ 2) * (1 / ((t + 1 : Nat) : ℝ) ^ 3) :=
        mul_le_mul hd2 (hpow.trans hinv) (pow_nonneg (by linarith) _) (by positivity)
      linarith
    have hsimp :
        160 * (4 * ((t + 1 : Nat) : ℝ) ^ 2) * (1 / ((t + 1 : Nat) : ℝ) ^ 3) =
        (640 : ℝ) / ((t + 1 : Nat) : ℝ) := by
      have hne : ((t + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt htpos
      rw [eq_div_iff hne]
      have hne3 : ((t + 1 : Nat) : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hne
      calc
        160 * (4 * ((t + 1 : Nat) : ℝ) ^ 2) * (1 / ((t + 1 : Nat) : ℝ) ^ 3) * ((t + 1 : Nat) : ℝ)
            = 640 * (((t + 1 : Nat) : ℝ) ^ 3 / ((t + 1 : Nat) : ℝ) ^ 3) := by ring
        _ = 640 := by rw [div_self hne3, mul_one]
    linarith
  have hsmall : (640 : ℝ) / ((t + 1 : Nat) : ℝ) < ε := by
    rw [div_lt_iff₀ htpos]
    have h640 : (640 : ℝ) < ε * (N : ℝ) :=
      ((div_lt_iff₀ hε).mp hN).trans_eq (mul_comm _ _)
    have hNt : (N : ℝ) ≤ ((t + 1 : Nat) : ℝ) := by
      exact_mod_cast (by omega : N ≤ t + 1)
    have hmul : ε * (N : ℝ) ≤ ε * ((t + 1 : Nat) : ℝ) := mul_le_mul_of_nonneg_left hNt hε.le
    linarith
  linarith

/-! ## Section 5: Pauli-Framed Spatial Mermin-Peres `NC^0` Depth `o(log L)` Bound via `ClassicalLightCone` -/

/-- Spatial `L`-site classical `NC^0` circuit (depth `dc`, fan-in `K`, unbounded fan-out)
    outputting 4 bits per site (Alice's 3 bits at `a`, Bob's 3 bits at `b`, and the 4 bulk
    Pauli-frame bits at `h`), built directly on `QuantumShallowAdvantage.ClassicalCircuit`. -/
abbrev MPPauliGridCircuit (L K dc : Nat) :=
  QuantumShallowAdvantage.ClassicalCircuit (Fin L × Fin 2) K (Fin L × Fin 4) dc

/-- Binary 2-bit encoding of a Mermin-Peres row/column index `MPIdx3`. -/
def encodeMP3Bit (idx : MPIdx3) (bit : Fin 2) : Bool :=
  match idx, bit.val with
  | .i0, 0 => false
  | .i0, _ => false
  | .i1, 0 => false
  | .i1, _ => true
  | .i2, 0 => true
  | .i2, _ => false

/-- Spatial `L`-site input placing Alice's query `r` at site `a` and Bob's query `c` at site `b`. -/
def mpGridInput {L : Nat} (a b : Fin L) (r c : MPIdx3) : (Fin L × Fin 2) → Bool
  | (v, bit) =>
    if v = a then encodeMP3Bit r bit
    else if v = b then encodeMP3Bit c bit
    else false

/-- Evaluate whether `C` wins the **Pauli-framed** spatial Mermin-Peres relation `pauliFramedMP3Wins`
    on query `(r, c)` with Alice at `a`, Bob at `b`, and bulk Pauli frame read at `h`. -/
def mpPauliGridQueryWins {L K dc : Nat} (C : MPPauliGridCircuit L K dc)
    (a b h : Fin L) (r c : MPIdx3) : Bool :=
  pauliFramedMP3Wins r c
    (C.eval (mpGridInput a b r c) (a, ⟨0, by decide⟩))
    (C.eval (mpGridInput a b r c) (a, ⟨1, by decide⟩))
    (C.eval (mpGridInput a b r c) (a, ⟨2, by decide⟩))
    (C.eval (mpGridInput a b r c) (b, ⟨0, by decide⟩))
    (C.eval (mpGridInput a b r c) (b, ⟨1, by decide⟩))
    (C.eval (mpGridInput a b r c) (b, ⟨2, by decide⟩))
    (C.eval (mpGridInput a b r c) (h, ⟨0, by decide⟩))
    (C.eval (mpGridInput a b r c) (h, ⟨1, by decide⟩))
    (C.eval (mpGridInput a b r c) (h, ⟨2, by decide⟩))
    (C.eval (mpGridInput a b r c) (h, ⟨3, by decide⟩))

/-- Number of the 9 Pauli-framed Mermin-Peres queries won by `C` on site triple `(a, b, h)`. -/
def mpPauliTripleWinCount {L K dc : Nat} (C : MPPauliGridCircuit L K dc)
    (a b h : Fin L) : Nat :=
  mp3CountTrue (allMP3Queries.map (fun qc => mpPauliGridQueryWins C a b h qc.1 qc.2))

/-- Union of backward site light cones for the first 3 output wires at site `v`. -/
def mpSiteCone3 {L K dc : Nat} (C : MPPauliGridCircuit L K dc) (v : Fin L) : List (Fin L) :=
  ((C.lightCone (v, ⟨0, by decide⟩)).map Prod.fst) ++
  ((C.lightCone (v, ⟨1, by decide⟩)).map Prod.fst) ++
  ((C.lightCone (v, ⟨2, by decide⟩)).map Prod.fst)

/-- Union of backward site light cones for all 4 output wires at site `v`. -/
def mpSiteCone4 {L K dc : Nat} (C : MPPauliGridCircuit L K dc) (v : Fin L) : List (Fin L) :=
  mpSiteCone3 C v ++ ((C.lightCone (v, ⟨3, by decide⟩)).map Prod.fst)

theorem mpSiteCone3_length_le {L K dc : Nat} (C : MPPauliGridCircuit L K dc) (v : Fin L) :
    (mpSiteCone3 C v).length ≤ 3 * K ^ dc := by
  unfold mpSiteCone3
  have h0 := QuantumShallowAdvantage.lightCone_length_le C (v, ⟨0, by decide⟩)
  have h1 := QuantumShallowAdvantage.lightCone_length_le C (v, ⟨1, by decide⟩)
  have h2 := QuantumShallowAdvantage.lightCone_length_le C (v, ⟨2, by decide⟩)
  simp only [List.length_append, List.length_map]
  omega

theorem mpSiteCone4_length_le {L K dc : Nat} (C : MPPauliGridCircuit L K dc) (v : Fin L) :
    (mpSiteCone4 C v).length ≤ 4 * K ^ dc := by
  unfold mpSiteCone4
  have h3 := mpSiteCone3_length_le C v
  have hlast := QuantumShallowAdvantage.lightCone_length_le C (v, ⟨3, by decide⟩)
  simp only [List.length_append, List.length_map]
  omega

/-- Mutual backward light-cone isolation for a distinct site triple `(a, b, h)`:
    Alice at `a` does not see `b`, Bob at `b` does not see `a`, and the bulk Pauli-frame site `h`
    sees neither `a` nor `b`. -/
def MPPauliIsolated {L K dc : Nat} (C : MPPauliGridCircuit L K dc) (a b h : Fin L) : Prop :=
  a ≠ b ∧ a ≠ h ∧ b ≠ h ∧
  b ∉ mpSiteCone3 C a ∧ a ∉ mpSiteCone3 C b ∧
  a ∉ mpSiteCone4 C h ∧ b ∉ mpSiteCone4 C h

theorem mem_mpSiteCone3_of_wire {L K dc : Nat} (C : MPPauliGridCircuit L K dc) (v u : Fin L)
    (j : Fin 4) (hj : j.val < 3) (bit : Fin 2)
    (hmem : (u, bit) ∈ C.lightCone (v, j)) :
    u ∈ mpSiteCone3 C v := by
  have hm : u ∈ (C.lightCone (v, j)).map Prod.fst := List.mem_map_of_mem hmem
  rcases j with ⟨jv, hjv⟩
  simp only at hj
  have hcases : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
  unfold mpSiteCone3
  rcases hcases with rfl | rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_left _ hm)
  · exact List.mem_append_left _ (List.mem_append_right _ hm)
  · exact List.mem_append_right _ hm

theorem mem_mpSiteCone4_of_wire {L K dc : Nat} (C : MPPauliGridCircuit L K dc) (v u : Fin L)
    (j : Fin 4) (bit : Fin 2)
    (hmem : (u, bit) ∈ C.lightCone (v, j)) :
    u ∈ mpSiteCone4 C v := by
  unfold mpSiteCone4
  by_cases hj : j.val < 3
  · exact List.mem_append_left _ (mem_mpSiteCone3_of_wire C v u j hj bit hmem)
  · rcases j with ⟨jv, hjv⟩
    simp only at hj
    have h3 : jv = 3 := by omega
    subst h3
    exact List.mem_append_right _ (List.mem_map_of_mem hmem)

/-- **Isolated-Triple Pauli-Framed Classical Ceiling (`mpPauli_isolated_triple_wins_at_most_eight`):**
    Via `QuantumShallowAdvantage.eval_eq_of_agree_on_lightCone` and `rhg_mp_pauli_framed_local_bound`,
    any mutually isolated site triple `(a, b, h)` wins at most `8` of `9` Pauli-framed queries. -/
theorem mpPauli_isolated_triple_wins_at_most_eight {L K dc : Nat} (C : MPPauliGridCircuit L K dc)
    (a b h : Fin L) (hIso : MPPauliIsolated C a b h) :
    mpPauliTripleWinCount C a b h ≤ 8 := by
  rcases hIso with ⟨_, _, _, hbNotA, haNotB, haNotH, hbNotH⟩
  have hAindep (j : Fin 4) (hj : j.val < 3) (r c : MPIdx3) :
      C.eval (mpGridInput a b r c) (a, j) = C.eval (mpGridInput a b r .i0) (a, j) := by
    apply QuantumShallowAdvantage.eval_eq_of_agree_on_lightCone
    intro wire hmem
    rcases wire with ⟨u, bit⟩
    have huIn : u ∈ mpSiteCone3 C a := mem_mpSiteCone3_of_wire C a u j hj bit hmem
    have hub : u ≠ b := fun heq => hbNotA (heq ▸ huIn)
    simp [mpGridInput, hub]
  have hBindep (j : Fin 4) (hj : j.val < 3) (r c : MPIdx3) :
      C.eval (mpGridInput a b r c) (b, j) = C.eval (mpGridInput a b .i0 c) (b, j) := by
    apply QuantumShallowAdvantage.eval_eq_of_agree_on_lightCone
    intro wire hmem
    rcases wire with ⟨u, bit⟩
    have huIn : u ∈ mpSiteCone3 C b := mem_mpSiteCone3_of_wire C b u j hj bit hmem
    have hua : u ≠ a := fun heq => haNotB (heq ▸ huIn)
    simp [mpGridInput, hua]
  have hHindep (j : Fin 4) (r c : MPIdx3) :
      C.eval (mpGridInput a b r c) (h, j) = C.eval (mpGridInput a b .i0 .i0) (h, j) := by
    apply QuantumShallowAdvantage.eval_eq_of_agree_on_lightCone
    intro wire hmem
    rcases wire with ⟨u, bit⟩
    have huIn : u ∈ mpSiteCone4 C h := mem_mpSiteCone4_of_wire C h u j bit hmem
    have hua : u ≠ a := fun heq => haNotH (heq ▸ huIn)
    have hub : u ≠ b := fun heq => hbNotH (heq ▸ huIn)
    simp [mpGridInput, hua, hub]
  let fA (r : MPIdx3) : Bool × Bool × Bool :=
    ( C.eval (mpGridInput a b r .i0) (a, ⟨0, by decide⟩)
    , C.eval (mpGridInput a b r .i0) (a, ⟨1, by decide⟩)
    , C.eval (mpGridInput a b r .i0) (a, ⟨2, by decide⟩) )
  let fB (c : MPIdx3) : Bool × Bool × Bool :=
    ( C.eval (mpGridInput a b .i0 c) (b, ⟨0, by decide⟩)
    , C.eval (mpGridInput a b .i0 c) (b, ⟨1, by decide⟩)
    , C.eval (mpGridInput a b .i0 c) (b, ⟨2, by decide⟩) )
  let fx0 := C.eval (mpGridInput a b .i0 .i0) (h, ⟨0, by decide⟩)
  let fz0 := C.eval (mpGridInput a b .i0 .i0) (h, ⟨1, by decide⟩)
  let fx1 := C.eval (mpGridInput a b .i0 .i0) (h, ⟨2, by decide⟩)
  let fz1 := C.eval (mpGridInput a b .i0 .i0) (h, ⟨3, by decide⟩)
  have hEq (r c : MPIdx3) :
      mpPauliGridQueryWins C a b h r c =
        pauliFramedMP3Wins r c (fA r).1 (fA r).2.1 (fA r).2.2
          (fB c).1 (fB c).2.1 (fB c).2.2 fx0 fz0 fx1 fz1 := by
    simp only [mpPauliGridQueryWins, fA, fB, fx0, fz0, fx1, fz1]
    rw [hAindep ⟨0, by decide⟩ (by decide) r c,
        hAindep ⟨1, by decide⟩ (by decide) r c,
        hAindep ⟨2, by decide⟩ (by decide) r c,
        hBindep ⟨0, by decide⟩ (by decide) r c,
        hBindep ⟨1, by decide⟩ (by decide) r c,
        hBindep ⟨2, by decide⟩ (by decide) r c,
        hHindep ⟨0, by decide⟩ r c,
        hHindep ⟨1, by decide⟩ r c,
        hHindep ⟨2, by decide⟩ r c,
        hHindep ⟨3, by decide⟩ r c]
  have hmap :
      allMP3Queries.map (fun qc => mpPauliGridQueryWins C a b h qc.1 qc.2) =
      allMP3Queries.map (fun qc =>
        let ta := fA qc.1
        let tb := fB qc.2
        pauliFramedMP3Wins qc.1 qc.2 ta.1 ta.2.1 ta.2.2 tb.1 tb.2.1 tb.2.2 fx0 fz0 fx1 fz1) := by
    congr 1
    funext qc
    exact hEq qc.1 qc.2
  unfold mpPauliTripleWinCount
  rw [hmap]
  exact rhg_mp_pauli_framed_local_bound fA fB fx0 fz0 fx1 fz1

/-- Set of all `L * (L - 1) * (L - 2)` pairwise distinct ordered site triples `(a, b, h)`. -/
def distinctSiteTriples (L : Nat) : Finset (Fin L × Fin L × Fin L) :=
  Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

theorem list_toFinset_card_le {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.toFinset.card ≤ xs.length
  | [] => by simp
  | a :: rest => by
    simp only [List.toFinset_cons, List.length_cons]
    have h := Finset.card_insert_le a rest.toFinset
    have ih := list_toFinset_card_le rest
    omega

theorem fin_filter_ne_card (L : Nat) (a : Fin L) :
    ((Finset.univ : Finset (Fin L)).filter (fun b => a ≠ b)).card = L - 1 := by
  have heq : (Finset.univ : Finset (Fin L)).filter (fun b => a ≠ b) = Finset.univ.erase a := by
    ext b
    simp [ne_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem fin_filter_ne_two_card (L : Nat) (a b : Fin L) (hab : a ≠ b) :
    ((Finset.univ : Finset (Fin L)).filter (fun h => a ≠ h ∧ b ≠ h)).card = L - 2 := by
  have heq :
      (Finset.univ : Finset (Fin L)).filter (fun h => a ≠ h ∧ b ≠ h) =
        (Finset.univ.erase a).erase b := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_comm]
    tauto
  have hbMem : b ∈ (Finset.univ : Finset (Fin L)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [heq, Finset.card_erase_of_mem hbMem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  omega

theorem distinctSiteTriples_card (L : Nat) :
    (distinctSiteTriples L).card = L * (L - 1) * (L - 2) := by
  have hbi :
      distinctSiteTriples L =
        (Finset.univ : Finset (Fin L)).biUnion fun a =>
          ((Finset.univ : Finset (Fin L)).filter (fun b => a ≠ b)).biUnion fun b =>
            ((Finset.univ : Finset (Fin L)).filter (fun h => a ≠ h ∧ b ≠ h)).map
              ⟨fun h => (a, b, h), fun _ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).2⟩ := by
    ext ⟨a, b, h⟩
    simp only [distinctSiteTriples, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hah, hbh⟩
      exact ⟨a, b, hab, h, ⟨hah, hbh⟩, rfl, rfl, rfl⟩
    · rintro ⟨a', b', hab', h', ⟨hah', hbh'⟩, rfl, rfl, rfl⟩
      exact ⟨hab', hah', hbh'⟩
  rw [hbi, Finset.card_biUnion]
  · have hstep (a : Fin L) :
        (((Finset.univ : Finset (Fin L)).filter (fun b => a ≠ b)).biUnion fun b =>
          ((Finset.univ : Finset (Fin L)).filter (fun h => a ≠ h ∧ b ≠ h)).map
            ⟨fun h => (a, b, h), fun _ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).2⟩).card =
        (L - 1) * (L - 2) := by
      rw [Finset.card_biUnion]
      · have hinner (b : Fin L) (hb : b ∈ (Finset.univ : Finset (Fin L)).filter (fun b => a ≠ b)) :
            (((Finset.univ : Finset (Fin L)).filter (fun h => a ≠ h ∧ b ≠ h)).map
              ⟨fun h => (a, b, h), fun _ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).2⟩).card =
            L - 2 := by
          rw [Finset.card_map]
          exact fin_filter_ne_two_card L a b (Finset.mem_filter.mp hb).2
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, fin_filter_ne_card]
        simp
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ht1 ht2
        rcases ht1 with ⟨_, _, rfl⟩
        rcases ht2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    rw [Finset.sum_congr rfl (fun a _ => hstep a), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
    simp only [smul_eq_mul]
    ring
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk] at ht1 ht2
    rcases ht1 with ⟨_, _, _, _, rfl⟩
    rcases ht2 with ⟨_, _, _, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Total deterministic wins of `C` across all `9 * L * (L - 1) * (L - 2)` Pauli-framed instances. -/
def mpPauliTotalWinCount {L K dc : Nat} (C : MPPauliGridCircuit L K dc) : Nat :=
  ∑ t ∈ distinctSiteTriples L, mpPauliTripleWinCount C t.1 t.2.1 t.2.2

/-- Exact deterministic double-counting upper bound for Pauli-framed spatial Mermin-Peres in `NC^0`. -/
theorem mpPauli_classical_nc0_win_count_le {L K dc : Nat} (C : MPPauliGridCircuit L K dc) :
    mpPauliTotalWinCount C ≤ 8 * (L * (L - 1) * (L - 2)) + 14 * K ^ dc * L ^ 2 := by
  let bad1 : Finset (Fin L × Fin L × Fin L) :=
    (distinctSiteTriples L).filter (fun t => t.2.1 ∈ mpSiteCone3 C t.1)
  let bad2 : Finset (Fin L × Fin L × Fin L) :=
    (distinctSiteTriples L).filter (fun t => t.1 ∈ mpSiteCone3 C t.2.1)
  let bad3 : Finset (Fin L × Fin L × Fin L) :=
    (distinctSiteTriples L).filter (fun t => t.1 ∈ mpSiteCone4 C t.2.2)
  let bad4 : Finset (Fin L × Fin L × Fin L) :=
    (distinctSiteTriples L).filter (fun t => t.2.1 ∈ mpSiteCone4 C t.2.2)
  let badTriples : Finset (Fin L × Fin L × Fin L) := (bad1 ∪ bad2) ∪ (bad3 ∪ bad4)
  have hcard_cone (cone : Fin L → List (Fin L)) (B : Nat)
      (hB : ∀ v : Fin L, (cone v).length ≤ B)
      (S : Finset (Fin L × Fin L × Fin L))
      (embed : Fin L → Fin L → Fin L → Fin L × Fin L × Fin L)
      (hinj : ∀ v u w₁ w₂, embed v u w₁ = embed v u w₂ → w₁ = w₂)
      (hcov : ∀ t ∈ S, ∃ v u w, u ∈ cone v ∧ embed v u w = t) :
      S.card ≤ B * L ^ 2 := by
    let U : Finset (Fin L × Fin L × Fin L) :=
      (Finset.univ : Finset (Fin L)).biUnion fun v =>
        (cone v).toFinset.biUnion fun u =>
          (Finset.univ : Finset (Fin L)).map ⟨fun w => embed v u w, fun _ _ h => hinj v u _ _ h⟩
    have hsub : S ⊆ U := by
      intro t ht
      rcases hcov t ht with ⟨v, u, w, hu, rfl⟩
      simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨v, u, hu, w, rfl⟩
    calc
      S.card ≤ U.card := Finset.card_le_card hsub
      _ ≤ ∑ v : Fin L, ((cone v).toFinset.biUnion fun u =>
            (Finset.univ : Finset (Fin L)).map
              ⟨fun w => embed v u w, fun _ _ h => hinj v u _ _ h⟩).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ v : Fin L, ∑ u ∈ (cone v).toFinset,
            ((Finset.univ : Finset (Fin L)).map
              ⟨fun w => embed v u w, fun _ _ h => hinj v u _ _ h⟩).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ = ∑ v : Fin L, (cone v).toFinset.card * L := by
            apply Finset.sum_congr rfl
            intro v _
            simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
              smul_eq_mul]
      _ ≤ ∑ _ : Fin L, (B * L) := by
            apply Finset.sum_le_sum
            intro v _
            exact Nat.mul_le_mul_right L (Nat.le_trans (list_toFinset_card_le _) (hB v))
      _ = B * L ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
  have h1 : bad1.card ≤ 3 * K ^ dc * L ^ 2 :=
    hcard_cone (mpSiteCone3 C) (3 * K ^ dc) (mpSiteCone3_length_le C) bad1
      (fun a b h => (a, b, h)) (fun _ _ _ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).2)
      (fun ⟨a, b, h⟩ ht => ⟨a, b, h, (Finset.mem_filter.mp ht).2, rfl⟩)
  have h2 : bad2.card ≤ 3 * K ^ dc * L ^ 2 :=
    hcard_cone (mpSiteCone3 C) (3 * K ^ dc) (mpSiteCone3_length_le C) bad2
      (fun b a h => (a, b, h)) (fun _ _ _ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).2)
      (fun ⟨a, b, h⟩ ht => ⟨b, a, h, (Finset.mem_filter.mp ht).2, rfl⟩)
  have h3 : bad3.card ≤ 4 * K ^ dc * L ^ 2 :=
    hcard_cone (mpSiteCone4 C) (4 * K ^ dc) (mpSiteCone4_length_le C) bad3
      (fun h a b => (a, b, h)) (fun _ _ _ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).1)
      (fun ⟨a, b, h⟩ ht => ⟨h, a, b, (Finset.mem_filter.mp ht).2, rfl⟩)
  have h4 : bad4.card ≤ 4 * K ^ dc * L ^ 2 :=
    hcard_cone (mpSiteCone4 C) (4 * K ^ dc) (mpSiteCone4_length_le C) bad4
      (fun h b a => (a, b, h)) (fun _ _ _ _ heq => (Prod.mk.inj heq).1)
      (fun ⟨a, b, h⟩ ht => ⟨h, b, a, (Finset.mem_filter.mp ht).2, rfl⟩)
  have hbadCard : badTriples.card ≤ 14 * K ^ dc * L ^ 2 := by
    calc
      badTriples.card
          ≤ (bad1 ∪ bad2).card + (bad3 ∪ bad4).card := Finset.card_union_le _ _
      _ ≤ (bad1.card + bad2.card) + (bad3.card + bad4.card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ (3 * K ^ dc * L ^ 2 + 3 * K ^ dc * L ^ 2) +
            (4 * K ^ dc * L ^ 2 + 4 * K ^ dc * L ^ 2) :=
            Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.add_le_add h3 h4)
      _ = 14 * K ^ dc * L ^ 2 := by ring
  have hpt : ∀ t ∈ distinctSiteTriples L,
      mpPauliTripleWinCount C t.1 t.2.1 t.2.2 ≤ 8 + if t ∈ badTriples then 1 else 0 := by
    intro t ht
    by_cases hb : t ∈ badTriples
    · rw [if_pos hb]
      unfold mpPauliTripleWinCount
      exact mp3CountTrue_le_length _
    · rw [if_neg hb, Nat.add_zero]
      rcases (Finset.mem_filter.mp ht).2 with ⟨hab, hah, hbh⟩
      have hnot1 : t.2.1 ∉ mpSiteCone3 C t.1 := fun hm =>
        hb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hm⟩)))
      have hnot2 : t.1 ∉ mpSiteCone3 C t.2.1 := fun hm =>
        hb (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hm⟩)))
      have hnot3 : t.1 ∉ mpSiteCone4 C t.2.2 := fun hm =>
        hb (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hm⟩)))
      have hnot4 : t.2.1 ∉ mpSiteCone4 C t.2.2 := fun hm =>
        hb (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hm⟩)))
      exact mpPauli_isolated_triple_wins_at_most_eight C t.1 t.2.1 t.2.2
        ⟨hab, hah, hbh, hnot1, hnot2, hnot3, hnot4⟩
  have hbadSub : badTriples ⊆ distinctSiteTriples L := by
    intro t ht
    rcases Finset.mem_union.mp ht with h12 | h34
    · rcases Finset.mem_union.mp h12 with hm | hm <;> exact (Finset.mem_filter.mp hm).1
    · rcases Finset.mem_union.mp h34 with hm | hm <;> exact (Finset.mem_filter.mp hm).1
  calc
    mpPauliTotalWinCount C
        ≤ ∑ t ∈ distinctSiteTriples L, (8 + if t ∈ badTriples then 1 else 0) :=
          Finset.sum_le_sum hpt
    _ = (∑ _ ∈ distinctSiteTriples L, 8) +
          ∑ t ∈ distinctSiteTriples L, (if t ∈ badTriples then 1 else 0) :=
          Finset.sum_add_distrib
    _ = 8 * (distinctSiteTriples L).card +
          ((distinctSiteTriples L).filter (fun t => t ∈ badTriples)).card := by
          simp [Finset.sum_const, Nat.mul_comm, Finset.filter_mem_eq_inter]
    _ = 8 * (L * (L - 1) * (L - 2)) + badTriples.card := by
          rw [distinctSiteTriples_card]
          congr 1
          have hf : (distinctSiteTriples L).filter (fun t => t ∈ badTriples) = badTriples := by
            ext t
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun h => hbadSub h
          rw [hf]
    _ ≤ 8 * (L * (L - 1) * (L - 2)) + 14 * K ^ dc * L ^ 2 := Nat.add_le_add_left hbadCard _

/-- Randomized depth-`dc`, fan-in-`K`, unbounded-fan-out classical circuit distribution
    for the Pauli-framed spatial Mermin-Peres relation on `L` sites. -/
structure RandomizedMPPauliGridCircuit (L K dc m : Nat) : Type 1 where
  circuits : Fin m → MPPauliGridCircuit L K dc
  weights : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ weights i
  sum_one : (∑ i : Fin m, weights i) = 1

/-- Uniform deterministic average win probability over all `9 * L * (L - 1) * (L - 2)` queries. -/
noncomputable def mpPauliDetAvgWinProb {L K dc : Nat} (C : MPPauliGridCircuit L K dc) : ℝ :=
  (mpPauliTotalWinCount C : ℝ) / (9 * ((L * (L - 1) * (L - 2) : Nat) : ℝ))

/-- Expected average win probability of a randomized `NC^0` circuit distribution. -/
noncomputable def mpPauliAvgClassicalWinProb {L K dc m : Nat}
    (R : RandomizedMPPauliGridCircuit L K dc m) : ℝ :=
  ∑ i : Fin m, R.weights i * mpPauliDetAvgWinProb (R.circuits i)

/-- **Randomized `NC^0` Upper Bound on the Exact Pauli-Framed Relation
    (`mpPauli_randomized_nc0_upper_bound`):**
    For every `L ≥ 4`, every randomized depth-`dc`, fan-in-`K`, unbounded-fan-out classical circuit
    obeys `mpPauliAvgClassicalWinProb R ≤ 8/9 + 56 * K^dc / (9 * L)`. -/
theorem mpPauli_randomized_nc0_upper_bound {L K dc m : Nat} (hL : 4 ≤ L)
    (R : RandomizedMPPauliGridCircuit L K dc m) :
    mpPauliAvgClassicalWinProb R ≤ (8 : ℝ) / 9 + (56 * (K : ℝ) ^ dc) / (9 * (L : ℝ)) := by
  have h1 : 1 ≤ L := by omega
  have h2 : 2 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
    linarith
  have hLm2pos : (0 : ℝ) < (L : ℝ) - 2 := by
    have : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
    linarith
  have hprod : ((L * (L - 1) * (L - 2) : Nat) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) - 2) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one, Nat.cast_ofNat]
  have hdenBound : (L : ℝ) ^ 2 ≤ 4 * (((L : ℝ) - 1) * ((L : ℝ) - 2)) := by
    have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have ha : (L : ℝ) ≤ 2 * ((L : ℝ) - 1) := by linarith
    have hb : (L : ℝ) ≤ 2 * ((L : ℝ) - 2) := by linarith
    have hmul := mul_le_mul ha hb hLpos.le (by linarith)
    linarith
  have hdet (C : MPPauliGridCircuit L K dc) :
      mpPauliDetAvgWinProb C ≤ (8 : ℝ) / 9 + (56 * (K : ℝ) ^ dc) / (9 * (L : ℝ)) := by
    have hnat : (mpPauliTotalWinCount C : ℝ) ≤
        8 * ((L * (L - 1) * (L - 2) : Nat) : ℝ) + 14 * (K : ℝ) ^ dc * (L : ℝ) ^ 2 := by
      exact_mod_cast mpPauli_classical_nc0_win_count_le C
    have hdenPos : (0 : ℝ) < 9 * ((L * (L - 1) * (L - 2) : Nat) : ℝ) := by
      rw [hprod]; positivity
    have hdiv : mpPauliDetAvgWinProb C ≤
        (8 * ((L * (L - 1) * (L - 2) : Nat) : ℝ) + 14 * (K : ℝ) ^ dc * (L : ℝ) ^ 2) /
          (9 * ((L * (L - 1) * (L - 2) : Nat) : ℝ)) :=
      div_le_div_of_nonneg_right hnat hdenPos.le
    have hsplit :
        (8 * ((L * (L - 1) * (L - 2) : Nat) : ℝ) + 14 * (K : ℝ) ^ dc * (L : ℝ) ^ 2) /
          (9 * ((L * (L - 1) * (L - 2) : Nat) : ℝ)) =
        (8 : ℝ) / 9 + (14 * (K : ℝ) ^ dc * (L : ℝ)) / (9 * (((L : ℝ) - 1) * ((L : ℝ) - 2))) := by
      rw [hprod, add_div]
      have hLeft :
          8 * ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) - 2)) /
            (9 * ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) - 2))) = (8 : ℝ) / 9 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]
        ring
      have hRight :
          14 * (K : ℝ) ^ dc * (L : ℝ) ^ 2 /
            (9 * ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) - 2))) =
          (14 * (K : ℝ) ^ dc * (L : ℝ)) / (9 * (((L : ℝ) - 1) * ((L : ℝ) - 2))) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hLeft, hRight]
    have htail :
        (14 * (K : ℝ) ^ dc * (L : ℝ)) / (9 * (((L : ℝ) - 1) * ((L : ℝ) - 2))) ≤
        (56 * (K : ℝ) ^ dc) / (9 * (L : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : (0 : ℝ) ≤ 14 * (K : ℝ) ^ dc := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdenBound hnn
      linarith
    linarith
  let B : ℝ := (8 : ℝ) / 9 + (56 * (K : ℝ) ^ dc) / (9 * (L : ℝ))
  calc
    mpPauliAvgClassicalWinProb R
        = ∑ i : Fin m, R.weights i * mpPauliDetAvgWinProb (R.circuits i) := rfl
    _ ≤ ∑ i : Fin m, R.weights i * B :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdet (R.circuits i)) (R.nonneg i))
    _ = (∑ i : Fin m, R.weights i) * B := by rw [← Finset.sum_mul]
    _ = B := by rw [R.sum_one, one_mul]

/-- **Unconditional 3D RHG Circuit-Level Advantage Over Randomized `NC^0` Depth `o(log L)`
    on the Exact Pauli-Framed Mermin-Peres Relation (`rhg_beats_randomized_nc0_and_forces_log_depth`):**
    1. Whenever `112 * K^dc + 4 ≤ L`, every randomized depth-`dc`, fan-in-`K` classical circuit
       satisfies `mpPauliAvgClassicalWinProb R < 17 / 18 < 951 / 1000 = rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc`.
    2. Achieving `≥ 17 / 18` (and in particular matching the constant-depth `depth = 6` 3D RHG
       fault-tolerant protocol at `d = 7, p_circ = 1/259200`) forces classical circuit depth
       `Real.log ((L : ℝ) / 112) / Real.log (K : ℝ) ≤ dc` (`dc = Ω(log L)`). -/
theorem rhg_beats_randomized_nc0_and_forces_log_depth :
    (∀ (L K dc m : Nat), 112 * K ^ dc + 4 ≤ L →
      ∀ (R : RandomizedMPPauliGridCircuit L K dc m),
        mpPauliAvgClassicalWinProb R < (17 : ℝ) / 18 ∧
        mpPauliAvgClassicalWinProb R < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc) ∧
    (∀ (L K dc m : Nat), 4 ≤ L → 2 ≤ K →
      ∀ (R : RandomizedMPPauliGridCircuit L K dc m),
        (17 : ℝ) / 18 ≤ mpPauliAvgClassicalWinProb R →
        Real.log ((L : ℝ) / 112) / Real.log (K : ℝ) ≤ (dc : ℝ)) := by
  constructor
  · intro L K dc m hL R
    have hL4 : 4 ≤ L := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hbig : 112 * (K : ℝ) ^ dc < (L : ℝ) := by
      have hnat : 112 * K ^ dc < L := by omega
      exact_mod_cast hnat
    have htail : (56 * (K : ℝ) ^ dc) / (9 * (L : ℝ)) < (1 : ℝ) / 18 := by
      have hden : (0 : ℝ) < 9 * (L : ℝ) := by positivity
      rw [div_lt_iff₀ hden]
      linarith
    have hup := mpPauli_randomized_nc0_upper_bound hL4 R
    have hlt17 : mpPauliAvgClassicalWinProb R < (17 : ℝ) / 18 := by linarith
    have hrhg := rhg_explicit_threshold_beats_eight_ninths.2.2.2.2.1
    exact ⟨hlt17, lt_trans hlt17 hrhg⟩
  · intro L K dc m hL hK R hwin
    have hup := mpPauli_randomized_nc0_upper_bound hL R
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have htail : (1 : ℝ) / 18 ≤ (56 * (K : ℝ) ^ dc) / (9 * (L : ℝ)) := by linarith
    have hden : (0 : ℝ) < 9 * (L : ℝ) := by positivity
    have hmul : ((1 : ℝ) / 18) * (9 * (L : ℝ)) ≤ 56 * (K : ℝ) ^ dc :=
      (le_div_iff₀ hden).mp htail
    have hdiv112 : (L : ℝ) / 112 ≤ (K : ℝ) ^ dc := by linarith
    have hpos112 : (0 : ℝ) < (L : ℝ) / 112 := by positivity
    have hKr : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos hKr
    have hlogLe : Real.log ((L : ℝ) / 112) ≤ Real.log ((K : ℝ) ^ dc) :=
      Real.log_le_log hpos112 hdiv112
    rw [Real.log_pow] at hlogLe
    exact (div_le_iff₀ hlogK).mpr hlogLe

/-- **Direct Join with BGK1 `RandomizedSeparation` (`rhg_clears_bgk1_randomized_nc0_threshold`):**
    Any BGK1 randomized grid circuit `R'` (`QuantumShallowAdvantage.RandomizedGridCircuit`)
    reaching the constant-depth 3D RHG fault-tolerant win probability `951 / 1000` clears `7 / 8`
    and therefore obeys `Real.log ((L : ℝ) / 1728) / Real.log (K : ℝ) ≤ dc`. -/
theorem rhg_clears_bgk1_randomized_nc0_threshold {L K dc m : Nat} (hL : 6 ≤ L) (hK : 2 ≤ K)
    (R' : QuantumShallowAdvantage.RandomizedGridCircuit L K dc m)
    (hMatch : rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ≤
      QuantumShallowAdvantage.avgClassicalWinProb R') :
    Real.log ((L : ℝ) / 1728) / Real.log (K : ℝ) ≤ (dc : ℝ) := by
  have h78 : (7 : ℝ) / 8 ≤ QuantumShallowAdvantage.avgClassicalWinProb R' :=
    le_trans (le_of_lt rhg_explicit_threshold_beats_eight_ninths.2.2.2.2.2.1) hMatch
  exact QuantumShallowAdvantage.bgk_classical_depth_log_lower_bound hL hK R' h78

end FaultTolerantShallowQuantum
