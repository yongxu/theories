/-
Copyright (c) 2026 Theories Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import QuantumShallowAdvantage.MerminPeresL1
import Becoming.Kernel.Modal
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic

/-!
# BGK2: Noisy Rotated-Surface CSS Mermin-Peres Nonlocality Protection (`NoisyCSSMerminPeres`)

Formalizes the complete analytical quantum-over-classical separation for the noisy
Mermin-Peres Magic Square protected by the odd-distance `[[d^2, 1, d]]` rotated
surface CSS code (porting and analytically proving the `NG1` Gate B2 construction):

1. **Randomized LHV Ceiling (`mp_randomized_lhv_le_eight_ninths`):**
   Every finite convex mixture over classical deterministic Mermin-Peres strategies
   achieves average winning probability at most `8 / 9` across the 9 queries.
2. **Exact Noiseless 4-Qubit `{CNOT, H, Z-meas}` Born Win `= 1` (`mp_quantum_win_prob_one`):**
   Starting from two Bell pairs `|\Phi+>_{0,2} \otimes |\Phi+>_{1,3}`, all 9 explicit
   local `{CNOT, H}` measurement circuits achieve exact row parity `+1`, column parity
   `(+1, +1, -1)`, and Born intersection winning probability `1`.
3. **Arbitrary Odd-`d = 2*t + 1` (`d >= 3`) Rotated Surface `[[d^2, 1, d]]` CSS Code:**
   - `rotatedSurface_css_commute`: every X-check and Z-check overlap on an even number
     of data qubits (`0` or `2`).
   - `rotatedSurface_rot90_checks_iff`, `rotatedSurface_rot90_support`, and
     `rotatedSurface_rot90_xLogical_equiv_zLogical`: coordinate rotation
     `rot90(r, c) = (c, d - 1 - r)` maps X-checks bijectively to Z-checks and sends
     `X_L` (row `0`) to `Z_L` (col `0`) modulo the XOR of all Z-checks.
   - `rotatedSurface_zDistance_ge_d` and `rotatedSurface_xDistance_ge_d`: every non-trivial
     Z-logical (resp. X-logical) operator has Hamming weight at least `d`.
   - `rotatedSurface_decoder_recovers_below_half_distance`: a constructive minimum-weight
     syndrome decoder recovers every physical error of Hamming weight at most `t = (d - 1) / 2`.
4. **Analytical Binomial Tail Bound & Strict Separation Over `8 / 9`:**
   - `bernoulli_tail_le_choose_pow`: exact i.i.d. Bernoulli(`q`) tail bound
     `P(weight >= k) <= C(n, k) * q^k` for all `n, k` and `q in [0, 1]`.
   - `noisy_css_mp_win_prob_ge`: 4-patch encoded winning probability is at least
     `1 - 4 * C(d^2, t + 1) * q^(t + 1)`.
   - `noisy_css_d3_beats_eight_ninths_at_q0`: at effective fault rate `q0 = 1/40`
     (e.g., `5 * p0` at `p0 = 1/200`), `d = 3` guarantees win probability `>= 91/100 > 8/9`.
   - `noisy_css_d3_d5_d7_monotone_at_q1`: at `q1 = 1/100`, all three distances
     `d in {3, 5, 7}` exceed `8/9` and satisfy strict error suppression `d=7 < d=5 < d=3`.
5. **Scope Firewalls (`[Open]` Honesty):**
   - `bgk2_code_capacity_prep_not_entails_full_rhg`: single-round code-capacity
     stabilizer prep does not entail full 3D RHG circuit-level fault tolerance.
   - `bgk2_noisy_separation_not_entails_p_ne_bqp`: does not entail `P != BQP`.
   - `bgk2_finite_noise_benchmark_prefix_wall`: Firewall 1 (Finite does not entail Eternal).
   - `bgk2_evaluative_non_entails`: Firewall 2 (Dynamics does not entail Orientation).
-/

namespace QuantumShallowAdvantage

open scoped BigOperators

/-! ## Section 1: Randomized Classical LHV Ceiling (`<= 8 / 9`) -/

/-- Boolean-valued Mermin-Peres win indicator as a real number in `{0, 1}`. -/
noncomputable def mpDetWinReal (s : DetMPStrategy) (r c : MPIdx) : ℝ :=
  if mpDetWins s r c = true then 1 else 0

/-- Sum of a real function across all 9 Mermin-Peres queries `(r, c)`. -/
def mpSumNine (f : MPIdx → MPIdx → ℝ) : ℝ :=
  f MPIdx.zero MPIdx.zero + f MPIdx.zero MPIdx.one + f MPIdx.zero MPIdx.two +
  f MPIdx.one  MPIdx.zero + f MPIdx.one  MPIdx.one + f MPIdx.one  MPIdx.two +
  f MPIdx.two  MPIdx.zero + f MPIdx.two  MPIdx.one + f MPIdx.two  MPIdx.two

theorem mpCountTrue_cast_sum (xs : List Bool) :
    ((mpCountTrue xs : Nat) : ℝ) =
      (xs.map (fun b => if b = true then (1 : ℝ) else 0)).sum := by
  induction xs with
  | nil => simp [mpCountTrue]
  | cons b xs ih =>
    cases b with
    | false => simp [mpCountTrue, ih]
    | true => simp [mpCountTrue, ih, add_comm]

theorem mpDetWinCount_eq_sumNine (s : DetMPStrategy) :
    ((mpDetWinCount s : Nat) : ℝ) = mpSumNine (mpDetWinReal s) := by
  unfold mpDetWinCount
  rw [mpCountTrue_cast_sum]
  simp only [allMPQueries, mpSumNine, mpDetWinReal, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  ring

/-- Finite convex mixture (shared randomness) over deterministic Mermin-Peres strategies. -/
structure RandomizedMPStrategy where
  numStrats : Nat
  strats : Fin numStrats → DetMPStrategy
  weights : Fin numStrats → ℝ
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum_one : (∑ i : Fin numStrats, weights i) = 1

/-- Winning probability of a randomized LHV strategy on query `(r, c)`. -/
noncomputable def mpRandomizedQueryWinProb (rng : RandomizedMPStrategy) (r c : MPIdx) : ℝ :=
  ∑ i : Fin rng.numStrats, rng.weights i * mpDetWinReal (rng.strats i) r c

/-- Uniformly averaged winning probability across all 9 Mermin-Peres queries. -/
noncomputable def mpRandomizedAvgWinProb (rng : RandomizedMPStrategy) : ℝ :=
  ((1 : ℝ) / 9) * mpSumNine (mpRandomizedQueryWinProb rng)

/-- Exact convex linearity of the 9-query Mermin-Peres winning average. -/
theorem mpRandomizedAvgWinProb_eq_convex (rng : RandomizedMPStrategy) :
    mpRandomizedAvgWinProb rng =
      ((1 : ℝ) / 9) *
        ∑ i : Fin rng.numStrats, rng.weights i * ((mpDetWinCount (rng.strats i) : Nat) : ℝ) := by
  unfold mpRandomizedAvgWinProb mpSumNine mpRandomizedQueryWinProb
  congr 1
  simp_rw [mpDetWinCount_eq_sumNine, mpSumNine]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Randomized LHV ceiling: every shared-randomness classical strategy achieves
    uniform average winning probability at most `8 / 9`. -/
theorem mp_randomized_lhv_le_eight_ninths (rng : RandomizedMPStrategy) :
    mpRandomizedAvgWinProb rng ≤ (8 : ℝ) / 9 := by
  rw [mpRandomizedAvgWinProb_eq_convex]
  have hsum :
      (∑ i : Fin rng.numStrats, rng.weights i * ((mpDetWinCount (rng.strats i) : Nat) : ℝ)) ≤
        ∑ i : Fin rng.numStrats, rng.weights i * (8 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have hc : ((mpDetWinCount (rng.strats i) : Nat) : ℝ) ≤ (8 : ℝ) := by
      exact_mod_cast mp_det_win_count_le_eight (rng.strats i)
    exact mul_le_mul_of_nonneg_left hc (rng.weights_nonneg i)
  have hbound :
      (∑ i : Fin rng.numStrats, rng.weights i * ((mpDetWinCount (rng.strats i) : Nat) : ℝ)) ≤ 8 := by
    calc
      (∑ i : Fin rng.numStrats, rng.weights i * ((mpDetWinCount (rng.strats i) : Nat) : ℝ))
          ≤ ∑ i : Fin rng.numStrats, rng.weights i * (8 : ℝ) := hsum
      _ = (∑ i : Fin rng.numStrats, rng.weights i) * 8 := by rw [← Finset.sum_mul]
      _ = 8 := by rw [rng.weights_sum_one, one_mul]
  linarith

/-! ## Section 2: Exact Noiseless 4-Qubit `{CNOT, H, Z-meas}` Born Win `= 1` -/

/-- Exact `1 / sqrt 2` scalar over `ℝ`. -/
noncomputable def mpInvSqrt2 : ℝ := 1 / Real.sqrt 2

theorem mpInvSqrt2_pow_two : mpInvSqrt2 ^ 2 = (1 : ℝ) / 2 := by
  rw [mpInvSqrt2, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem mpInvSqrt2_pow_six : mpInvSqrt2 ^ 6 = (1 : ℝ) / 8 := by
  have h : mpInvSqrt2 ^ 6 = (mpInvSqrt2 ^ 2) ^ 3 := by ring
  rw [h, mpInvSqrt2_pow_two]
  norm_num

/-- Total Boolean-branch sum over `Bool`. -/
def sumBool (f : Bool → ℝ) : ℝ :=
  f false + f true

/-- Total Boolean-branch sum over 4 qubits `(z0, z1, z2, z3)`. -/
def sumBool4 (f : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  sumBool fun z0 => sumBool fun z1 => sumBool fun z2 => sumBool fun z3 => f z0 z1 z2 z3

/-- Branchless Boolean conditional selector that simplifies by definition. -/
def mpSel {α : Type} : Bool → α → α → α
  | true,  a, _ => a
  | false, _, b => b

/-- Initial 2 Bell pairs `|\Phi+>_{0,2} \otimes |\Phi+>_{1,3}` on 4 qubits. -/
noncomputable def mpBellInit (b0 b1 b2 b3 : Bool) : ℝ :=
  mpSel (mpBoolEq b0 b2 && mpBoolEq b1 b3) ((1 : ℝ) / 2) 0

/-- Physical `H` gate on qubit 0. -/
noncomputable def applyH0 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mpInvSqrt2 * (ψ false b1 b2 b3 + mpSel b0 (-1) 1 * ψ true b1 b2 b3)

/-- Physical `H` gate on qubit 1. -/
noncomputable def applyH1 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mpInvSqrt2 * (ψ b0 false b2 b3 + mpSel b1 (-1) 1 * ψ b0 true b2 b3)

/-- Physical `H` gate on qubit 2. -/
noncomputable def applyH2 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mpInvSqrt2 * (ψ b0 b1 false b3 + mpSel b2 (-1) 1 * ψ b0 b1 true b3)

/-- Physical `H` gate on qubit 3. -/
noncomputable def applyH3 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  mpInvSqrt2 * (ψ b0 b1 b2 false + mpSel b3 (-1) 1 * ψ b0 b1 b2 true)

/-- Physical `CNOT(0 -> 1)`. -/
def applyCNOT01 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  ψ b0 (xor b0 b1) b2 b3

/-- Physical `CNOT(2 -> 3)`. -/
def applyCNOT23 (ψ : Bool → Bool → Bool → Bool → ℝ) (b0 b1 b2 b3 : Bool) : ℝ :=
  ψ b0 b1 b2 (xor b2 b3)

/-- Alice's local circuit state for row query `r`. -/
noncomputable def mpAliceCircuit (r : MPIdx) (ψ : Bool → Bool → Bool → Bool → ℝ) :
    Bool → Bool → Bool → Bool → ℝ :=
  match r with
  | MPIdx.zero => ψ
  | MPIdx.one  => applyH1 (applyH0 ψ)
  | MPIdx.two  => applyH0 (applyCNOT01 (applyH1 ψ))

/-- Full 4-qubit Mermin-Peres statevector before `Z`-basis readout for query `(r, c)`. -/
noncomputable def mpCircuitState (r c : MPIdx) : Bool → Bool → Bool → Bool → ℝ :=
  match c with
  | MPIdx.zero => applyH2 (mpAliceCircuit r mpBellInit)
  | MPIdx.one  => applyH3 (mpAliceCircuit r mpBellInit)
  | MPIdx.two  => applyH2 (applyCNOT23 (mpAliceCircuit r mpBellInit))

/-- Alice's post-processed 3-bit row triple from Z-readouts `(z0, z1)`. -/
def mpAliceRowTuple (r : MPIdx) (z0 z1 : Bool) : Bool × Bool × Bool :=
  match r with
  | MPIdx.zero => (z1, z0, xor z0 z1)
  | MPIdx.one  => (z0, z1, xor z0 z1)
  | MPIdx.two  => (z0, z1, xor z0 z1)

/-- Bob's post-processed 3-bit column triple from Z-readouts `(z2, z3)`. -/
def mpBobColTuple (c : MPIdx) (z2 z3 : Bool) : Bool × Bool × Bool :=
  match c with
  | MPIdx.zero => (z3, z2, xor z2 z3)
  | MPIdx.one  => (z2, z3, xor z2 z3)
  | MPIdx.two  => (z3, z2, !(xor z2 z3))

/-- Indexed component `c` of a 3-tuple. -/
def mpTupleAt (t : Bool × Bool × Bool) : MPIdx → Bool
  | MPIdx.zero => t.1
  | MPIdx.one  => t.2.1
  | MPIdx.two  => t.2.2

/-- Exact Boolean predicate checking all three Mermin-Peres rules on readout `(z0, z1, z2, z3)`:
    row parity `+1`, column target parity (`+1, +1, -1`), and shared intersection agreement. -/
def mpQuantumOutcomeWins (r c : MPIdx) (z0 z1 z2 z3 : Bool) : Bool :=
  let a := mpAliceRowTuple r z0 z1
  let b := mpBobColTuple c z2 z3
  let rowOk := mpBoolEq (xor a.1 (xor a.2.1 a.2.2)) false
  let colOk := mpBoolEq (xor b.1 (xor b.2.1 b.2.2)) (mpColTargetParity c)
  let agree := mpBoolEq (mpTupleAt a c) (mpTupleAt b r)
  rowOk && (colOk && agree)

/-- For every query `(r, c)`, Alice's row parity and Bob's column parity are always valid
    on all Z-basis measurement outcomes. -/
theorem mpQuantumRowColParities_always_valid (r c : MPIdx) (z0 z1 z2 z3 : Bool) :
    mpBoolEq (xor (mpAliceRowTuple r z0 z1).1
      (xor (mpAliceRowTuple r z0 z1).2.1 (mpAliceRowTuple r z0 z1).2.2)) false = true ∧
    mpBoolEq (xor (mpBobColTuple c z2 z3).1
      (xor (mpBobColTuple c z2 z3).2.1 (mpBobColTuple c z2 z3).2.2)) (mpColTargetParity c) = true := by
  cases r <;> cases c <;> cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> exact ⟨rfl, rfl⟩

/-- Exact Born winning probability of the noiseless 4-qubit `{CNOT, H, Z-meas}` circuit on `(r, c)`. -/
noncomputable def mpQuantumQueryWinProb (r c : MPIdx) : ℝ :=
  sumBool4 fun z0 z1 z2 z3 =>
    mpSel (mpQuantumOutcomeWins r c z0 z1 z2 z3) ((mpCircuitState r c z0 z1 z2 z3) ^ 2) 0

theorem mp_quantum_win_prob_one_cell_00 : mpQuantumQueryWinProb MPIdx.zero MPIdx.zero = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH2, mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_two]
  norm_num

theorem mp_quantum_win_prob_one_cell_01 : mpQuantumQueryWinProb MPIdx.zero MPIdx.one = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH3, mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_two]
  norm_num

theorem mp_quantum_win_prob_one_cell_02 : mpQuantumQueryWinProb MPIdx.zero MPIdx.two = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH2, applyCNOT23, mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_two]
  norm_num

theorem mp_quantum_win_prob_one_cell_10 : mpQuantumQueryWinProb MPIdx.one MPIdx.zero = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH0, applyH1, applyH2, mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_six]
  norm_num

theorem mp_quantum_win_prob_one_cell_11 : mpQuantumQueryWinProb MPIdx.one MPIdx.one = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH0, applyH1, applyH3, mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_six]
  norm_num

theorem mp_quantum_win_prob_one_cell_12 : mpQuantumQueryWinProb MPIdx.one MPIdx.two = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH0, applyH1, applyH2, applyCNOT23,
    mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_six]
  norm_num

theorem mp_quantum_win_prob_one_cell_20 : mpQuantumQueryWinProb MPIdx.two MPIdx.zero = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH0, applyH1, applyH2, applyCNOT01,
    mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_six]
  norm_num

theorem mp_quantum_win_prob_one_cell_21 : mpQuantumQueryWinProb MPIdx.two MPIdx.one = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH0, applyH1, applyH3, applyCNOT01,
    mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_six]
  norm_num

theorem mp_quantum_win_prob_one_cell_22 : mpQuantumQueryWinProb MPIdx.two MPIdx.two = 1 := by
  dsimp only [mpQuantumQueryWinProb, sumBool4, sumBool,
    mpQuantumOutcomeWins, mpAliceRowTuple, mpBobColTuple, mpTupleAt, mpColTargetParity,
    mpCircuitState, mpAliceCircuit, applyH0, applyH1, applyH2, applyCNOT01, applyCNOT23,
    mpBellInit, mpBoolEq, mpSel]
  ring_nf
  rw [mpInvSqrt2_pow_six]
  norm_num

/-- Every query `(r, c)` of the explicit `{CNOT, H, Z-meas}` 4-qubit circuit has Born win probability `1`. -/
theorem mp_quantum_win_prob_one (r c : MPIdx) : mpQuantumQueryWinProb r c = 1 := by
  cases r <;> cases c
  · exact mp_quantum_win_prob_one_cell_00
  · exact mp_quantum_win_prob_one_cell_01
  · exact mp_quantum_win_prob_one_cell_02
  · exact mp_quantum_win_prob_one_cell_10
  · exact mp_quantum_win_prob_one_cell_11
  · exact mp_quantum_win_prob_one_cell_12
  · exact mp_quantum_win_prob_one_cell_20
  · exact mp_quantum_win_prob_one_cell_21
  · exact mp_quantum_win_prob_one_cell_22

/-- Uniform average over all 9 queries of the noiseless 4-qubit Mermin-Peres circuit equals `1`. -/
theorem mp_quantum_avg_win_prob_one :
    ((1 : ℝ) / 9) * mpSumNine mpQuantumQueryWinProb = 1 := by
  unfold mpSumNine
  simp only [mp_quantum_win_prob_one]
  norm_num

/-! ## Section 3: Arbitrary Odd-`d = 2*t + 1` Rotated Surface `[[d^2, 1, d]]` CSS Code -/

/-- List XOR parity helper with zero typeclass assumptions. -/
def listXor : List Bool → Bool
  | [] => false
  | b :: bs => xor b (listXor bs)

theorem listXor_append (xs ys : List Bool) :
    listXor (xs ++ ys) = xor (listXor xs) (listXor ys) := by
  induction xs with
  | nil => simp [listXor]
  | cons b xs ih =>
    simp only [List.cons_append, listXor, ih, Bool.xor_assoc]

theorem listXor_map_xor {α : Type} (xs : List α) (f g : α → Bool) :
    listXor (xs.map fun x => xor (f x) (g x)) =
      xor (listXor (xs.map f)) (listXor (xs.map g)) := by
  induction xs with
  | nil => simp [listXor]
  | cons x xs ih =>
    simp only [List.map_cons, listXor, ih]
    cases f x <;> cases g x <;> cases listXor (xs.map f) <;> cases listXor (xs.map g) <;> rfl

theorem listXor_map_false {α : Type} (xs : List α) (f : α → Bool)
    (h : ∀ x ∈ xs, f x = false) : listXor (xs.map f) = false := by
  induction xs with
  | nil => simp [listXor]
  | cons x xs ih =>
    simp only [List.map_cons, listXor]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]; rfl

theorem listXor_map_congr {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) : listXor (xs.map f) = listXor (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listXor]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listXor_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    listXor (xs.map fun x => listXor (ys.map fun y => f x y)) =
      listXor (ys.map fun y => listXor (xs.map fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listXor]
    symm
    apply listXor_map_false
    intro _ _
    rfl
  | cons x xs ih =>
    simp only [List.map_cons, listXor, ih]
    symm
    exact listXor_map_xor ys (fun y => f x y) (fun y => listXor (xs.map fun x' => f x' y))

theorem listXor_true_exists {α : Type} (xs : List α) (f : α → Bool)
    (h : listXor (xs.map f) = true) : ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp [listXor] at h
  | cons x xs ih =>
    cases hfx : f x with
    | true => exact ⟨x, by simp, hfx⟩
    | false =>
      simp only [List.map_cons, listXor, hfx, Bool.false_xor] at h
      obtain ⟨y, hy, hfy⟩ := ih h
      exact ⟨y, by simp [hy], hfy⟩

theorem listXor_range_unique (n k : Nat) (f : Nat → Bool) (hk : k < n)
    (hzero : ∀ m, m ≠ k → f m = false) :
    listXor ((List.range n).map f) = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rw [List.range_succ, List.map_append, listXor_append]
    simp only [List.map_cons, List.map_nil, listXor, Bool.xor_false]
    by_cases hkn : k = n
    · rcases hkn with rfl
      have hpre : ∀ m ∈ List.range k, f m = false := by
        intro m hm
        have hmn : m < k := List.mem_range.mp hm
        exact hzero m (Nat.ne_of_lt hmn)
      rw [listXor_map_false (List.range k) f hpre, Bool.false_xor]
    · have hk' : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      rw [ih hk', hzero n (Ne.symm hkn), Bool.xor_false]

theorem listXor_range_pair (n k : Nat) (f : Nat → Bool) (hk : k + 1 < n)
    (hzero : ∀ m, m ≠ k → m ≠ k + 1 → f m = false) :
    listXor ((List.range n).map f) = xor (f k) (f (k + 1)) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero (k + 1) hk)
  | succ n ih =>
    rw [List.range_succ, List.map_append, listXor_append]
    simp only [List.map_cons, List.map_nil, listXor, Bool.xor_false]
    by_cases hk1 : k + 1 = n
    · have hfn : f n = f (k + 1) := by rw [hk1]
      have hpre : ∀ m ∈ List.range n, f m = if m = k then f k else false := by
        intro m hm
        have hmn : m < k + 1 := by
          have hmlt : m < n := List.mem_range.mp hm
          omega
        by_cases hmk : m = k
        · simp [hmk]
        · simp [hmk, hzero m hmk (Nat.ne_of_lt hmn)]
      rw [listXor_map_congr (List.range n) f (fun m => if m = k then f k else false) hpre]
      have huniq :
          listXor ((List.range n).map fun m => if m = k then f k else false) = f k := by
        have hklt : k < n := by omega
        have hres := listXor_range_unique n k (fun m => if m = k then f k else false) hklt (by
          intro m hm
          simp [hm])
        simpa using hres
      rw [huniq, hfn]
    · have hk' : k + 1 < n := by omega
      have hfn : f n = false := hzero n (by omega) (by omega)
      rw [ih hk', hfn, Bool.xor_false]

/-- Boolean membership of coordinate `x` in shifted plaquette index `k` (`k = coord + 1`). -/
def inPlaqCoord (k x : Nat) : Bool :=
  decide (x + 1 = k ∨ x = k)

/-- Boolean support of rotated-surface plaquette `(i, j)` on qubit `(r, c)`. -/
def inPlaqB {d : Nat} (i j : Nat) (q : Fin d × Fin d) : Bool :=
  inPlaqCoord i q.1.val && inPlaqCoord j q.2.val

/-- Valid Z-stabilizer plaquette `(i, j)` in the `d x d` rotated surface code. -/
def isZCheck (d i j : Nat) : Bool :=
  decide (i ≤ d ∧ 0 < j ∧ j < d ∧ (i + j) % 2 = 0)

/-- Valid X-stabilizer plaquette `(i, j)` in the `d x d` rotated surface code. -/
def isXCheck (d i j : Nat) : Bool :=
  decide (0 < i ∧ i < d ∧ j ≤ d ∧ (i + j) % 2 = 1)

theorem isZCheck_and_inPlaqB_eq (d i j : Nat) (r c : Fin d)
    (hid : i ≤ d) (hj0 : 0 < j) (hjd : j < d)
    (hiq : r.val + 1 = i ∨ r.val = i) (hjq : c.val + 1 = j ∨ c.val = j) :
    (isZCheck d i j && inPlaqB i j (r, c)) = decide ((i + j) % 2 = 0) := by
  have hp : inPlaqB i j (r, c) = true := by
    simp only [inPlaqB, inPlaqCoord, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hiq, hjq⟩
  rw [hp, Bool.and_true]
  by_cases hmod : (i + j) % 2 = 0
  · rw [decide_eq_true hmod]
    exact decide_eq_true ⟨hid, hj0, hjd, hmod⟩
  · have hf : isZCheck d i j = false := by
      simp only [isZCheck, decide_eq_false_iff_not]; intro h; exact hmod h.2.2.2
    rw [hf, decide_eq_false hmod]

theorem isXCheck_and_inPlaqB_eq (d i j : Nat) (r c : Fin d)
    (hi0 : 0 < i) (hid : i < d) (hjd : j ≤ d)
    (hiq : r.val + 1 = i ∨ r.val = i) (hjq : c.val + 1 = j ∨ c.val = j) :
    (isXCheck d i j && inPlaqB i j (r, c)) = decide ((i + j) % 2 = 1) := by
  have hp : inPlaqB i j (r, c) = true := by
    simp only [inPlaqB, inPlaqCoord, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hiq, hjq⟩
  rw [hp, Bool.and_true]
  by_cases hmod : (i + j) % 2 = 1
  · rw [decide_eq_true hmod]
    exact decide_eq_true ⟨hi0, hid, hjd, hmod⟩
  · have hf : isXCheck d i j = false := by
      simp only [isXCheck, decide_eq_false_iff_not]; intro h; exact hmod h.2.2.2
    rw [hf, decide_eq_false hmod]

theorem inPlaqCoord_self_card_two {d k : Nat} (hk0 : 0 < k) (hkd : k < d) :
    (Finset.univ.filter fun x : Fin d => inPlaqCoord k x.val && inPlaqCoord k x.val).card = 2 := by
  let a : Fin d := ⟨k - 1, by omega⟩
  let b : Fin d := ⟨k, hkd⟩
  have hne : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change k - 1 = k at hv
    omega
  have hset :
      (Finset.univ.filter fun x : Fin d => inPlaqCoord k x.val && inPlaqCoord k x.val) =
        ({a, b} : Finset (Fin d)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_self,
      inPlaqCoord, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, a, b]
    omega
  rw [hset, Finset.card_pair hne]

/-- CSS commutativity: every Z-check plaquette `(i, j)` and every X-check plaquette `(k, l)`
    in the `d x d` rotated surface code overlap on an even number (`0` or `2`) of data qubits. -/
theorem rotatedSurface_css_commute (d i j k l : Nat)
    (hz : isZCheck d i j = true) (hx : isXCheck d k l = true) :
    (Finset.univ.filter fun q : Fin d × Fin d => inPlaqB i j q && inPlaqB k l q).card % 2 = 0 := by
  simp only [isZCheck, isXCheck, decide_eq_true_eq] at hz hx
  rcases hz with ⟨-, hj0, hjd, hzij⟩
  rcases hx with ⟨hk0, hkd, -, hxkl⟩
  let rowSet : Finset (Fin d) := Finset.univ.filter fun r : Fin d => inPlaqCoord i r.val && inPlaqCoord k r.val
  let colSet : Finset (Fin d) := Finset.univ.filter fun c : Fin d => inPlaqCoord j c.val && inPlaqCoord l c.val
  have hprod :
      (Finset.univ.filter fun q : Fin d × Fin d => inPlaqB i j q && inPlaqB k l q) =
        rowSet ×ˢ colSet := by
    ext q
    simp only [rowSet, colSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, inPlaqB, Bool.and_eq_true]
    tauto
  rw [hprod, Finset.card_product]
  by_cases hre : rowSet = ∅
  · simp [hre]
  · by_cases hce : colSet = ∅
    · simp [hce]
    · obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr hre
      obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hce
      simp only [rowSet, colSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, inPlaqCoord, decide_eq_true_eq] at hr0 hc0
      have hik : i = k ∨ i = k + 1 ∨ k = i + 1 := by omega
      have hjl : j = l ∨ j = l + 1 ∨ l = j + 1 := by omega
      rcases hik with rfl | hik'
      · have hcard2 : rowSet.card = 2 := inPlaqCoord_self_card_two hk0 hkd
        rw [hcard2]
        omega
      · rcases hjl with rfl | hjl'
        · have hcard2 : colSet.card = 2 := inPlaqCoord_self_card_two hj0 hjd
          rw [hcard2]
          omega
        · exfalso
          omega

/-- 90-degree clockwise coordinate rotation on `Fin d x Fin d`. -/
def rot90Q {d : Nat} (q : Fin d × Fin d) : Fin d × Fin d :=
  (q.2, ⟨d - 1 - q.1.val, by omega⟩)

/-- `rot90` is an order-4 coordinate rotation that maps Z-checks `(i, j)` bijectively
    to X-checks `(j, d - i)` whenever `d` is odd. -/
theorem rotatedSurface_rot90_checks_iff (d i j : Nat) (hd : d % 2 = 1) (hi : i ≤ d) :
    isZCheck d i j = isXCheck d j (d - i) := by
  simp only [isZCheck, isXCheck]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Coordinate rotation preserves plaquette incidence: `q in plaq(i, j) <-> rot90(q) in plaq(j, d - i)`. -/
theorem rotatedSurface_rot90_support {d : Nat} (i j : Nat) (hi : i ≤ d) (q : Fin d × Fin d) :
    inPlaqB j (d - i) (rot90Q q) = inPlaqB i j q := by
  simp only [inPlaqB, rot90Q, inPlaqCoord]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hq1 : q.1.val < d := q.1.isLt
  omega

/-- Row-0 (`X_L`) mask on qubits `(r, c)`. -/
def xLogicalMask {d : Nat} (q : Fin d × Fin d) : Bool :=
  decide (q.1.val = 0)

/-- Col-0 (`Z_L`) mask on qubits `(r, c)`. -/
def zLogicalMask {d : Nat} (q : Fin d × Fin d) : Bool :=
  decide (q.2.val = 0)

/-- Rightmost-column (`rot90(X_L)`) mask on qubits `(r, c)`. -/
def rightColMask (d : Nat) (q : Fin d × Fin d) : Bool :=
  decide (q.2.val = d - 1)

theorem rot90_maps_xLogical_to_rightCol {d : Nat} (q : Fin d × Fin d) :
    rightColMask d (rot90Q q) = xLogicalMask q := by
  simp only [rightColMask, rot90Q, xLogicalMask]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hq1 : q.1.val < d := q.1.isLt
  omega

/-- Exact stabilizer equivalence: for every `d >= 2`, the XOR of all Z-check plaquettes
    equals `Z_{col 0} \oplus Z_{col (d - 1)}` (`rot90(X_L) = Z_L (mod Z-stabs)`). -/
theorem rotatedSurface_rot90_xLogical_equiv_zLogical (d : Nat) (hd2 : 2 ≤ d)
    (q : Fin d × Fin d) :
    listXor ((List.range (d + 1)).map fun i =>
      listXor ((List.range (d + 1)).map fun j => isZCheck d i j && inPlaqB i j q)) =
      xor (zLogicalMask q) (rightColMask d q) := by
  rcases q with ⟨r, c⟩
  have hrlt : r.val + 1 < d + 1 := Nat.succ_lt_succ r.isLt
  have houter := listXor_range_pair (d + 1) r.val
    (fun i => listXor ((List.range (d + 1)).map fun j => isZCheck d i j && inPlaqB i j (r, c)))
    hrlt
    (by
      intro m hm0 hm1
      apply listXor_map_false
      intro j _
      simp only [inPlaqB, inPlaqCoord]
      have hfalse : decide (r.val + 1 = m ∨ r.val = m) = false := by
        simp only [decide_eq_false_iff_not]
        omega
      simp only [hfalse, Bool.false_and, Bool.and_false])
  rw [houter]
  by_cases hc0 : c.val = 0
  · have hd1 : 1 < d := hd2
    have hinner (i : Nat) :
        listXor ((List.range (d + 1)).map fun j => isZCheck d i j && inPlaqB i j (r, c)) =
          (isZCheck d i 1 && inPlaqB i 1 (r, c)) := by
      apply listXor_range_unique (d + 1) 1
      · omega
      · intro m hm1
        simp only [isZCheck, inPlaqB, inPlaqCoord]
        by_cases hmd : 0 < m ∧ m < d
        · have hf : decide (c.val + 1 = m ∨ c.val = m) = false := by
            simp only [decide_eq_false_iff_not]; omega
          simp only [hf, Bool.and_false]
        · have hf : decide (i ≤ d ∧ 0 < m ∧ m < d ∧ (i + m) % 2 = 0) = false := by
            simp only [decide_eq_false_iff_not]; omega
          simp only [hf, Bool.false_and]
    dsimp only
    rw [hinner r.val, hinner (r.val + 1)]
    have h1 : (isZCheck d r.val 1 && inPlaqB r.val 1 (r, c)) = decide ((r.val + 1) % 2 = 0) :=
      isZCheck_and_inPlaqB_eq d r.val 1 r c
        (Nat.le_of_lt r.isLt) Nat.zero_lt_one hd1 (Or.inr rfl) (Or.inl (by omega))
    have h2 : (isZCheck d (r.val + 1) 1 && inPlaqB (r.val + 1) 1 (r, c)) = decide ((r.val + 2) % 2 = 0) :=
      isZCheck_and_inPlaqB_eq d (r.val + 1) 1 r c
        r.isLt Nat.zero_lt_one hd1 (Or.inl rfl) (Or.inl (by omega))
    rw [h1, h2]
    have hpar : xor (decide ((r.val + 1) % 2 = 0)) (decide ((r.val + 2) % 2 = 0)) = true := by
      by_cases hmod : (r.val + 1) % 2 = 0
      · have hnext : (r.val + 2) % 2 ≠ 0 := by omega
        rw [decide_eq_true hmod, decide_eq_false hnext]; rfl
      · have hnext : (r.val + 2) % 2 = 0 := by omega
        rw [decide_eq_false hmod, decide_eq_true hnext]; rfl
    have hz : zLogicalMask (r, c) = true := by
      simp only [zLogicalMask, decide_eq_true_eq]; exact hc0
    have hrc : rightColMask d (r, c) = false := by
      simp only [rightColMask, decide_eq_false_iff_not]; omega
    rw [hpar, hz, hrc]
    rfl
  · by_cases hclast : c.val = d - 1
    · have hinner (i : Nat) :
          listXor ((List.range (d + 1)).map fun j => isZCheck d i j && inPlaqB i j (r, c)) =
            (isZCheck d i (d - 1) && inPlaqB i (d - 1) (r, c)) := by
        apply listXor_range_unique (d + 1) (d - 1)
        · omega
        · intro m hm1
          simp only [isZCheck, inPlaqB, inPlaqCoord]
          by_cases hmd : 0 < m ∧ m < d
          · have hf : decide (c.val + 1 = m ∨ c.val = m) = false := by
              simp only [decide_eq_false_iff_not]; omega
            simp only [hf, Bool.and_false]
          · have hf : decide (i ≤ d ∧ 0 < m ∧ m < d ∧ (i + m) % 2 = 0) = false := by
              simp only [decide_eq_false_iff_not]; omega
            simp only [hf, Bool.false_and]
      dsimp only
      rw [hinner r.val, hinner (r.val + 1)]
      have h1 : (isZCheck d r.val (d - 1) && inPlaqB r.val (d - 1) (r, c)) =
          decide ((r.val + (d - 1)) % 2 = 0) :=
        isZCheck_and_inPlaqB_eq d r.val (d - 1) r c
          (Nat.le_of_lt r.isLt) (by omega) (by omega) (Or.inr rfl) (Or.inr hclast)
      have h2 : (isZCheck d (r.val + 1) (d - 1) && inPlaqB (r.val + 1) (d - 1) (r, c)) =
          decide ((r.val + 1 + (d - 1)) % 2 = 0) :=
        isZCheck_and_inPlaqB_eq d (r.val + 1) (d - 1) r c
          r.isLt (by omega) (by omega) (Or.inl rfl) (Or.inr hclast)
      rw [h1, h2]
      have hpar : xor (decide ((r.val + (d - 1)) % 2 = 0)) (decide ((r.val + 1 + (d - 1)) % 2 = 0)) = true := by
        by_cases hmod : (r.val + (d - 1)) % 2 = 0
        · have hnext : (r.val + 1 + (d - 1)) % 2 ≠ 0 := by omega
          rw [decide_eq_true hmod, decide_eq_false hnext]; rfl
        · have hnext : (r.val + 1 + (d - 1)) % 2 = 0 := by omega
          rw [decide_eq_false hmod, decide_eq_true hnext]; rfl
      have hz : zLogicalMask (r, c) = false := by
        simp only [zLogicalMask, decide_eq_false_iff_not]; exact hc0
      have hrc : rightColMask d (r, c) = true := by
        simp only [rightColMask, decide_eq_true_eq]; exact hclast
      rw [hpar, hz, hrc]
      rfl
    · have hclt : c.val + 1 < d + 1 := by omega
      have hinner (i : Nat) :
          listXor ((List.range (d + 1)).map fun j => isZCheck d i j && inPlaqB i j (r, c)) =
            xor (isZCheck d i c.val && inPlaqB i c.val (r, c))
                (isZCheck d i (c.val + 1) && inPlaqB i (c.val + 1) (r, c)) := by
        apply listXor_range_pair (d + 1) c.val
        · exact hclt
        · intro m hm0 hm1
          simp only [inPlaqB, inPlaqCoord]
          have hf : decide (c.val + 1 = m ∨ c.val = m) = false := by
            simp only [decide_eq_false_iff_not]; omega
          simp only [hf, Bool.and_false]
      dsimp only
      rw [hinner r.val, hinner (r.val + 1)]
      have ha : (isZCheck d r.val c.val && inPlaqB r.val c.val (r, c)) = decide ((r.val + c.val) % 2 = 0) :=
        isZCheck_and_inPlaqB_eq d r.val c.val r c
          (Nat.le_of_lt r.isLt) (Nat.pos_of_ne_zero hc0) c.isLt (Or.inr rfl) (Or.inr rfl)
      have hb : (isZCheck d r.val (c.val + 1) && inPlaqB r.val (c.val + 1) (r, c)) = decide ((r.val + (c.val + 1)) % 2 = 0) :=
        isZCheck_and_inPlaqB_eq d r.val (c.val + 1) r c
          (Nat.le_of_lt r.isLt) (Nat.succ_pos _) (by omega) (Or.inr rfl) (Or.inl rfl)
      have hc' : (isZCheck d (r.val + 1) c.val && inPlaqB (r.val + 1) c.val (r, c)) = decide ((r.val + 1 + c.val) % 2 = 0) :=
        isZCheck_and_inPlaqB_eq d (r.val + 1) c.val r c
          r.isLt (Nat.pos_of_ne_zero hc0) c.isLt (Or.inl rfl) (Or.inr rfl)
      have hd' : (isZCheck d (r.val + 1) (c.val + 1) && inPlaqB (r.val + 1) (c.val + 1) (r, c)) = decide ((r.val + 1 + (c.val + 1)) % 2 = 0) :=
        isZCheck_and_inPlaqB_eq d (r.val + 1) (c.val + 1) r c
          r.isLt (Nat.succ_pos _) (by omega) (Or.inl rfl) (Or.inl rfl)
      rw [ha, hb, hc', hd']
      have htot :
          xor (xor (decide ((r.val + c.val) % 2 = 0)) (decide ((r.val + (c.val + 1)) % 2 = 0)))
              (xor (decide ((r.val + 1 + c.val) % 2 = 0)) (decide ((r.val + 1 + (c.val + 1)) % 2 = 0))) = false := by
        by_cases hmod : (r.val + c.val) % 2 = 0
        · have h1 : (r.val + (c.val + 1)) % 2 ≠ 0 := by omega
          have h2 : (r.val + 1 + c.val) % 2 ≠ 0 := by omega
          have h3 : (r.val + 1 + (c.val + 1)) % 2 = 0 := by omega
          rw [decide_eq_true hmod, decide_eq_false h1, decide_eq_false h2, decide_eq_true h3]; rfl
        · have h1 : (r.val + (c.val + 1)) % 2 = 0 := by omega
          have h2 : (r.val + 1 + c.val) % 2 = 0 := by omega
          have h3 : (r.val + 1 + (c.val + 1)) % 2 ≠ 0 := by omega
          rw [decide_eq_false hmod, decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]; rfl
      have hz : zLogicalMask (r, c) = false := by
        simp only [zLogicalMask, decide_eq_false_iff_not]; exact hc0
      have hrc : rightColMask d (r, c) = false := by
        simp only [rightColMask, decide_eq_false_iff_not]; exact hclast
      rw [htot, hz, hrc]
      rfl

/-- Plaquette parity of a single-Pauli binary error configuration `e` on `(Fin d x Fin d)`. -/
def plaqParity (d : Nat) (e : Fin d × Fin d → Bool) (i j : Nat) : Bool :=
  listXor ((List.finRange d).map fun r =>
    listXor ((List.finRange d).map fun c => inPlaqB i j (r, c) && e (r, c)))

/-- Row parity of an error configuration `e` along row `r`. -/
def rowParity {d : Nat} (e : Fin d × Fin d → Bool) (r : Fin d) : Bool :=
  listXor ((List.finRange d).map fun c => e (r, c))

/-- Column parity of an error configuration `e` along column `c`. -/
def colParity {d : Nat} (e : Fin d × Fin d → Bool) (c : Fin d) : Bool :=
  listXor ((List.finRange d).map fun r => e (r, c))

/-- Logical Z-error flips `X_L` (row 0) iff `rowParity e 0 = true`. -/
def zLogicalFlip (d : Nat) (hd : 0 < d) (e : Fin d × Fin d → Bool) : Bool :=
  rowParity e ⟨0, hd⟩

/-- Logical X-error flips `Z_L` (col 0) iff `colParity e 0 = true`. -/
def xLogicalFlip (d : Nat) (hd : 0 < d) (e : Fin d × Fin d → Bool) : Bool :=
  colParity e ⟨0, hd⟩

/-- Hamming weight (number of faulty qubits) of an error configuration `e : Fin d x Fin d -> Bool`. -/
def hammingWeight (d : Nat) (e : Fin d × Fin d → Bool) : Nat :=
  ((List.finRange d).map fun r => (List.finRange d).countP fun c => e (r, c)).sum

theorem listXor_finRange_pair {d : Nat} (r0 : Nat) (hr : r0 + 1 < d) (f : Fin d → Bool)
    (hzero : ∀ r : Fin d, r.val ≠ r0 → r.val ≠ r0 + 1 → f r = false) :
    listXor ((List.finRange d).map f) = xor (f ⟨r0, by omega⟩) (f ⟨r0 + 1, hr⟩) := by
  have hfin : (List.finRange d).map f =
      (List.range d).map (fun k => if hk : k < d then f ⟨k, hk⟩ else false) := by
    apply List.ext_getElem
    · simp [List.length_finRange, List.length_range]
    · intro idx h1 _
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hkd : idx < d := by simpa [List.length_finRange] using h1
      simp [hkd]
  rw [hfin]
  have hpair := listXor_range_pair d r0
    (fun k => if hk : k < d then f ⟨k, hk⟩ else false) hr
    (by
      intro m hm0 hm1
      by_cases hmd : m < d
      · simp [hmd, hzero ⟨m, hmd⟩ hm0 hm1]
      · simp [hmd])
  rw [hpair]
  simp [hr, Nat.lt_trans (Nat.lt_succ_self r0) hr]

/-- Key invariant: whenever `e` has zero X-syndrome, adjacent rows carry identical Z-error parity. -/
theorem zero_xSyndrome_adjacent_rowParity_eq (d : Nat) (e : Fin d × Fin d → Bool)
    (hx0 : ∀ i j, isXCheck d i j = true → plaqParity d e i j = false)
    (r0 : Nat) (hr : r0 + 1 < d) :
    rowParity e ⟨r0, by omega⟩ = rowParity e ⟨r0 + 1, hr⟩ := by
  have hsum_false :
      listXor ((List.range (d + 1)).map fun j =>
        if isXCheck d (r0 + 1) j = true then plaqParity d e (r0 + 1) j else false) = false := by
    apply listXor_map_false
    intro j _
    by_cases hxj : isXCheck d (r0 + 1) j = true
    · simp [hxj, hx0 (r0 + 1) j hxj]
    · simp [hxj]
  have hrw :
      ((List.range (d + 1)).map fun j =>
        if isXCheck d (r0 + 1) j = true then plaqParity d e (r0 + 1) j else false) =
      ((List.range (d + 1)).map fun j =>
        listXor ((List.finRange d).map fun r =>
          listXor ((List.finRange d).map fun c =>
            isXCheck d (r0 + 1) j && inPlaqB (r0 + 1) j (r, c) && e (r, c)))) := by
    congr 1
    funext j
    by_cases hxj : isXCheck d (r0 + 1) j = true
    · rw [if_pos hxj, hxj]
      simp only [Bool.true_and, plaqParity]
    · have hxf : isXCheck d (r0 + 1) j = false := Bool.eq_false_iff.mpr hxj
      rw [if_neg hxj]
      simp only [hxf, Bool.false_and]
      symm
      apply listXor_map_false
      intro _ _
      apply listXor_map_false
      intro _ _
      rfl
  rw [hrw] at hsum_false
  rw [listXor_swap] at hsum_false
  have hcol_each (r : Fin d) :
      listXor ((List.range (d + 1)).map fun j =>
        listXor ((List.finRange d).map fun c =>
          isXCheck d (r0 + 1) j && inPlaqB (r0 + 1) j (r, c) && e (r, c))) =
      listXor ((List.finRange d).map fun c =>
        decide (r.val = r0 ∨ r.val = r0 + 1) && e (r, c)) := by
    rw [listXor_swap]
    apply listXor_map_congr
    intro c _
    have hclt : c.val + 1 < d + 1 := Nat.succ_lt_succ c.isLt
    have hpair := listXor_range_pair (d + 1) c.val
      (fun j => (isXCheck d (r0 + 1) j && inPlaqB (r0 + 1) j (r, c)) && e (r, c)) hclt
      (by
        intro m hm0 hm1
        simp only [inPlaqB, inPlaqCoord]
        have hf : decide (c.val + 1 = m ∨ c.val = m) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp only [hf, Bool.false_and, Bool.and_false])
    rw [hpair]
    by_cases hrm : r.val = r0 ∨ r.val = r0 + 1
    · have hxc0 : (isXCheck d (r0 + 1) c.val && inPlaqB (r0 + 1) c.val (r, c)) =
          decide ((r0 + 1 + c.val) % 2 = 1) :=
        isXCheck_and_inPlaqB_eq d (r0 + 1) c.val r c
          (Nat.succ_pos _) hr (Nat.le_of_lt c.isLt) (by omega) (Or.inr rfl)
      have hxc1 : (isXCheck d (r0 + 1) (c.val + 1) && inPlaqB (r0 + 1) (c.val + 1) (r, c)) =
          decide ((r0 + 1 + (c.val + 1)) % 2 = 1) :=
        isXCheck_and_inPlaqB_eq d (r0 + 1) (c.val + 1) r c
          (Nat.succ_pos _) hr c.isLt (by omega) (Or.inl rfl)
      have htrue :
          xor (decide ((r0 + 1 + c.val) % 2 = 1))
              (decide ((r0 + 1 + (c.val + 1)) % 2 = 1)) = true := by
        by_cases hmod : (r0 + 1 + c.val) % 2 = 1
        · have hnext : (r0 + 1 + (c.val + 1)) % 2 ≠ 1 := by omega
          rw [decide_eq_true hmod, decide_eq_false hnext]; rfl
        · have hnext : (r0 + 1 + (c.val + 1)) % 2 = 1 := by omega
          rw [decide_eq_false hmod, decide_eq_true hnext]; rfl
      have hdtrue : decide (r.val = r0 ∨ r.val = r0 + 1) = true := decide_eq_true hrm
      dsimp only
      rw [hxc0, hxc1, hdtrue]
      cases hval : e (r, c)
      · simp only [Bool.and_false, Bool.xor_false]
      · simp only [Bool.and_true, htrue]
    · have hf : inPlaqCoord (r0 + 1) r.val = false := by
        simp only [inPlaqCoord, decide_eq_false_iff_not]; omega
      have hd0 : decide (r.val = r0 ∨ r.val = r0 + 1) = false := decide_eq_false hrm
      simp only [inPlaqB, hf, hd0, Bool.false_and, Bool.and_false, Bool.xor_false]
  rw [listXor_map_congr (List.finRange d) _ _ (fun r _ => hcol_each r)] at hsum_false
  have hrowpair := listXor_finRange_pair r0 hr
    (fun r => listXor ((List.finRange d).map fun c => decide (r.val = r0 ∨ r.val = r0 + 1) && e (r, c)))
    (by
      intro r hr0 hr1
      apply listXor_map_false
      intro c _
      have hf : decide (r.val = r0 ∨ r.val = r0 + 1) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hf, Bool.false_and])
  rw [hrowpair] at hsum_false
  have hleft :
      listXor ((List.finRange d).map fun c =>
        decide ((⟨r0, by omega⟩ : Fin d).val = r0 ∨ (⟨r0, by omega⟩ : Fin d).val = r0 + 1) &&
          e (⟨r0, by omega⟩, c)) = rowParity e ⟨r0, by omega⟩ := by
    simp [rowParity]
  have hright :
      listXor ((List.finRange d).map fun c =>
        decide ((⟨r0 + 1, hr⟩ : Fin d).val = r0 ∨ (⟨r0 + 1, hr⟩ : Fin d).val = r0 + 1) &&
          e (⟨r0 + 1, hr⟩, c)) = rowParity e ⟨r0 + 1, hr⟩ := by
    simp [rowParity]
  dsimp only at hsum_false
  rw [hleft, hright] at hsum_false
  cases ha : rowParity e ⟨r0, by omega⟩ <;> cases hb : rowParity e ⟨r0 + 1, hr⟩ <;>
    simp [ha, hb] at hsum_false ⊢

theorem list_map_const_one_sum {α : Type} (xs : List α) :
    (xs.map fun (_ : α) => (1 : Nat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, add_comm]

/-- Arbitrary-`d` Z-distance `>= d`: every non-trivial zero-X-syndrome Z-operator
    has Hamming weight at least `d`. -/
theorem rotatedSurface_zDistance_ge_d (d : Nat) (hd : 0 < d) (e : Fin d × Fin d → Bool)
    (hx0 : ∀ i j, isXCheck d i j = true → plaqParity d e i j = false)
    (hlog : zLogicalFlip d hd e = true) :
    d ≤ hammingWeight d e := by
  have hrow_all : ∀ r : Fin d, rowParity e r = true := by
    intro ⟨rv, hrv⟩
    induction rv with
    | zero => exact hlog
    | succ k ih =>
      have hk : k < d := Nat.lt_trans (Nat.lt_succ_self k) hrv
      rw [← zero_xSyndrome_adjacent_rowParity_eq d e hx0 k hrv]
      exact ih hk
  have hrow_pos : ∀ r ∈ List.finRange d,
      1 ≤ (List.finRange d).countP fun c => e (r, c) := by
    intro r _
    obtain ⟨c, _, hc⟩ := listXor_true_exists (List.finRange d) (fun c => e (r, c)) (hrow_all r)
    exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨c, List.mem_finRange c, hc⟩)
  have hsum_ge :
      ((List.finRange d).map fun _ => 1).sum ≤ hammingWeight d e := by
    unfold hammingWeight
    have hgen (rs : List (Fin d)) (h : ∀ r ∈ rs, 1 ≤ (List.finRange d).countP fun c => e (r, c)) :
        (rs.map fun _ => 1).sum ≤ (rs.map fun r => (List.finRange d).countP fun c => e (r, c)).sum := by
      induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h r (by simp)) (ih (fun x hx => h x (by simp [hx])))
    exact hgen (List.finRange d) hrow_pos
  have hones : ((List.finRange d).map fun (_ : Fin d) => 1).sum = d := by
    rw [list_map_const_one_sum, List.length_finRange]
  omega

/-- Arbitrary-`d` X-distance `>= d`:
    every non-trivial zero-Z-syndrome X-operator has Hamming weight at least `d`. -/
theorem rotatedSurface_xDistance_ge_d (d : Nat) (hd : 0 < d) (e : Fin d × Fin d → Bool)
    (hz0 : ∀ i j, isZCheck d i j = true → plaqParity d e i j = false)
    (hlog : xLogicalFlip d hd e = true) :
    d ≤ hammingWeight d e := by
  have hadj_col (c0 : Nat) (hc : c0 + 1 < d) :
      colParity e ⟨c0, by omega⟩ = colParity e ⟨c0 + 1, hc⟩ := by
    have hsum_false :
        listXor ((List.range (d + 1)).map fun i =>
          if isZCheck d i (c0 + 1) = true then plaqParity d e i (c0 + 1) else false) = false := by
      apply listXor_map_false
      intro i _
      by_cases hzi : isZCheck d i (c0 + 1) = true
      · simp [hzi, hz0 i (c0 + 1) hzi]
      · simp [hzi]
    have hrw :
        ((List.range (d + 1)).map fun i =>
          if isZCheck d i (c0 + 1) = true then plaqParity d e i (c0 + 1) else false) =
        ((List.range (d + 1)).map fun i =>
          listXor ((List.finRange d).map fun c =>
            listXor ((List.finRange d).map fun r =>
              isZCheck d i (c0 + 1) && inPlaqB i (c0 + 1) (r, c) && e (r, c)))) := by
      congr 1
      funext i
      by_cases hzi : isZCheck d i (c0 + 1) = true
      · rw [if_pos hzi, hzi]
        simp only [Bool.true_and, plaqParity]
        exact listXor_swap (List.finRange d) (List.finRange d)
          (fun r c => inPlaqB i (c0 + 1) (r, c) && e (r, c))
      · have hzf : isZCheck d i (c0 + 1) = false := Bool.eq_false_iff.mpr hzi
        rw [if_neg hzi]
        simp only [hzf, Bool.false_and]
        symm
        apply listXor_map_false
        intro _ _
        apply listXor_map_false
        intro _ _
        rfl
    rw [hrw] at hsum_false
    rw [listXor_swap] at hsum_false
    have hrow_each (c : Fin d) :
        listXor ((List.range (d + 1)).map fun i =>
          listXor ((List.finRange d).map fun r =>
            isZCheck d i (c0 + 1) && inPlaqB i (c0 + 1) (r, c) && e (r, c))) =
        listXor ((List.finRange d).map fun r =>
          decide (c.val = c0 ∨ c.val = c0 + 1) && e (r, c)) := by
      rw [listXor_swap]
      apply listXor_map_congr
      intro r _
      have hrlt : r.val + 1 < d + 1 := Nat.succ_lt_succ r.isLt
      have hpair := listXor_range_pair (d + 1) r.val
        (fun i => (isZCheck d i (c0 + 1) && inPlaqB i (c0 + 1) (r, c)) && e (r, c)) hrlt
        (by
          intro m hm0 hm1
          simp only [inPlaqB, inPlaqCoord]
          have hf : decide (r.val + 1 = m ∨ r.val = m) = false := by
            simp only [decide_eq_false_iff_not]; omega
          simp only [hf, Bool.false_and, Bool.and_false])
      rw [hpair]
      by_cases hcm : c.val = c0 ∨ c.val = c0 + 1
      · have hzc0 : (isZCheck d r.val (c0 + 1) && inPlaqB r.val (c0 + 1) (r, c)) =
            decide ((r.val + (c0 + 1)) % 2 = 0) :=
          isZCheck_and_inPlaqB_eq d r.val (c0 + 1) r c
            (Nat.le_of_lt r.isLt) (Nat.succ_pos _) hc (Or.inr rfl) (by omega)
        have hzc1 : (isZCheck d (r.val + 1) (c0 + 1) && inPlaqB (r.val + 1) (c0 + 1) (r, c)) =
            decide ((r.val + 1 + (c0 + 1)) % 2 = 0) :=
          isZCheck_and_inPlaqB_eq d (r.val + 1) (c0 + 1) r c
            r.isLt (Nat.succ_pos _) hc (Or.inl rfl) (by omega)
        have htrue :
            xor (decide ((r.val + (c0 + 1)) % 2 = 0))
                (decide ((r.val + 1 + (c0 + 1)) % 2 = 0)) = true := by
          by_cases hmod : (r.val + (c0 + 1)) % 2 = 0
          · have hnext : (r.val + 1 + (c0 + 1)) % 2 ≠ 0 := by omega
            rw [decide_eq_true hmod, decide_eq_false hnext]; rfl
          · have hnext : (r.val + 1 + (c0 + 1)) % 2 = 0 := by omega
            rw [decide_eq_false hmod, decide_eq_true hnext]; rfl
        have hdtrue : decide (c.val = c0 ∨ c.val = c0 + 1) = true := decide_eq_true hcm
        dsimp only
        rw [hzc0, hzc1, hdtrue]
        cases hval : e (r, c)
        · simp only [Bool.and_false, Bool.xor_false]
        · simp only [Bool.and_true, htrue]
      · have hf : inPlaqCoord (c0 + 1) c.val = false := by
          simp only [inPlaqCoord, decide_eq_false_iff_not]; omega
        have hd0 : decide (c.val = c0 ∨ c.val = c0 + 1) = false := decide_eq_false hcm
        simp only [inPlaqB, hf, hd0, Bool.false_and, Bool.and_false, Bool.xor_false]
    rw [listXor_map_congr (List.finRange d) _ _ (fun c _ => hrow_each c)] at hsum_false
    have hcolpair := listXor_finRange_pair c0 hc
      (fun c => listXor ((List.finRange d).map fun r => decide (c.val = c0 ∨ c.val = c0 + 1) && e (r, c)))
      (by
        intro c hc0 hc1
        apply listXor_map_false
        intro r _
        have hf : decide (c.val = c0 ∨ c.val = c0 + 1) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp only [hf, Bool.false_and])
    rw [hcolpair] at hsum_false
    have hleft :
        listXor ((List.finRange d).map fun r =>
          decide ((⟨c0, by omega⟩ : Fin d).val = c0 ∨ (⟨c0, by omega⟩ : Fin d).val = c0 + 1) &&
            e (r, ⟨c0, by omega⟩)) = colParity e ⟨c0, by omega⟩ := by
      simp [colParity]
    have hright :
        listXor ((List.finRange d).map fun r =>
          decide ((⟨c0 + 1, hc⟩ : Fin d).val = c0 ∨ (⟨c0 + 1, hc⟩ : Fin d).val = c0 + 1) &&
            e (r, ⟨c0 + 1, hc⟩)) = colParity e ⟨c0 + 1, hc⟩ := by
      simp [colParity]
    dsimp only at hsum_false
    rw [hleft, hright] at hsum_false
    cases ha : colParity e ⟨c0, by omega⟩ <;> cases hb : colParity e ⟨c0 + 1, hc⟩ <;>
      simp [ha, hb] at hsum_false ⊢
  have hcol_all : ∀ c : Fin d, colParity e c = true := by
    intro ⟨cv, hcv⟩
    induction cv with
    | zero => exact hlog
    | succ k ih =>
      have hk : k < d := Nat.lt_trans (Nat.lt_succ_self k) hcv
      rw [← hadj_col k hcv]
      exact ih hk
  have hcol_pos : ∀ c ∈ List.finRange d,
      1 ≤ (List.finRange d).countP fun r => e (r, c) := by
    intro c _
    obtain ⟨r, _, hr⟩ := listXor_true_exists (List.finRange d) (fun r => e (r, c)) (hcol_all c)
    exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨r, List.mem_finRange r, hr⟩)
  have hsum_cols :
      d ≤ ((List.finRange d).map fun c => (List.finRange d).countP fun r => e (r, c)).sum := by
    have hgen (cs : List (Fin d)) (h : ∀ c ∈ cs, 1 ≤ (List.finRange d).countP fun r => e (r, c)) :
        (cs.map fun _ => 1).sum ≤ (cs.map fun c => (List.finRange d).countP fun r => e (r, c)).sum := by
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h c (by simp)) (ih (fun x hx => h x (by simp [hx])))
    have hones : ((List.finRange d).map fun (_ : Fin d) => 1).sum = d := by
      rw [list_map_const_one_sum, List.length_finRange]
    have hs := hgen (List.finRange d) hcol_pos
    omega
  have hswap_wt :
      ((List.finRange d).map fun c => (List.finRange d).countP fun r => e (r, c)).sum =
        hammingWeight d e := by
    unfold hammingWeight
    have hcount_sum {α : Type} (l : List α) (p : α → Bool) :
        l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
      induction l with
      | nil => simp
      | cons x l ih => cases hpx : p x <;> simp [hpx, ih, add_comm]
    simp_rw [hcount_sum]
    have hgrid {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
        (xs.map fun x => (ys.map fun y => g x y).sum).sum =
          (ys.map fun y => (xs.map fun x => g x y).sum).sum := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction ys with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons]
          omega
    exact hgrid (List.finRange d) (List.finRange d) (fun c r => if e (r, c) then 1 else 0)
  omega

/-- Pointwise XOR of two binary error vectors on `Fin d x Fin d`. -/
def xorErr {d : Nat} (e₁ e₂ : Fin d × Fin d → Bool) (q : Fin d × Fin d) : Bool :=
  xor (e₁ q) (e₂ q)

theorem plaqParity_xorErr (d : Nat) (e₁ e₂ : Fin d × Fin d → Bool) (i j : Nat) :
    plaqParity d (xorErr e₁ e₂) i j = xor (plaqParity d e₁ i j) (plaqParity d e₂ i j) := by
  unfold plaqParity xorErr
  have hinner (r : Fin d) :
      listXor ((List.finRange d).map fun c => inPlaqB i j (r, c) && xor (e₁ (r, c)) (e₂ (r, c))) =
        xor (listXor ((List.finRange d).map fun c => inPlaqB i j (r, c) && e₁ (r, c)))
            (listXor ((List.finRange d).map fun c => inPlaqB i j (r, c) && e₂ (r, c))) := by
    rw [← listXor_map_xor]
    apply listXor_map_congr
    intro c _
    cases inPlaqB i j (r, c) <;> cases e₁ (r, c) <;> cases e₂ (r, c) <;> rfl
  rw [listXor_map_congr (List.finRange d) _ _ (fun r _ => hinner r)]
  exact listXor_map_xor (List.finRange d) _ _

theorem zLogicalFlip_xorErr (d : Nat) (hd : 0 < d) (e₁ e₂ : Fin d × Fin d → Bool) :
    zLogicalFlip d hd (xorErr e₁ e₂) = xor (zLogicalFlip d hd e₁) (zLogicalFlip d hd e₂) := by
  exact listXor_map_xor (List.finRange d) (fun c => e₁ (⟨0, hd⟩, c)) (fun c => e₂ (⟨0, hd⟩, c))

theorem hammingWeight_xorErr_le (d : Nat) (e₁ e₂ : Fin d × Fin d → Bool) :
    hammingWeight d (xorErr e₁ e₂) ≤ hammingWeight d e₁ + hammingWeight d e₂ := by
  unfold hammingWeight xorErr
  have hrow (r : Fin d) :
      ((List.finRange d).countP fun c => xor (e₁ (r, c)) (e₂ (r, c))) ≤
        ((List.finRange d).countP fun c => e₁ (r, c)) +
        ((List.finRange d).countP fun c => e₂ (r, c)) := by
    have hgen (cs : List (Fin d)) :
        (cs.countP fun c => xor (e₁ (r, c)) (e₂ (r, c))) ≤
          (cs.countP fun c => e₁ (r, c)) + (cs.countP fun c => e₂ (r, c)) := by
      induction cs with
      | nil => simp
      | cons c cs ih =>
        cases h1 : e₁ (r, c) <;> cases h2 : e₂ (r, c) <;>
          simp [h1, h2] <;> omega
    exact hgen (List.finRange d)
  have hsum (rs : List (Fin d)) :
      (rs.map fun r => (List.finRange d).countP fun c => xor (e₁ (r, c)) (e₂ (r, c))).sum ≤
        (rs.map fun r => (List.finRange d).countP fun c => e₁ (r, c)).sum +
        (rs.map fun r => (List.finRange d).countP fun c => e₂ (r, c)).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hr := hrow r
      omega
  exact hsum (List.finRange d)

/-- X-syndrome lookup table extracted cleanly from physical Z-error `e`. -/
def xSyndromeTable (d : Nat) (e : Fin d × Fin d → Bool) (i j : Nat) : Bool :=
  if isXCheck d i j = true then plaqParity d e i j else false

/-- Existence predicate for a Z-error correction matching X-syndrome table `syn` with weight `k`. -/
def xSyndromeEx (d : Nat) (syn : Nat → Nat → Bool) (k : Nat) : Prop :=
  ∃ c : Fin d × Fin d → Bool,
    (∀ i j, isXCheck d i j = true → plaqParity d c i j = syn i j) ∧
    hammingWeight d c = k

section
open Classical

/-- Classical minimum-weight Z-error decoder parameterized purely by the X-syndrome table `syn`. -/
noncomputable def decodeFromXSyndrome (d : Nat) (syn : Nat → Nat → Bool)
    (hEx : ∃ k, xSyndromeEx d syn k) : Fin d × Fin d → Bool :=
  Classical.choose (Nat.find_spec hEx)

theorem decodeFromXSyndrome_congr (d : Nat) (s₁ s₂ : Nat → Nat → Bool) (hs : s₁ = s₂)
    (h₁ : ∃ k, xSyndromeEx d s₁ k) (h₂ : ∃ k, xSyndromeEx d s₂ k) :
    decodeFromXSyndrome d s₁ h₁ = decodeFromXSyndrome d s₂ h₂ := by
  cases hs
  rfl

/-- Classical minimum-weight Z-error syndrome decoder on `[[d^2, 1, d]]`. -/
noncomputable def minWeightZDecode (d : Nat) (e : Fin d × Fin d → Bool) :
    Fin d × Fin d → Bool :=
  decodeFromXSyndrome d (xSyndromeTable d e)
    ⟨hammingWeight d e, e, fun _ _ hx => by simp only [xSyndromeTable, if_pos hx], rfl⟩

/-- `minWeightZDecode` depends only on the X-syndrome of `e`. -/
theorem minWeightZDecode_congr_syndrome (d : Nat) (e e' : Fin d × Fin d → Bool)
    (h : ∀ i j, isXCheck d i j = true → plaqParity d e i j = plaqParity d e' i j) :
    minWeightZDecode d e = minWeightZDecode d e' := by
  have htab : xSyndromeTable d e = xSyndromeTable d e' := by
    funext i j
    by_cases hx : isXCheck d i j = true
    · simp only [xSyndromeTable, if_pos hx, h i j hx]
    · simp only [xSyndromeTable, if_neg hx]
  exact decodeFromXSyndrome_congr d (xSyndromeTable d e) (xSyndromeTable d e') htab _ _

theorem minWeightZDecode_minimal (d : Nat) (e c : Fin d × Fin d → Bool)
    (hc : ∀ i j, isXCheck d i j = true → plaqParity d c i j = plaqParity d e i j) :
    hammingWeight d (minWeightZDecode d e) ≤ hammingWeight d c := by
  have hEx : ∃ k, xSyndromeEx d (xSyndromeTable d e) k :=
    ⟨hammingWeight d e, e, fun _ _ hx => by simp only [xSyndromeTable, if_pos hx], rfl⟩
  have hspec := Classical.choose_spec (Nat.find_spec hEx)
  have hmin : Nat.find hEx ≤ hammingWeight d c :=
    Nat.find_min' hEx ⟨c, fun i j hx => (hc i j hx).trans (by simp only [xSyndromeTable, if_pos hx]), rfl⟩
  exact hspec.2.trans_le hmin

theorem minWeightZDecode_spec (d : Nat) (e : Fin d × Fin d → Bool) :
    (∀ i j, isXCheck d i j = true →
      plaqParity d (minWeightZDecode d e) i j = plaqParity d e i j) ∧
    hammingWeight d (minWeightZDecode d e) ≤ hammingWeight d e := by
  have hEx : ∃ k, xSyndromeEx d (xSyndromeTable d e) k :=
    ⟨hammingWeight d e, e, fun _ _ hx => by simp only [xSyndromeTable, if_pos hx], rfl⟩
  have hspec := Classical.choose_spec (Nat.find_spec hEx)
  refine ⟨?_, minWeightZDecode_minimal d e e (fun _ _ _ => rfl)⟩
  intro i j hx
  have hs := hspec.1 i j hx
  simp only [xSyndromeTable, if_pos hx] at hs
  exact hs

end

/-- Below half-distance Z-decoding guarantee: for `d = 2*t + 1`, every physical Z-error
    of Hamming weight at most `t` is decoded without introducing any logical `X_L` flip. -/
theorem rotatedSurface_decoder_recovers_below_half_distance (t : Nat)
    (e : Fin (2 * t + 1) × Fin (2 * t + 1) → Bool)
    (hwt : hammingWeight (2 * t + 1) e ≤ t) :
    zLogicalFlip (2 * t + 1) (Nat.succ_pos (2 * t))
      (xorErr e (minWeightZDecode (2 * t + 1) e)) = false := by
  have hspec := minWeightZDecode_spec (2 * t + 1) e
  have hsyn : ∀ i j, isXCheck (2 * t + 1) i j = true →
      plaqParity (2 * t + 1) (xorErr e (minWeightZDecode (2 * t + 1) e)) i j = false := by
    intro i j hxi
    rw [plaqParity_xorErr, hspec.1 i j hxi]
    cases plaqParity (2 * t + 1) e i j <;> rfl
  have hwt_r : hammingWeight (2 * t + 1) (xorErr e (minWeightZDecode (2 * t + 1) e)) < 2 * t + 1 := by
    have hle := hammingWeight_xorErr_le (2 * t + 1) e (minWeightZDecode (2 * t + 1) e)
    omega
  cases hval : zLogicalFlip (2 * t + 1) (Nat.succ_pos (2 * t))
      (xorErr e (minWeightZDecode (2 * t + 1) e))
  · rfl
  · exfalso
    have hge := rotatedSurface_zDistance_ge_d (2 * t + 1) (Nat.succ_pos (2 * t))
      (xorErr e (minWeightZDecode (2 * t + 1) e)) hsyn hval
    omega

/-- Z-syndrome lookup table extracted cleanly from physical X-error `e`. -/
def zSyndromeTable (d : Nat) (e : Fin d × Fin d → Bool) (i j : Nat) : Bool :=
  if isZCheck d i j = true then plaqParity d e i j else false

/-- Existence predicate for an X-error correction matching Z-syndrome table `syn` with weight `k`. -/
def zSyndromeEx (d : Nat) (syn : Nat → Nat → Bool) (k : Nat) : Prop :=
  ∃ c : Fin d × Fin d → Bool,
    (∀ i j, isZCheck d i j = true → plaqParity d c i j = syn i j) ∧
    hammingWeight d c = k

section
open Classical

/-- Classical minimum-weight X-error decoder parameterized purely by the Z-syndrome table `syn`. -/
noncomputable def decodeFromZSyndrome (d : Nat) (syn : Nat → Nat → Bool)
    (hEx : ∃ k, zSyndromeEx d syn k) : Fin d × Fin d → Bool :=
  Classical.choose (Nat.find_spec hEx)

theorem decodeFromZSyndrome_congr (d : Nat) (s₁ s₂ : Nat → Nat → Bool) (hs : s₁ = s₂)
    (h₁ : ∃ k, zSyndromeEx d s₁ k) (h₂ : ∃ k, zSyndromeEx d s₂ k) :
    decodeFromZSyndrome d s₁ h₁ = decodeFromZSyndrome d s₂ h₂ := by
  cases hs
  rfl

/-- Classical minimum-weight X-error syndrome decoder on `[[d^2, 1, d]]`. -/
noncomputable def minWeightXDecode (d : Nat) (e : Fin d × Fin d → Bool) :
    Fin d × Fin d → Bool :=
  decodeFromZSyndrome d (zSyndromeTable d e)
    ⟨hammingWeight d e, e, fun _ _ hz => by simp only [zSyndromeTable, if_pos hz], rfl⟩

/-- `minWeightXDecode` depends only on the Z-syndrome of `e`. -/
theorem minWeightXDecode_congr_syndrome (d : Nat) (e e' : Fin d × Fin d → Bool)
    (h : ∀ i j, isZCheck d i j = true → plaqParity d e i j = plaqParity d e' i j) :
    minWeightXDecode d e = minWeightXDecode d e' := by
  have htab : zSyndromeTable d e = zSyndromeTable d e' := by
    funext i j
    by_cases hz : isZCheck d i j = true
    · simp only [zSyndromeTable, if_pos hz, h i j hz]
    · simp only [zSyndromeTable, if_neg hz]
  exact decodeFromZSyndrome_congr d (zSyndromeTable d e) (zSyndromeTable d e') htab _ _

theorem minWeightXDecode_minimal (d : Nat) (e c : Fin d × Fin d → Bool)
    (hc : ∀ i j, isZCheck d i j = true → plaqParity d c i j = plaqParity d e i j) :
    hammingWeight d (minWeightXDecode d e) ≤ hammingWeight d c := by
  have hEx : ∃ k, zSyndromeEx d (zSyndromeTable d e) k :=
    ⟨hammingWeight d e, e, fun _ _ hz => by simp only [zSyndromeTable, if_pos hz], rfl⟩
  have hspec := Classical.choose_spec (Nat.find_spec hEx)
  have hmin : Nat.find hEx ≤ hammingWeight d c :=
    Nat.find_min' hEx ⟨c, fun i j hz => (hc i j hz).trans (by simp only [zSyndromeTable, if_pos hz]), rfl⟩
  exact hspec.2.trans_le hmin

theorem minWeightXDecode_spec (d : Nat) (e : Fin d × Fin d → Bool) :
    (∀ i j, isZCheck d i j = true →
      plaqParity d (minWeightXDecode d e) i j = plaqParity d e i j) ∧
    hammingWeight d (minWeightXDecode d e) ≤ hammingWeight d e := by
  have hEx : ∃ k, zSyndromeEx d (zSyndromeTable d e) k :=
    ⟨hammingWeight d e, e, fun _ _ hz => by simp only [zSyndromeTable, if_pos hz], rfl⟩
  have hspec := Classical.choose_spec (Nat.find_spec hEx)
  refine ⟨?_, minWeightXDecode_minimal d e e (fun _ _ _ => rfl)⟩
  intro i j hz
  have hs := hspec.1 i j hz
  simp only [zSyndromeTable, if_pos hz] at hs
  exact hs

end

/-- Below half-distance X-decoding guarantee: for `d = 2*t + 1`, every physical X-error
    of Hamming weight at most `t` is decoded without introducing any logical `Z_L` flip. -/
theorem rotatedSurface_x_decoder_recovers_below_half_distance (t : Nat)
    (e : Fin (2 * t + 1) × Fin (2 * t + 1) → Bool)
    (hwt : hammingWeight (2 * t + 1) e ≤ t) :
    xLogicalFlip (2 * t + 1) (Nat.succ_pos (2 * t))
      (xorErr e (minWeightXDecode (2 * t + 1) e)) = false := by
  have hspec := minWeightXDecode_spec (2 * t + 1) e
  have hsyn : ∀ i j, isZCheck (2 * t + 1) i j = true →
      plaqParity (2 * t + 1) (xorErr e (minWeightXDecode (2 * t + 1) e)) i j = false := by
    intro i j hzi
    rw [plaqParity_xorErr, hspec.1 i j hzi]
    cases plaqParity (2 * t + 1) e i j <;> rfl
  have hwt_r : hammingWeight (2 * t + 1) (xorErr e (minWeightXDecode (2 * t + 1) e)) < 2 * t + 1 := by
    have hle := hammingWeight_xorErr_le (2 * t + 1) e (minWeightXDecode (2 * t + 1) e)
    omega
  cases hval : xLogicalFlip (2 * t + 1) (Nat.succ_pos (2 * t))
      (xorErr e (minWeightXDecode (2 * t + 1) e))
  · rfl
  · exfalso
    have hge := rotatedSurface_xDistance_ge_d (2 * t + 1) (Nat.succ_pos (2 * t))
      (xorErr e (minWeightXDecode (2 * t + 1) e)) hsyn hval
    omega

/-! ## Section 4: Analytical Binomial Tail Bound & Strict Separation Over `8 / 9` -/

/-- Exact length-indexed Boolean error vector on `n` qubits. -/
inductive BitVecB : Nat → Type
  | nil : BitVecB 0
  | cons {n : Nat} : Bool → BitVecB n → BitVecB (n + 1)

/-- Convert `BitVecB n` to `List Bool`. -/
def bitVecToList : {n : Nat} → BitVecB n → List Bool
  | 0, BitVecB.nil => []
  | _ + 1, BitVecB.cons b xs => b :: bitVecToList xs

theorem bitVecToList_length : ∀ {n : Nat} (e : BitVecB n), (bitVecToList e).length = n
  | 0, BitVecB.nil => rfl
  | _ + 1, BitVecB.cons _ xs => by simp [bitVecToList, bitVecToList_length xs]

/-- Independent Bernoulli(`q`) probability weight of configuration `e : BitVecB n`. -/
noncomputable def bernWeight (q : ℝ) : {n : Nat} → BitVecB n → ℝ
  | 0, BitVecB.nil => 1
  | _ + 1, BitVecB.cons b xs => (if b = true then q else 1 - q) * bernWeight q xs

theorem bernWeight_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ {n : Nat} (e : BitVecB n), 0 ≤ bernWeight q e
  | 0, BitVecB.nil => by norm_num [bernWeight]
  | _ + 1, BitVecB.cons b xs => by
    cases b with
    | false =>
      simp only [bernWeight, Bool.false_eq_true, ↓reduceIte]
      exact mul_nonneg (by linarith) (bernWeight_nonneg q hq0 hq1 xs)
    | true =>
      simp only [bernWeight, ↓reduceIte]
      exact mul_nonneg hq0 (bernWeight_nonneg q hq0 hq1 xs)

/-- Exact Hamming weight of `e : BitVecB n`. -/
def bitWeight : {n : Nat} → BitVecB n → Nat
  | 0, BitVecB.nil => 0
  | _ + 1, BitVecB.cons b xs => (if b = true then 1 else 0) + bitWeight xs

/-- Exact finite sum over all `2^n` vectors `BitVecB n`. -/
def sumBitVec : {n : Nat} → (BitVecB n → ℝ) → ℝ
  | 0, f => f BitVecB.nil
  | _ + 1, f =>
    sumBitVec (fun xs => f (BitVecB.cons false xs)) +
    sumBitVec (fun xs => f (BitVecB.cons true xs))

theorem sumBitVec_congr : ∀ {n : Nat} (f g : BitVecB n → ℝ),
    (∀ e, f e = g e) → sumBitVec f = sumBitVec g
  | 0, f, g, h => h BitVecB.nil
  | _ + 1, f, g, h => by
    simp only [sumBitVec]
    rw [sumBitVec_congr _ _ (fun _ => h _), sumBitVec_congr _ _ (fun _ => h _)]

theorem sumBitVec_le : ∀ {n : Nat} (f g : BitVecB n → ℝ),
    (∀ e, f e ≤ g e) → sumBitVec f ≤ sumBitVec g
  | 0, f, g, h => h BitVecB.nil
  | _ + 1, f, g, h => by
    simp only [sumBitVec]
    exact add_le_add (sumBitVec_le _ _ (fun _ => h _)) (sumBitVec_le _ _ (fun _ => h _))

theorem sumBitVec_add : ∀ {n : Nat} (f g : BitVecB n → ℝ),
    sumBitVec (fun e => f e + g e) = sumBitVec f + sumBitVec g
  | 0, f, g => rfl
  | _ + 1, f, g => by
    simp only [sumBitVec, sumBitVec_add]
    ring

theorem sumBitVec_mul_left : ∀ {n : Nat} (c : ℝ) (f : BitVecB n → ℝ),
    sumBitVec (fun e => c * f e) = c * sumBitVec f
  | 0, c, f => rfl
  | _ + 1, c, f => by
    simp only [sumBitVec, sumBitVec_mul_left]
    ring

theorem sumBitVec_mul_right : ∀ {n : Nat} (f : BitVecB n → ℝ) (c : ℝ),
    sumBitVec (fun e => f e * c) = sumBitVec f * c
  | 0, f, c => rfl
  | _ + 1, f, c => by
    simp only [sumBitVec, sumBitVec_mul_right]
    ring

theorem sumBitVec4_prod {n : Nat} (f1 f2 f3 f4 : BitVecB n → ℝ) :
    (sumBitVec fun e1 : BitVecB n =>
     sumBitVec fun e2 : BitVecB n =>
     sumBitVec fun e3 : BitVecB n =>
     sumBitVec fun e4 : BitVecB n => f1 e1 * f2 e2 * f3 e3 * f4 e4) =
    sumBitVec f1 * sumBitVec f2 * sumBitVec f3 * sumBitVec f4 := by
  simp only [sumBitVec_mul_left, sumBitVec_mul_right]

theorem sumBitVec_total_one (q : ℝ) : ∀ (n : Nat), sumBitVec (bernWeight q : BitVecB n → ℝ) = 1
  | 0 => rfl
  | n + 1 => by
    simp only [sumBitVec, bernWeight, Bool.false_eq_true, ↓reduceIte]
    rw [sumBitVec_mul_left (1 - q), sumBitVec_mul_left q, sumBitVec_total_one q n]
    ring

/-- Exact Bernoulli(`q`) combinatorial tail bound:
    `P(weight >= k) <= C(n, k) * q^k` for all `n, k` and `q in [0, 1]`. -/
theorem bernoulli_tail_le_choose_pow (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (n k : Nat),
      sumBitVec (fun e : BitVecB n => if k ≤ bitWeight e then bernWeight q e else 0) ≤
        (Nat.choose n k : ℝ) * q ^ k
  | 0, 0 => by
    simp [sumBitVec, bernWeight, bitWeight]
  | 0, k + 1 => by
    simp [sumBitVec, bitWeight]
  | n + 1, 0 => by
    have hle :
        sumBitVec (fun e : BitVecB (n + 1) => if 0 ≤ bitWeight e then bernWeight q e else 0) ≤
          sumBitVec (bernWeight q : BitVecB (n + 1) → ℝ) := by
      apply sumBitVec_le
      intro e
      simp
    rw [sumBitVec_total_one q (n + 1)] at hle
    simpa using hle
  | n + 1, k + 1 => by
    simp only [sumBitVec, bernWeight, bitWeight, Bool.false_eq_true, ↓reduceIte]
    have h0 :
        sumBitVec (fun xs : BitVecB n =>
          if k + 1 ≤ 0 + bitWeight xs then (1 - q) * bernWeight q xs else 0) =
        (1 - q) * sumBitVec (fun xs : BitVecB n =>
          if k + 1 ≤ bitWeight xs then bernWeight q xs else 0) := by
      rw [← sumBitVec_mul_left (1 - q)]
      apply sumBitVec_congr
      intro xs
      by_cases hk : k + 1 ≤ bitWeight xs <;> simp [hk]
    have h1 :
        sumBitVec (fun xs : BitVecB n =>
          if k + 1 ≤ 1 + bitWeight xs then q * bernWeight q xs else 0) =
        q * sumBitVec (fun xs : BitVecB n =>
          if k ≤ bitWeight xs then bernWeight q xs else 0) := by
      rw [← sumBitVec_mul_left q]
      apply sumBitVec_congr
      intro xs
      have hiff : k + 1 ≤ 1 + bitWeight xs ↔ k ≤ bitWeight xs := by omega
      by_cases hk : k ≤ bitWeight xs
      · have hk' : k + 1 ≤ 1 + bitWeight xs := hiff.mpr hk
        rw [if_pos hk', if_pos hk]
      · have hk' : ¬ (k + 1 ≤ 1 + bitWeight xs) := fun h => hk (hiff.mp h)
        rw [if_neg hk', if_neg hk]
        ring
    rw [h0, h1]
    have ih0 := bernoulli_tail_le_choose_pow q hq0 hq1 n (k + 1)
    have ih1 := bernoulli_tail_le_choose_pow q hq0 hq1 n k
    have hnn0 : 0 ≤ (Nat.choose n (k + 1) : ℝ) * q ^ (k + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)
    have hb0 :
        (1 - q) * sumBitVec (fun xs : BitVecB n =>
          if k + 1 ≤ bitWeight xs then bernWeight q xs else 0) ≤
        (Nat.choose n (k + 1) : ℝ) * q ^ (k + 1) := by
      have hm := mul_le_mul_of_nonneg_left ih0 (by linarith : 0 ≤ 1 - q)
      have hle1 : (1 - q) * ((Nat.choose n (k + 1) : ℝ) * q ^ (k + 1)) ≤
          1 * ((Nat.choose n (k + 1) : ℝ) * q ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn0
      linarith
    have hb1 :
        q * sumBitVec (fun xs : BitVecB n =>
          if k ≤ bitWeight xs then bernWeight q xs else 0) ≤
        (Nat.choose n k : ℝ) * q ^ (k + 1) := by
      have hm := mul_le_mul_of_nonneg_left ih1 hq0
      calc
        q * sumBitVec (fun xs : BitVecB n => if k ≤ bitWeight xs then bernWeight q xs else 0)
            ≤ q * ((Nat.choose n k : ℝ) * q ^ k) := hm
        _ = (Nat.choose n k : ℝ) * q ^ (k + 1) := by rw [pow_succ]; ring
    have hpas : ((Nat.choose (n + 1) (k + 1) : Nat) : ℝ) =
        (Nat.choose n k : ℝ) + (Nat.choose n (k + 1) : ℝ) := by
      rw [Nat.choose_succ_succ, Nat.cast_add]
    rw [hpas]
    linarith

/-- Map `BitVecB (d * d)` to a `d x d` Boolean error vector. -/
def gridOfBits (d : Nat) (e : BitVecB (d * d)) (q : Fin d × Fin d) : Bool :=
  (bitVecToList e).getD (q.1.val * d + q.2.val) false

theorem list_getD_cons_zero (y : Bool) (ys : List Bool) :
    (y :: ys).getD 0 false = y := by
  cases ys <;> simp [List.getD]

theorem list_getD_cons_succ (y : Bool) (ys : List Bool) (k : Nat) :
    (y :: ys).getD (k + 1) false = ys.getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

theorem list_take_countP_eq (k : Nat) (ys : List Bool) (hky : k ≤ ys.length) :
    (List.finRange k).countP (fun c => ys.getD c.val false) = (ys.take k).countP id := by
  induction k generalizing ys with
  | zero => simp
  | succ k ih =>
    cases ys with
    | nil => simp at hky
    | cons y ys' =>
      simp only [List.finRange_succ, List.countP_cons, Fin.val_zero,
        list_getD_cons_zero, List.take_succ_cons, id_eq]
      have ih' := ih ys' (by simpa using hky)
      have hshift :
          (List.map Fin.succ (List.finRange k)).countP
            (fun c => (y :: ys').getD c.val false) =
          (List.finRange k).countP (fun c => ys'.getD c.val false) := by
        simp only [List.countP_map, Function.comp_def, Fin.val_succ, list_getD_cons_succ]
      rw [hshift, ih']
      rfl

theorem list_grid_countP_eq :
    ∀ (m d : Nat) (xs : List Bool), xs.length = m * d →
      ((List.finRange m).map fun r =>
        (List.finRange d).countP fun c => xs.getD (r.val * d + c.val) false).sum =
      xs.countP id
  | 0, _, xs, hlen => by
    have h0 : xs.length = 0 := by simpa using hlen
    cases xs with
    | nil => simp
    | cons _ _ => simp at h0
  | m + 1, d, xs, hlen => by
    have hdm : d ≤ xs.length := by
      rw [hlen, Nat.succ_mul]
      omega
    have hdrop : (xs.drop d).length = m * d := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    rw [List.finRange_succ, List.map_cons, List.sum_cons]
    have hrow0 :
        (List.finRange d).countP (fun c => xs.getD (0 * d + c.val) false) =
          (xs.take d).countP id := by
      simpa using list_take_countP_eq d xs hdm
    have hrest :
        ((List.map Fin.succ (List.finRange m)).map fun r =>
          (List.finRange d).countP fun c => xs.getD (r.val * d + c.val) false).sum =
        (xs.drop d).countP id := by
      have ih := list_grid_countP_eq m d (xs.drop d) hdrop
      rw [List.map_map]
      have hcongr :
          ((List.finRange m).map fun r =>
            (List.finRange d).countP fun c => xs.getD ((Fin.succ r).val * d + c.val) false) =
          ((List.finRange m).map fun r =>
            (List.finRange d).countP fun c => (xs.drop d).getD (r.val * d + c.val) false) := by
        congr 1
        funext r
        congr 1
        funext c
        have heq : r.val * d + d + c.val = d + (r.val * d + c.val) := by omega
        simp only [Fin.val_succ, Nat.succ_mul, List.getD_eq_getElem?_getD, List.getElem?_drop, heq]
      dsimp only [Function.comp_def]
      rw [hcongr, ih]
    simp only [Fin.val_zero]
    rw [hrow0, hrest, ← List.countP_append, List.take_append_drop]

theorem bitVecToList_countP_id : ∀ {n : Nat} (e : BitVecB n), (bitVecToList e).countP id = bitWeight e
  | 0, BitVecB.nil => rfl
  | _ + 1, BitVecB.cons b xs => by
    cases b with
    | false => simp [bitVecToList, bitWeight, bitVecToList_countP_id xs]
    | true => simp [bitVecToList, bitWeight, bitVecToList_countP_id xs, add_comm]

/-- Exact Hamming weight preservation between `BitVecB (d * d)` and `gridOfBits d e`. -/
theorem hammingWeight_gridOfBits (d : Nat) (e : BitVecB (d * d)) :
    hammingWeight d (gridOfBits d e) = bitWeight e := by
  unfold hammingWeight gridOfBits
  rw [list_grid_countP_eq d d (bitVecToList e) (bitVecToList_length e), bitVecToList_countP_id]

/-- Single `[[d^2, 1, d]]` patch decoding failure probability under i.i.d. Bernoulli(`q`) faults. -/
noncomputable def singlePatchFailProb (d t : Nat) (q : ℝ) : ℝ :=
  sumBitVec (fun e : BitVecB (d * d) =>
    if t + 1 ≤ hammingWeight d (gridOfBits d e) then bernWeight q e else 0)

theorem singlePatchFailProb_le_choose_pow (t : Nat) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    singlePatchFailProb (2 * t + 1) t q ≤
      (Nat.choose ((2 * t + 1) * (2 * t + 1)) (t + 1) : ℝ) * q ^ (t + 1) := by
  unfold singlePatchFailProb
  have heq :
      sumBitVec (fun e : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
        if t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e) then bernWeight q e else 0) =
      sumBitVec (fun e : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
        if t + 1 ≤ bitWeight e then bernWeight q e else 0) := by
    apply sumBitVec_congr
    intro e
    rw [hammingWeight_gridOfBits]
  rw [heq]
  exact bernoulli_tail_le_choose_pow q hq0 hq1 ((2 * t + 1) * (2 * t + 1)) (t + 1)

/-- Boolean predicate checking whether at least one of the 4 rotated-surface patches
    has physical fault Hamming weight strictly exceeding `t`. -/
def fourPatchExceedsHalfDist (d t : Nat) (e1 e2 e3 e4 : BitVecB (d * d)) : Bool :=
  decide (t + 1 ≤ hammingWeight d (gridOfBits d e1)) ||
  decide (t + 1 ≤ hammingWeight d (gridOfBits d e2)) ||
  decide (t + 1 ≤ hammingWeight d (gridOfBits d e3)) ||
  decide (t + 1 ≤ hammingWeight d (gridOfBits d e4))

/-- Joint Bernoulli(`q`) probability that all 4 independent `[[d^2, 1, d]]` patches have
    fault Hamming weight at most `t`. -/
noncomputable def fourPatchLowWeightProb (d t : Nat) (q : ℝ) : ℝ :=
  sumBitVec fun e1 : BitVecB (d * d) =>
  sumBitVec fun e2 : BitVecB (d * d) =>
  sumBitVec fun e3 : BitVecB (d * d) =>
  sumBitVec fun e4 : BitVecB (d * d) =>
    if fourPatchExceedsHalfDist d t e1 e2 e3 e4 = false then
      bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4
    else 0

/-- Generic 4-fold independent Bernoulli(`q`) union bound over an arbitrary fault predicate `P`. -/
theorem four_union_le (n : Nat) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : BitVecB n → Bool) :
    (sumBitVec fun e1 : BitVecB n =>
      sumBitVec fun e2 : BitVecB n =>
      sumBitVec fun e3 : BitVecB n =>
      sumBitVec fun e4 : BitVecB n =>
        if (P e1 || P e2 || P e3 || P e4) = false then
          bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4
        else 0) ≥
      1 - 4 * sumBitVec (fun e : BitVecB n => if P e = true then bernWeight q e else 0) := by
  let ind (e : BitVecB n) : ℝ := if P e = true then bernWeight q e else 0
  have hpoint (e1 e2 e3 e4 : BitVecB n) :
      bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4 -
        (ind e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4 +
         bernWeight q e1 * ind e2 * bernWeight q e3 * bernWeight q e4 +
         bernWeight q e1 * bernWeight q e2 * ind e3 * bernWeight q e4 +
         bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * ind e4) ≤
      if (P e1 || P e2 || P e3 || P e4) = false then
        bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4
      else 0 := by
    have w1 := bernWeight_nonneg q hq0 hq1 e1
    have w2 := bernWeight_nonneg q hq0 hq1 e2
    have w3 := bernWeight_nonneg q hq0 hq1 e3
    have w4 := bernWeight_nonneg q hq0 hq1 e4
    have hprod : 0 ≤ bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4 :=
      mul_nonneg (mul_nonneg (mul_nonneg w1 w2) w3) w4
    cases hp1 : P e1 <;> cases hp2 : P e2 <;> cases hp3 : P e3 <;> cases hp4 : P e4 <;>
      simp [ind, hp1, hp2, hp3, hp4] <;>
      linarith [hprod]
  have hsum_le :
      (sumBitVec fun e1 : BitVecB n =>
        sumBitVec fun e2 : BitVecB n =>
        sumBitVec fun e3 : BitVecB n =>
        sumBitVec fun e4 : BitVecB n =>
          bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4 -
          (ind e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4 +
           bernWeight q e1 * ind e2 * bernWeight q e3 * bernWeight q e4 +
           bernWeight q e1 * bernWeight q e2 * ind e3 * bernWeight q e4 +
           bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * ind e4)) ≤
      (sumBitVec fun e1 : BitVecB n =>
        sumBitVec fun e2 : BitVecB n =>
        sumBitVec fun e3 : BitVecB n =>
        sumBitVec fun e4 : BitVecB n =>
          if (P e1 || P e2 || P e3 || P e4) = false then
            bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4
          else 0) := by
    apply sumBitVec_le; intro e1
    apply sumBitVec_le; intro e2
    apply sumBitVec_le; intro e3
    apply sumBitVec_le; intro e4
    exact hpoint e1 e2 e3 e4
  have hsub {m : Nat} (a b : BitVecB m → ℝ) :
      sumBitVec (fun e => a e - b e) = sumBitVec a - sumBitVec b := by
    have hrw : (fun e => a e - b e) = (fun e => a e + (-1) * b e) := by
      funext e; ring
    rw [hrw, sumBitVec_add, sumBitVec_mul_left]
    ring
  have htotal :
      (sumBitVec fun e1 : BitVecB n =>
        sumBitVec fun e2 : BitVecB n =>
        sumBitVec fun e3 : BitVecB n =>
        sumBitVec fun e4 : BitVecB n =>
          bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4) = 1 := by
    rw [sumBitVec4_prod, sumBitVec_total_one q n]
    norm_num
  have hf1 :
      (sumBitVec fun e1 : BitVecB n =>
        sumBitVec fun e2 : BitVecB n =>
        sumBitVec fun e3 : BitVecB n =>
        sumBitVec fun e4 : BitVecB n =>
          ind e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4) = sumBitVec ind := by
    rw [sumBitVec4_prod, sumBitVec_total_one q n]
    ring
  have hf2 :
      (sumBitVec fun e1 : BitVecB n =>
        sumBitVec fun e2 : BitVecB n =>
        sumBitVec fun e3 : BitVecB n =>
        sumBitVec fun e4 : BitVecB n =>
          bernWeight q e1 * ind e2 * bernWeight q e3 * bernWeight q e4) = sumBitVec ind := by
    rw [sumBitVec4_prod, sumBitVec_total_one q n]
    ring
  have hf3 :
      (sumBitVec fun e1 : BitVecB n =>
        sumBitVec fun e2 : BitVecB n =>
        sumBitVec fun e3 : BitVecB n =>
        sumBitVec fun e4 : BitVecB n =>
          bernWeight q e1 * bernWeight q e2 * ind e3 * bernWeight q e4) = sumBitVec ind := by
    rw [sumBitVec4_prod, sumBitVec_total_one q n]
    ring
  have hf4 :
      (sumBitVec fun e1 : BitVecB n =>
        sumBitVec fun e2 : BitVecB n =>
        sumBitVec fun e3 : BitVecB n =>
        sumBitVec fun e4 : BitVecB n =>
          bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * ind e4) = sumBitVec ind := by
    rw [sumBitVec4_prod, sumBitVec_total_one q n]
    ring
  simp_rw [hsub, sumBitVec_add] at hsum_le
  rw [htotal, hf1, hf2, hf3, hf4] at hsum_le
  linarith

/-- Analytical low-weight bound across all 4 rotated-surface patches:
    `fourPatchLowWeightProb (2*t+1) t q >= 1 - 4 * C(d^2, t + 1) * q^(t + 1)`. -/
theorem noisy_css_low_weight_prob_ge (t : Nat) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    fourPatchLowWeightProb (2 * t + 1) t q ≥
      1 - 4 * (Nat.choose ((2 * t + 1) * (2 * t + 1)) (t + 1) : ℝ) * q ^ (t + 1) := by
  have hunion := four_union_le ((2 * t + 1) * (2 * t + 1)) q hq0 hq1
    (fun e => decide (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e)))
  have heq :
      (sumBitVec fun e1 : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
        sumBitVec fun e2 : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
        sumBitVec fun e3 : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
        sumBitVec fun e4 : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
          if (decide (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e1)) ||
              decide (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e2)) ||
              decide (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e3)) ||
              decide (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e4))) = false then
            bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4
          else 0) = fourPatchLowWeightProb (2 * t + 1) t q := rfl
  rw [heq] at hunion
  have hsingle := singlePatchFailProb_le_choose_pow t q hq0 hq1
  have hsf :
      (sumBitVec fun e : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
        if decide (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e)) = true then
          bernWeight q e
        else 0) = singlePatchFailProb (2 * t + 1) t q := by
    apply sumBitVec_congr
    intro e
    simp only [decide_eq_true_eq]
  rw [hsf] at hunion
  linarith

/-- Post-decoding logical Z-flip on one `[[d^2, 1, d]]` patch after running `minWeightZDecode`. -/
noncomputable def patchDecodedZFlip (t : Nat)
    (e : BitVecB ((2 * t + 1) * (2 * t + 1))) : Bool :=
  zLogicalFlip (2 * t + 1) (Nat.succ_pos (2 * t))
    (xorErr (gridOfBits (2 * t + 1) e) (minWeightZDecode (2 * t + 1) (gridOfBits (2 * t + 1) e)))

/-- Exact decoded 4-patch noisy CSS Mermin-Peres game win probability on query `(r, c)`:
    folds the i.i.d. Bernoulli(`q`) fault distribution over `(e1, e2, e3, e4)` against the
    decoded Born game indicator `mpQuantumOutcomeWins r c (z0 ⊕ f1) (z1 ⊕ f2) (z2 ⊕ f3) (z3 ⊕ f4)`. -/
noncomputable def fourPatchDecodedGameWinProb (r c : MPIdx) (t : Nat) (q : ℝ) : ℝ :=
  sumBitVec fun e1 : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
  sumBitVec fun e2 : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
  sumBitVec fun e3 : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
  sumBitVec fun e4 : BitVecB ((2 * t + 1) * (2 * t + 1)) =>
    bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4 *
      sumBool4 fun z0 z1 z2 z3 =>
        mpSel
          (mpQuantumOutcomeWins r c
            (xor z0 (patchDecodedZFlip t e1))
            (xor z1 (patchDecodedZFlip t e2))
            (xor z2 (patchDecodedZFlip t e3))
            (xor z3 (patchDecodedZFlip t e4)))
          ((mpCircuitState r c z0 z1 z2 z3) ^ 2) 0

theorem sumBool_nonneg (f : Bool → ℝ) (h : ∀ b, 0 ≤ f b) : 0 ≤ sumBool f :=
  add_nonneg (h false) (h true)

theorem sumBool4_nonneg (f : Bool → Bool → Bool → Bool → ℝ)
    (h : ∀ z0 z1 z2 z3, 0 ≤ f z0 z1 z2 z3) : 0 ≤ sumBool4 f := by
  unfold sumBool4
  exact sumBool_nonneg _ fun z0 =>
    sumBool_nonneg _ fun z1 =>
    sumBool_nonneg _ fun z2 =>
    sumBool_nonneg _ fun z3 => h z0 z1 z2 z3

/-- Formal join: whenever all 4 patches stay below half-distance (`fourPatchLowWeightProb`),
    the classical minimum-weight decoder eliminates all 4 logical flips and preserves exact
    `mp_quantum_win_prob_one` on query `(r, c)`. -/
theorem fourPatchLowWeightProb_le_decodedGameWinProb (r c : MPIdx) (t : Nat) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    fourPatchLowWeightProb (2 * t + 1) t q ≤ fourPatchDecodedGameWinProb r c t q := by
  apply sumBitVec_le; intro e1
  apply sumBitVec_le; intro e2
  apply sumBitVec_le; intro e3
  apply sumBitVec_le; intro e4
  have w1 := bernWeight_nonneg q hq0 hq1 e1
  have w2 := bernWeight_nonneg q hq0 hq1 e2
  have w3 := bernWeight_nonneg q hq0 hq1 e3
  have w4 := bernWeight_nonneg q hq0 hq1 e4
  have hprod : 0 ≤ bernWeight q e1 * bernWeight q e2 * bernWeight q e3 * bernWeight q e4 :=
    mul_nonneg (mul_nonneg (mul_nonneg w1 w2) w3) w4
  have hs_nn :
      0 ≤ sumBool4 (fun z0 z1 z2 z3 =>
        mpSel
          (mpQuantumOutcomeWins r c
            (xor z0 (patchDecodedZFlip t e1))
            (xor z1 (patchDecodedZFlip t e2))
            (xor z2 (patchDecodedZFlip t e3))
            (xor z3 (patchDecodedZFlip t e4)))
          ((mpCircuitState r c z0 z1 z2 z3) ^ 2) 0) := by
    apply sumBool4_nonneg
    intro z0 z1 z2 z3
    cases mpQuantumOutcomeWins r c _ _ _ _
    · exact le_refl 0
    · exact sq_nonneg _
  cases hbad : fourPatchExceedsHalfDist (2 * t + 1) t e1 e2 e3 e4
  · have hno :
        ¬ (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e1)) ∧
        ¬ (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e2)) ∧
        ¬ (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e3)) ∧
        ¬ (t + 1 ≤ hammingWeight (2 * t + 1) (gridOfBits (2 * t + 1) e4)) := by
      simp only [fourPatchExceedsHalfDist, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
      tauto
    have hl1 : patchDecodedZFlip t e1 = false :=
      rotatedSurface_decoder_recovers_below_half_distance t (gridOfBits (2 * t + 1) e1) (by omega)
    have hl2 : patchDecodedZFlip t e2 = false :=
      rotatedSurface_decoder_recovers_below_half_distance t (gridOfBits (2 * t + 1) e2) (by omega)
    have hl3 : patchDecodedZFlip t e3 = false :=
      rotatedSurface_decoder_recovers_below_half_distance t (gridOfBits (2 * t + 1) e3) (by omega)
    have hl4 : patchDecodedZFlip t e4 = false :=
      rotatedSurface_decoder_recovers_below_half_distance t (gridOfBits (2 * t + 1) e4) (by omega)
    rw [if_pos rfl]
    simp only [hl1, hl2, hl3, hl4, Bool.xor_false]
    have hq :
        sumBool4 (fun z0 z1 z2 z3 =>
          mpSel (mpQuantumOutcomeWins r c z0 z1 z2 z3) ((mpCircuitState r c z0 z1 z2 z3) ^ 2) 0) = 1 :=
      mp_quantum_win_prob_one r c
    rw [hq, mul_one]
  · rw [if_neg (by decide)]
    exact mul_nonneg hprod hs_nn

/-- Full analytical noisy CSS Mermin-Peres game lower bound:
    on every query `(r, c)`, the decoded 4-patch winning probability is at least
    `1 - 4 * C(d^2, t + 1) * q^(t + 1)`. -/
theorem noisy_css_decoded_game_win_prob_ge (r c : MPIdx) (t : Nat) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    fourPatchDecodedGameWinProb r c t q ≥
      1 - 4 * (Nat.choose ((2 * t + 1) * (2 * t + 1)) (t + 1) : ℝ) * q ^ (t + 1) :=
  le_trans (noisy_css_low_weight_prob_ge t q hq0 hq1)
    (fourPatchLowWeightProb_le_decodedGameWinProb r c t q hq0 hq1)

/-- Fast linear-time recurrence for `Nat.choose`: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem choose_succ_mul_eq :
    ∀ (n k : Nat), (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := choose_succ_mul_eq n k
    have ih2 := choose_succ_mul_eq n (k + 1)
    calc
      (k + 1 + 1) * Nat.choose (n + 1 + 1) (k + 1 + 1)
          = (k + 1 + 1) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1)) := by
            rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      _ = ((k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1)) +
            (k + 1 + 1) * Nat.choose (n + 1) (k + 1 + 1) := by ring
      _ = ((n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1)) +
            (n + 1) * Nat.choose n (k + 1) := by rw [ih1, ih2]
      _ = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) + Nat.choose (n + 1) (k + 1) := by ring
      _ = (n + 1 + 1) * Nat.choose (n + 1) (k + 1) := by
            rw [← Nat.choose_succ_succ n k]; ring

theorem choose_nine_two : Nat.choose 9 2 = 36 := by
  have h1 : 1 * Nat.choose 8 1 = 8 * Nat.choose 7 0 := choose_succ_mul_eq 7 0
  have h2 : 2 * Nat.choose 9 2 = 9 * Nat.choose 8 1 := choose_succ_mul_eq 8 1
  simp only [Nat.choose_zero_right] at h1
  omega

theorem choose_25_3 : Nat.choose 25 3 = 2300 := by
  have h1 : 1 * Nat.choose 23 1 = 23 * Nat.choose 22 0 := choose_succ_mul_eq 22 0
  have h2 : 2 * Nat.choose 24 2 = 24 * Nat.choose 23 1 := choose_succ_mul_eq 23 1
  have h3 : 3 * Nat.choose 25 3 = 25 * Nat.choose 24 2 := choose_succ_mul_eq 24 2
  simp only [Nat.choose_zero_right] at h1
  omega

theorem choose_49_4 : Nat.choose 49 4 = 211876 := by
  have h1 : 1 * Nat.choose 46 1 = 46 * Nat.choose 45 0 := choose_succ_mul_eq 45 0
  have h2 : 2 * Nat.choose 47 2 = 47 * Nat.choose 46 1 := choose_succ_mul_eq 46 1
  have h3 : 3 * Nat.choose 48 3 = 48 * Nat.choose 47 2 := choose_succ_mul_eq 47 2
  have h4 : 4 * Nat.choose 49 4 = 49 * Nat.choose 48 3 := choose_succ_mul_eq 48 3
  simp only [Nat.choose_zero_right] at h1
  omega

theorem choose_81_5 : Nat.choose 81 5 = 25621596 := by
  have h1 : 1 * Nat.choose 77 1 = 77 * Nat.choose 76 0 := choose_succ_mul_eq 76 0
  have h2 : 2 * Nat.choose 78 2 = 78 * Nat.choose 77 1 := choose_succ_mul_eq 77 1
  have h3 : 3 * Nat.choose 79 3 = 79 * Nat.choose 78 2 := choose_succ_mul_eq 78 2
  have h4 : 4 * Nat.choose 80 4 = 80 * Nat.choose 79 3 := choose_succ_mul_eq 79 3
  have h5 : 5 * Nat.choose 81 5 = 81 * Nat.choose 80 4 := choose_succ_mul_eq 80 4
  simp only [Nat.choose_zero_right] at h1
  omega

/-- Union-bound failure formula for the 4-patch `[[d^2, 1, d]]` noisy CSS Mermin-Peres protocol. -/
noncomputable def noisyCSSMPUnionFailBound (t : Nat) (q : ℝ) : ℝ :=
  4 * (Nat.choose ((2 * t + 1) * (2 * t + 1)) (t + 1) : ℝ) * q ^ (t + 1)

/-- Strict quantum-over-classical separation at `q0 = 1/40` (informally read as `5 * p0` at
    `p0 = 1/200`) for `d = 3` (`t = 1`): decoded noisy CSS game win probability exceeds
    `91 / 100` on every `(r, c)`, strictly above every randomized classical LHV strategy (`<= 8/9`). -/
theorem noisy_css_d3_beats_eight_ninths_at_q0 :
    fourPatchLowWeightProb 3 1 ((1 : ℝ) / 40) ≥ (91 : ℝ) / 100 ∧
    (∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 40)) ∧
    ∀ (r c : MPIdx) (rng : RandomizedMPStrategy),
      mpRandomizedAvgWinProb rng < fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 40) := by
  have hge := noisy_css_low_weight_prob_ge 1 ((1 : ℝ) / 40) (by norm_num) (by norm_num)
  have hc : (Nat.choose ((2 * 1 + 1) * (2 * 1 + 1)) (1 + 1) : ℝ) = 36 := by
    exact_mod_cast choose_nine_two
  rw [hc] at hge
  have hnum : (1 : ℝ) - 4 * 36 * ((1 : ℝ) / 40) ^ (1 + 1) = (91 : ℝ) / 100 := by norm_num
  rw [hnum] at hge
  have h91 : (91 : ℝ) / 100 ≤ fourPatchLowWeightProb 3 1 ((1 : ℝ) / 40) := hge
  have hgt : ∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 40) := by
    intro r c
    have hj := fourPatchLowWeightProb_le_decodedGameWinProb r c 1 ((1 : ℝ) / 40) (by norm_num) (by norm_num)
    have hnum89 : (8 : ℝ) / 9 < (91 : ℝ) / 100 := by norm_num
    linarith
  refine ⟨h91, hgt, ?_⟩
  intro r c rng
  have hcl := mp_randomized_lhv_le_eight_ninths rng
  have hqr := hgt r c
  linarith

/-- Union bound is strictly decreasing across the finite slice `d in {3, 5, 7}` at `q1 = 1/100`
    (informally read as `5 * p1` at `p1 = 1/500`), with decoded win probabilities all `> 8/9`. -/
theorem noisy_css_d3_d5_d7_monotone_at_q1 :
    noisyCSSMPUnionFailBound 3 ((1 : ℝ) / 100) < noisyCSSMPUnionFailBound 2 ((1 : ℝ) / 100) ∧
    noisyCSSMPUnionFailBound 2 ((1 : ℝ) / 100) < noisyCSSMPUnionFailBound 1 ((1 : ℝ) / 100) ∧
    (∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 100)) ∧
    (∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 2 ((1 : ℝ) / 100)) ∧
    (∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 3 ((1 : ℝ) / 100)) := by
  have hb1 : noisyCSSMPUnionFailBound 1 ((1 : ℝ) / 100) = (144 : ℝ) / 10000 := by
    unfold noisyCSSMPUnionFailBound
    have hc : (Nat.choose ((2 * 1 + 1) * (2 * 1 + 1)) (1 + 1) : ℝ) = 36 := by
      exact_mod_cast choose_nine_two
    rw [hc]; norm_num
  have hb2 : noisyCSSMPUnionFailBound 2 ((1 : ℝ) / 100) = (9200 : ℝ) / 1000000 := by
    unfold noisyCSSMPUnionFailBound
    have hc : (Nat.choose ((2 * 2 + 1) * (2 * 2 + 1)) (2 + 1) : ℝ) = 2300 := by
      exact_mod_cast choose_25_3
    rw [hc]; norm_num
  have hb3 : noisyCSSMPUnionFailBound 3 ((1 : ℝ) / 100) = (847504 : ℝ) / 100000000 := by
    unfold noisyCSSMPUnionFailBound
    have hc : (Nat.choose ((2 * 3 + 1) * (2 * 3 + 1)) (3 + 1) : ℝ) = 211876 := by
      exact_mod_cast choose_49_4
    rw [hc]; norm_num
  have hdec3 : ∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 100) := by
    intro r c
    have hw := noisy_css_decoded_game_win_prob_ge r c 1 ((1 : ℝ) / 100) (by norm_num) (by norm_num)
    have hc : (Nat.choose ((2 * 1 + 1) * (2 * 1 + 1)) (1 + 1) : ℝ) = 36 := by
      exact_mod_cast choose_nine_two
    rw [hc] at hw
    have hnum : (1 : ℝ) - 4 * 36 * ((1 : ℝ) / 100) ^ (1 + 1) = (9856 : ℝ) / 10000 := by norm_num
    rw [hnum] at hw
    have hgt : (8 : ℝ) / 9 < (9856 : ℝ) / 10000 := by norm_num
    linarith
  have hdec5 : ∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 2 ((1 : ℝ) / 100) := by
    intro r c
    have hw := noisy_css_decoded_game_win_prob_ge r c 2 ((1 : ℝ) / 100) (by norm_num) (by norm_num)
    have hc : (Nat.choose ((2 * 2 + 1) * (2 * 2 + 1)) (2 + 1) : ℝ) = 2300 := by
      exact_mod_cast choose_25_3
    rw [hc] at hw
    have hnum : (1 : ℝ) - 4 * 2300 * ((1 : ℝ) / 100) ^ (2 + 1) = (990800 : ℝ) / 1000000 := by norm_num
    rw [hnum] at hw
    have hgt : (8 : ℝ) / 9 < (990800 : ℝ) / 1000000 := by norm_num
    linarith
  have hdec7 : ∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 3 ((1 : ℝ) / 100) := by
    intro r c
    have hw := noisy_css_decoded_game_win_prob_ge r c 3 ((1 : ℝ) / 100) (by norm_num) (by norm_num)
    have hc : (Nat.choose ((2 * 3 + 1) * (2 * 3 + 1)) (3 + 1) : ℝ) = 211876 := by
      exact_mod_cast choose_49_4
    rw [hc] at hw
    have hnum : (1 : ℝ) - 4 * 211876 * ((1 : ℝ) / 100) ^ (3 + 1) = (99152496 : ℝ) / 100000000 := by norm_num
    rw [hnum] at hw
    have hgt : (8 : ℝ) / 9 < (99152496 : ℝ) / 100000000 := by norm_num
    linarith
  exact ⟨by linarith, by linarith, hdec3, hdec5, hdec7⟩

/-- Honest union-bound divergence witness at `q0 = 1/40`: the crude combinatorial bound
    already increases from `d = 3` (`0.09`) to `d = 5` (`0.14375 > 1/9`), so Peierls connected-walk
    counting (`[Open]`) is needed for asymptotic fault-tolerance threshold claims. -/
theorem noisyCSSMPUnionFailBound_diverges_q0 :
    noisyCSSMPUnionFailBound 1 ((1 : ℝ) / 40) < noisyCSSMPUnionFailBound 2 ((1 : ℝ) / 40) := by
  have hb1 : noisyCSSMPUnionFailBound 1 ((1 : ℝ) / 40) = (9 : ℝ) / 100 := by
    unfold noisyCSSMPUnionFailBound
    have hc : (Nat.choose ((2 * 1 + 1) * (2 * 1 + 1)) (1 + 1) : ℝ) = 36 := by
      exact_mod_cast choose_nine_two
    rw [hc]; norm_num
  have hb2 : noisyCSSMPUnionFailBound 2 ((1 : ℝ) / 40) = (23 : ℝ) / 160 := by
    unfold noisyCSSMPUnionFailBound
    have hc : (Nat.choose ((2 * 2 + 1) * (2 * 2 + 1)) (2 + 1) : ℝ) = 2300 := by
      exact_mod_cast choose_25_3
    rw [hc]; norm_num
  linarith

/-- Honest union-bound divergence witness at `q1 = 1/100`: after decreasing across `d in {3, 5, 7}`,
    the crude `C(d^2, t+1)` union bound increases at `d = 9` (`t = 4`: `0.0102486384 > 0.00847504`). -/
theorem noisyCSSMPUnionFailBound_diverges_q1 :
    noisyCSSMPUnionFailBound 3 ((1 : ℝ) / 100) < noisyCSSMPUnionFailBound 4 ((1 : ℝ) / 100) := by
  have hb3 : noisyCSSMPUnionFailBound 3 ((1 : ℝ) / 100) = (847504 : ℝ) / 100000000 := by
    unfold noisyCSSMPUnionFailBound
    have hc : (Nat.choose ((2 * 3 + 1) * (2 * 3 + 1)) (3 + 1) : ℝ) = 211876 := by
      exact_mod_cast choose_49_4
    rw [hc]; norm_num
  have hb4 : noisyCSSMPUnionFailBound 4 ((1 : ℝ) / 100) = (102486384 : ℝ) / 10000000000 := by
    unfold noisyCSSMPUnionFailBound
    have hc : (Nat.choose ((2 * 4 + 1) * (2 * 4 + 1)) (4 + 1) : ℝ) = 25621596 := by
      exact_mod_cast choose_81_5
    rw [hc]; norm_num
  linarith

/-! ## Section 5: Scope & Firewall Honest Walls (`[Open]`) -/

/-- Scope-label witness packaging the proved `BGK2NoisyLaw` side alongside external Boolean
    scope flags separating code-capacity prep from 3D RHG, `P != BQP`, and evaluation targets. -/
structure BGK2Witness where
  effectiveNoiseRate : ℝ
  codeDistance : Nat
  usesSingleRoundCodeCapacityPrep : Bool
  provesFull3DRHGFaultTolerance : Bool
  establishesPNeBQP : Bool
  evaluativeAlignmentTarget : Bool

/-- Admissible BGK2 code-capacity Mermin-Peres separation law (independent of external scope flags). -/
def BGK2NoisyLaw (w : BGK2Witness) : Prop :=
  w.codeDistance = 3 ∧
  w.effectiveNoiseRate = (1 : ℝ) / 40 ∧
  w.usesSingleRoundCodeCapacityPrep = true ∧
  ∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 1 w.effectiveNoiseRate

/-- Scope-label non-entailment via `Becoming.Kernel.Modal.ParamIndep`: setting external
    Boolean flags on a `BGK2Witness` preserves `BGK2NoisyLaw`. -/
theorem bgk2_law_param_indep_flag
    (upd : BGK2Witness → Bool → BGK2Witness)
    (hdist : ∀ w b, (upd w b).codeDistance = w.codeDistance)
    (hrate : ∀ w b, (upd w b).effectiveNoiseRate = w.effectiveNoiseRate)
    (hprep : ∀ w b, (upd w b).usesSingleRoundCodeCapacityPrep = w.usesSingleRoundCodeCapacityPrep)
    (flagFn : BGK2Witness → Bool)
    (hflag : ∀ w b, flagFn (upd w b) = b) :
    ¬ (∀ w : BGK2Witness, BGK2NoisyLaw w → flagFn w = true) := by
  let wBase : BGK2Witness :=
    { effectiveNoiseRate := (1 : ℝ) / 40
    , codeDistance := 3
    , usesSingleRoundCodeCapacityPrep := true
    , provesFull3DRHGFaultTolerance := false
    , establishesPNeBQP := false
    , evaluativeAlignmentTarget := false
    }
  have hLawFun : ∀ b : Bool, BGK2NoisyLaw (upd wBase b) := by
    intro b
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hdist wBase b).trans rfl
    · exact (hrate wBase b).trans rfl
    · exact (hprep wBase b).trans rfl
    · rw [hrate wBase b]
      exact noisy_css_d3_beats_eight_ninths_at_q0.2.1
  have hInd : Becoming.Kernel.Modal.ParamIndep
      (fun (_ : Unit) (b : Bool) => BGK2NoisyLaw (upd wBase b)) :=
    fun _ _ _ _ => hLawFun _
  have hImp : ¬ (∀ (_ : Unit) (b : Bool), BGK2NoisyLaw (upd wBase b) → b = true) :=
    @Becoming.Kernel.Modal.ParamIndep.cannot_entail Unit Bool
      (fun (_ : Unit) (b : Bool) => BGK2NoisyLaw (upd wBase b))
      hInd (fun b => b = true) () true (hLawFun true) false (by intro h; cases h)
  intro hall
  apply hImp
  intro _ b hlb
  have hflagTrue := hall (upd wBase b) hlb
  rw [hflag wBase b] at hflagTrue
  exact hflagTrue

/-- Scope-label Firewall (`[Open]`): single-round code-capacity `BGK2NoisyLaw` does not force
    the external `provesFull3DRHGFaultTolerance` flag (`BGK2 ⊭ 3D RHG` in scope model). -/
theorem bgk2_code_capacity_prep_not_entails_full_rhg :
    ¬ (∀ w : BGK2Witness, BGK2NoisyLaw w → w.provesFull3DRHGFaultTolerance = true) :=
  bgk2_law_param_indep_flag
    (fun w b => { w with provesFull3DRHGFaultTolerance := b })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun w => w.provesFull3DRHGFaultTolerance) (fun _ _ => rfl)

/-- Scope-label non-entailment wall: `BGK2NoisyLaw` does not force `establishesPNeBQP` (`⊭ P != BQP`). -/
theorem bgk2_noisy_separation_not_entails_p_ne_bqp :
    ¬ (∀ w : BGK2Witness, BGK2NoisyLaw w → w.establishesPNeBQP = true) :=
  bgk2_law_param_indep_flag
    (fun w b => { w with establishesPNeBQP := b })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun w => w.establishesPNeBQP) (fun _ _ => rfl)

/-- Firewall 2 (`Dynamics ⊭ Orientation`): `BGK2NoisyLaw` does not force an evaluative target. -/
theorem bgk2_evaluative_non_entails :
    ¬ (∀ w : BGK2Witness, BGK2NoisyLaw w → w.evaluativeAlignmentTarget = true) :=
  bgk2_law_param_indep_flag
    (fun w b => { w with evaluativeAlignmentTarget := b })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun w => w.evaluativeAlignmentTarget) (fun _ _ => rfl)

/-- Firewall 1 (`Finite ⊭ Eternal`): agreeing with the proved decoded `d=3, q0=1/40` separation
    on every finite prefix `0..T` does not prevent sub-threshold drop at `T + 1`. -/
theorem bgk2_finite_noise_benchmark_prefix_wall (T : Nat) :
    ∃ trace : Nat → ℝ,
      (∀ k, k ≤ T → (8 : ℝ) / 9 < trace k) ∧
      trace (T + 1) ≤ (8 : ℝ) / 9 := by
  refine ⟨fun k =>
    if k ≤ T then fourPatchDecodedGameWinProb MPIdx.zero MPIdx.zero 1 ((1 : ℝ) / 40)
    else (1 : ℝ) / 2, ?_, ?_⟩
  · intro k hk
    dsimp only
    rw [if_pos hk]
    exact noisy_css_d3_beats_eight_ninths_at_q0.2.1 MPIdx.zero MPIdx.zero
  · dsimp only
    rw [if_neg (by omega : ¬ (T + 1 ≤ T))]
    norm_num

end QuantumShallowAdvantage
