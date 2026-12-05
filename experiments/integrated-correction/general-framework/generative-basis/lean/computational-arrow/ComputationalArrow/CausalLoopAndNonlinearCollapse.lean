import QuantumOperatorLayer.QuantumL3
import OperationalSpace.Base
import QuantumOperatorLayer
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Computational Arrow of Time: Linear CPTP SAT Wall vs. Causal-Loop, Post-Selection & Nonlinear Collapse

Module 3 of `ComputationalArrow` (Row `CB2`, 3 December 2026). Formalizes how the
physical structure of linear, forward-causal CPTP quantum mechanics blocks single-call
amplification of exponentially small SAT signals, whereas breaking forward causality
(Deutschian closed timelike curves), conditioning on exponentially rare outcomes
(`PostBQP`), or breaking quantum linearity (Abrams–Lloyd state amplification) collapses
the prepared SAT flag model. The input is a prepared Bernoulli `flagState`, not a free
SAT oracle. The Deutsch model assumes single-call access to a fixed point of the specified
channel; post-selection conditions on a scalar event, not its sampling time. The smooth
map `nonlinearAmp` is supplied for iteration, not implemented by a linear CPTP channel:

1. **SAT Flag Qubit & Linear CPTP Non-Amplification (`flagState`, `traceDist_flagState`,
   `traceDist_flagState_zero`, `linear_cptp_cannot_amplify_sat_signal`,
   `linear_cptp_sat_single_witness_exponential_wall`):**
   Embeds diagonal flag states `diag(1 - p, p)` isometrically via
   `OperationalSpace.Models.QuantumL3.l3_commutative_recovers_l2` and derives the exact
   trace-distance ceiling `≤ satProb V` (and `≤ 1 / 2 ^ n` for unique-SAT on `Fin (2 ^ n)`)
   directly from `OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm`.
2. **Deutschian CTC Fixed-Point Channel Solves Arbitrary SAT in One Verifier Call
   (`ctcStep`, `deutschCTCChannel`, `IsDeutschFixedPoint`,
   `deutsch_ctc_sat_fixed_point_exists`,
   `deutsch_ctc_sat_every_fixed_point_supported_on_witnesses`,
   `deutsch_ctc_unsat_unique_uniform_fixed_point`, `deutsch_ctc_decides_sat_exactly`,
   `deutsch_ctc_unique_witness_violates_cptp_wall`):**
   Lifts the single-call cyclic verifier step `ctcStep V` to a genuine finite-dimensional
   CPTP `KrausChannel (Fin N) (Fin N) (Fin N)`. Every Deutsch fixed point for a satisfiable
   verifier is diagonal and supported exclusively on SAT witnesses (`witnessMeasureProb = 1`),
   whereas an unsatisfiable verifier has `DensityState.maxMixed (Fin N)` as its unique
   fixed point (`witnessMeasureProb = 0`).
3. **Physical Post-Selection (`PostBQP` — Aaronson 2005) Amplifies Exponentially Small
   SAT Signals in One Call (`postSelectProb`, `postSelect_denom_pos`,
   `postSelect_unsat_zero`, `postSelect_sat_constant_gap`, `postSelect_violates_cptp_dpi`):**
   Conditioning on a tilted trigger with `δ = 1 / (4 * 2 ^ n)` maps `0` to `0` and any
   `p ∈ [1 / 2 ^ n, 1]` into `[3 / 5, 1]`, violating the linear CPTP trace-distance ceiling
   for every `n ≥ 1`.
4. **Abrams–Lloyd Nonlinear Quantum State Amplification Violates Base-Norm DPI in `n + 1` Steps
   (`nonlinearAmp`, `nonlinearAmp_mem_unit`, `nonlinearAmp_iterate_eq`,
   `nonlinearAmp_amplifies_sat_in_linear_steps`, `nonlinearAmp_violates_cptp_dpi`):**
   Proves the exact closed-form iterate law for `p ↦ (2 * p) / (1 + p)` and shows that
   `n + 1` nonlinear steps amplify `[1 / 2 ^ n, 1]` into `[2 / 3, 1]` while fixing `0`,
   directly contradicting `linear_cptp_cannot_amplify_sat_signal` for every `n ≥ 1`.

All declarations are named and non-private, avoid `lemma`/`class`/`instance`/`opaque`/
`partial`/`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, import zero `UniversalKernel`
modules, and depend only on Lean's three standard axioms.
-/

namespace ComputationalArrow

open scoped Matrix BigOperators
open QuantumOperatorLayer
open OperationalSpace
open OperationalSpace.Models.QuantumL3

/-! ## Section 1: SAT Flag Qubit & Linear CPTP Non-Amplification -/

/-- Number of satisfying assignments of a finite Boolean verifier `V : Fin N → Bool`. -/
def satCount {N : Nat} (V : Fin N → Bool) : Nat :=
  (Finset.univ.filter (fun x : Fin N => V x = true)).card

/-- Uniform satisfying fraction `satCount V / N` of a finite Boolean verifier `V : Fin N → Bool`. -/
noncomputable def satProb {N : Nat} (V : Fin N → Bool) : ℝ :=
  (satCount V : ℝ) / (N : ℝ)

theorem satCount_le_size {N : Nat} (V : Fin N → Bool) : satCount V ≤ N := by
  unfold satCount
  calc
    (Finset.univ.filter (fun x : Fin N => V x = true)).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := Finset.card_fin N

theorem satProb_nonneg {N : Nat} (V : Fin N → Bool) : 0 ≤ satProb V :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem satProb_le_one {N : Nat} (V : Fin N → Bool) : satProb V ≤ 1 := by
  unfold satProb
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (satCount_le_size V)) (Nat.cast_nonneg N)

theorem satProb_eq_zero_of_unsat {N : Nat} (V : Fin N → Bool)
    (hunsat : ∀ x : Fin N, V x = false) : satProb V = 0 := by
  unfold satProb satCount
  have hempty : Finset.univ.filter (fun x : Fin N => V x = true) = ∅ := by
    ext x
    simp [hunsat x]
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

theorem satProb_ge_inv_of_sat {N : Nat} (V : Fin N → Bool)
    (hsat : ∃ x : Fin N, V x = true) : 1 / (N : ℝ) ≤ satProb V := by
  rcases hsat with ⟨x, hx⟩
  have hmem : x ∈ Finset.univ.filter (fun y : Fin N => V y = true) := by
    simp [hx]
  have hcard : 1 ≤ satCount V := Finset.one_le_card.mpr ⟨x, hmem⟩
  unfold satProb
  have h1 : (1 : ℝ) ≤ (satCount V : ℝ) := by exact_mod_cast hcard
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)

theorem inv_two_pow_nonneg (n : Nat) : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
  positivity

theorem inv_two_pow_le_one (n : Nat) : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)

/-- Classical Bernoulli flag distribution `(1 - p, p)` on `Fin 2`. -/
def flagDist (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ObservationalFidelity.FinDist (Fin 2) where
  w := ![1 - p, p]
  nonneg := fun i => by
    fin_cases i
    · simpa using sub_nonneg.mpr h1
    · simpa using h0
  sum_eq_one := by
    rw [Fin.sum_univ_two]
    simp

/-- Diagonal SAT flag-qubit density state `diag(1 - p, p)` on `Fin 2`. -/
noncomputable def flagState (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : DensityState (Fin 2) where
  mat := Matrix.diagonal ![((1 - p : ℝ) : ℂ), (p : ℂ)]
  psd := by
    have hmat : Matrix.diagonal ![((1 - p : ℝ) : ℂ), (p : ℂ)] =
        Matrix.diagonal (fun i : Fin 2 => ((![1 - p, p] i : ℝ) : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hmat]
    refine IsPosSemidef.diagonal fun i => ?_
    fin_cases i
    · simpa using sub_nonneg.mpr h1
    · simpa using h0
  trace_one := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp

/-- `flagState p` coincides identically with the L2-to-L3 diagonal embedding `diagState (flagDist p)`. -/
theorem flagState_eq_diagState (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    flagState p h0 h1 = diagState (flagDist p h0 h1) := by
  apply DensityState.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flagState, diagState_mat, flagDist]

/-- Flag qubit induced by a single verifier call on a uniform superposition/distribution over `Fin N`. -/
noncomputable def satFlagState {N : Nat} (V : Fin N → Bool) : DensityState (Fin 2) :=
  flagState (satProb V) (satProb_nonneg V) (satProb_le_one V)

theorem satFlagState_unsat {N : Nat} (V : Fin N → Bool)
    (hunsat : ∀ x : Fin N, V x = false) :
    satFlagState V = flagState 0 le_rfl zero_le_one := by
  apply DensityState.ext
  have hz : satProb V = 0 := satProb_eq_zero_of_unsat V hunsat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [satFlagState, flagState, hz]

/-- Exact trace distance between two diagonal flag-qubit density states, routed through
`OperationalSpace.Models.QuantumL3.l3_commutative_recovers_l2`. -/
theorem traceDist_flagState (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    traceDist (flagState p hp0 hp1) (flagState q hq0 hq1) = |p - q| := by
  rw [flagState_eq_diagState p hp0 hp1, flagState_eq_diagState q hq0 hq1,
    l3_commutative_recovers_l2.2.2]
  change (1 / 2 : ℝ) * ∑ i : Fin 2, |(flagDist p hp0 hp1).w i - (flagDist q hq0 hq1).w i| = |p - q|
  rw [Fin.sum_univ_two]
  simp only [flagDist, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsub : (1 - p) - (1 - q) = -(p - q) := by ring
  rw [hsub, abs_neg]
  ring

/-- **Exact Flag-State Distance from UNSAT (`traceDist_flagState_zero`):**
`traceDist (flagState 0) (flagState p) = p` for every `p ∈ [0, 1]`. -/
theorem traceDist_flagState_zero (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    traceDist (flagState 0 le_rfl zero_le_one) (flagState p h0 h1) = p := by
  rw [traceDist_flagState 0 p le_rfl zero_le_one h0 h1, zero_sub, abs_neg, abs_of_nonneg h0]

/-- **Linear CPTP Non-Amplification (`linear_cptp_cannot_amplify_sat_signal`):**
No finite-dimensional CPTP Kraus channel can amplify the trace distance between the UNSAT
flag state `flagState 0` and `flagState p` above `p` (routed directly through
`OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm`). -/
theorem linear_cptp_cannot_amplify_sat_signal {ι m : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m]
    (Φ : KrausChannel ι (Fin 2) m) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    traceDist (Φ.applyDensity (flagState 0 le_rfl zero_le_one))
      (Φ.applyDensity (flagState p h0 h1)) ≤ p := by
  calc
    traceDist (Φ.applyDensity (flagState 0 le_rfl zero_le_one))
        (Φ.applyDensity (flagState p h0 h1))
        ≤ traceDist (flagState 0 le_rfl zero_le_one) (flagState p h0 h1) :=
      l3_kraus_traceDist_dpi_via_baseNorm Φ (flagState 0 le_rfl zero_le_one) (flagState p h0 h1)
    _ = p := traceDist_flagState_zero p h0 h1

/-- **Unique-SAT Exponential CPTP Wall (`linear_cptp_sat_single_witness_exponential_wall`):**
When `V : Fin (2 ^ n) → Bool` has a unique satisfying witness (`satCount V = 1`),
`satProb V = 1 / 2 ^ n` and no linear CPTP Kraus channel can separate its flag state
from the UNSAT flag state in trace distance by more than `1 / 2 ^ n`. -/
theorem linear_cptp_sat_single_witness_exponential_wall {ι m : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] {n : Nat} (V : Fin (2 ^ n) → Bool) (huniq : satCount V = 1)
    (Φ : KrausChannel ι (Fin 2) m) :
    satProb V = 1 / (2 : ℝ) ^ n ∧
    traceDist (Φ.applyDensity (flagState 0 le_rfl zero_le_one))
      (Φ.applyDensity (satFlagState V)) ≤ 1 / (2 : ℝ) ^ n := by
  have hprob : satProb V = 1 / (2 : ℝ) ^ n := by
    unfold satProb
    rw [huniq]
    push_cast
    rfl
  refine ⟨hprob, ?_⟩
  calc
    traceDist (Φ.applyDensity (flagState 0 le_rfl zero_le_one))
        (Φ.applyDensity (satFlagState V))
        ≤ satProb V :=
      linear_cptp_cannot_amplify_sat_signal Φ (satProb V) (satProb_nonneg V) (satProb_le_one V)
    _ = 1 / (2 : ℝ) ^ n := hprob

/-! ## Section 2: Deutschian Closed Timelike Curve (CTC) Fixed-Point SAT Solver -/

/-- Cyclic successor `x ↦ (x + 1) mod N` on `Fin N`. -/
def ctcNext {N : Nat} (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨(x.val + 1) % N, Nat.mod_lt _ hN⟩

/-- Cyclic predecessor `x ↦ (x + N - 1) mod N` on `Fin N`. -/
def ctcPrev {N : Nat} (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨(x.val + (N - 1)) % N, Nat.mod_lt _ hN⟩

theorem ctcNext_ctcPrev {N : Nat} (hN : 0 < N) (x : Fin N) :
    ctcNext hN (ctcPrev hN x) = x := by
  apply Fin.ext
  dsimp only [ctcNext, ctcPrev]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.sub_add_cancel hN,
    Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

theorem ctcPrev_ctcNext {N : Nat} (hN : 0 < N) (x : Fin N) :
    ctcPrev hN (ctcNext hN x) = x := by
  apply Fin.ext
  dsimp only [ctcNext, ctcPrev]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_sub_of_le hN,
    Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

theorem ctcNext_eq_iff {N : Nat} (hN : 0 < N) (z y : Fin N) :
    ctcNext hN z = y ↔ z = ctcPrev hN y := by
  constructor
  · intro h
    rw [← h, ctcPrev_ctcNext]
  · intro h
    rw [h, ctcNext_ctcPrev]

theorem ctcNext_iterate_val {N : Nat} (hN : 0 < N) (k : Nat) (x : Fin N) :
    (Nat.iterate (ctcNext hN) k x).val = (x.val + k) % N := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((Nat.iterate (ctcNext hN) k x).val + 1) % N = (x.val + (k + 1)) % N
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem ctcPrev_iterate_ctcNext_iterate {N : Nat} (hN : 0 < N) (k : Nat) (x : Fin N) :
    Nat.iterate (ctcPrev hN) k (Nat.iterate (ctcNext hN) k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ctcPrev_ctcNext, ih]

/-- Every pair of states on the `Fin N` cycle is connected by iterating `ctcPrev hN`. -/
theorem exists_ctcPrev_iterate_eq {N : Nat} (hN : 0 < N) (y x : Fin N) :
    ∃ k : Nat, Nat.iterate (ctcPrev hN) k y = x := by
  let k : Nat := y.val + (N - x.val)
  have hnext : Nat.iterate (ctcNext hN) k x = y := by
    apply Fin.ext
    rw [ctcNext_iterate_val]
    have hsum : x.val + k = y.val + N := by
      have hxle : x.val ≤ N := Nat.le_of_lt x.isLt
      dsimp only [k]
      omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  refine ⟨k, ?_⟩
  rw [← hnext, ctcPrev_iterate_ctcNext_iterate]

/-- Single-call classical Deutschian CTC transition: halt on a SAT witness, otherwise advance
by one modular increment around `Fin N`. -/
def ctcStep {N : Nat} (V : Fin N → Bool) (hN : 0 < N) (x : Fin N) : Fin N :=
  if V x = true then x else ctcNext hN x

/-- Exact product of elementary matrix units `E_{ij} * E_{kl} = δ_{jk} E_{il}`. -/
theorem elemMat_mul_elemMat {n : Type*} [Fintype n] [DecidableEq n] (i j k l : n) :
    elemMat i j * elemMat k l = if j = k then elemMat i l else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  dsimp only [elemMat, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · split_ifs <;> simp_all
  · intro m _ hmj
    simp [hmj]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Conjugation by an elementary matrix unit `E_{ij} X E_{ij}ᴴ = X_{jj} E_{ii}`. -/
theorem elemMat_conj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (X : Matrix n n ℂ) (a b : n) :
    (elemMat i j * X * (elemMat i j)ᴴ) a b = if a = i ∧ b = i then X j j else 0 := by
  rw [elemMat_conjTranspose, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · dsimp only [elemMat, Matrix.of_apply]
      split_ifs <;> simp_all
    · intro m _ hmj
      dsimp only [elemMat, Matrix.of_apply]
      simp [hmj]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  · intro m _ hmj
    dsimp only [elemMat, Matrix.of_apply]
    simp [hmj]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Genuine finite-dimensional CPTP quantum channel implementing the single-call Deutschian
CTC transition `j ↦ |ctcStep V hN j⟩⟨j|` with Kraus operators `K_j = elemMat (ctcStep V hN j) j`. -/
noncomputable def deutschCTCChannel {N : Nat} (V : Fin N → Bool) (hN : 0 < N) :
    KrausChannel (Fin N) (Fin N) (Fin N) where
  kraus j := elemMat (ctcStep V hN j) j
  tp := by
    ext a b
    rw [Matrix.sum_apply]
    have hterm : ∀ j : Fin N,
        ((elemMat (ctcStep V hN j) j)ᴴ * elemMat (ctcStep V hN j) j) a b =
          elemMat j j a b := fun j => by
      rw [elemMat_conjTranspose, elemMat_mul_elemMat, if_pos rfl]
    simp_rw [hterm, elemMat, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, Finset.sum_eq_single a]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro hmem
        exact absurd (Finset.mem_univ a) hmem
    · rw [Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro haj hbj
      exact hab (haj.trans hbj.symm)

/-- Exact matrix-entry formula for `deutschCTCChannel V hN`: every output is diagonal,
with diagonal entries equal to the Markov pushforward of `ctcStep V hN`. -/
theorem deutschCTCChannel_apply_entry {N : Nat} (V : Fin N → Bool) (hN : 0 < N)
    (X : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    (deutschCTCChannel V hN).apply X a b =
      if a = b then
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => ctcStep V hN j = a), X j j
      else 0 := by
  change (∑ j : Fin N, elemMat (ctcStep V hN j) j * X * (elemMat (ctcStep V hN j) j)ᴴ) a b = _
  rw [Matrix.sum_apply]
  simp_rw [elemMat_conj_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hja : ctcStep V hN j = a
    · simp [hja]
    · simp [hja, Ne.symm hja]
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (h.1.trans h.2.symm) hab

/-- Deutsch self-consistency fixed-point condition `Φ_CTC(ρ) = ρ` on the CTC register. -/
def IsDeutschFixedPoint {N : Nat} (V : Fin N → Bool) (hN : 0 < N)
    (ρ : DensityState (Fin N)) : Prop :=
  (deutschCTCChannel V hN).applyDensity ρ = ρ

/-- Computational basis unit vector `|x⟩` on `Fin N`. -/
def basisVec {N : Nat} (x : Fin N) : Fin N → ℂ :=
  Pi.single x 1

theorem basisVec_norm {N : Nat} (x : Fin N) : star (basisVec x) ⬝ᵥ basisVec x = 1 := by
  simp [basisVec, dotProduct, Pi.single_apply]

/-- Computational basis pure state `|x⟩⟨x|` as a `DensityState (Fin N)`. -/
noncomputable def basisPureState {N : Nat} (x : Fin N) : DensityState (Fin N) :=
  DensityState.pure (basisVec x) (basisVec_norm x)

theorem basisPureState_mat_apply {N : Nat} (x a b : Fin N) :
    (basisPureState x).mat a b = if a = x ∧ b = x then 1 else 0 := by
  simp only [basisPureState, DensityState.pure, Matrix.vecMulVec_apply, Pi.star_apply,
    basisVec, Pi.single_apply]
  split_ifs <;> simp_all

/-- Orthogonal SAT-witness projector `P_V = ∑_{V y = true} |y⟩⟨y|`. -/
def satWitnessProj {N : Nat} (V : Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun y : Fin N => if V y = true then 1 else 0)

/-- Born probability of measuring a valid SAT witness of `V` in the computational basis on `ρ`. -/
noncomputable def witnessMeasureProb {N : Nat} (V : Fin N → Bool)
    (ρ : DensityState (Fin N)) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin N => V y = true), (ρ.mat y y).re

theorem witnessMeasureProb_eq_proj_trace {N : Nat} (V : Fin N → Bool)
    (ρ : DensityState (Fin N)) :
    witnessMeasureProb V ρ = (satWitnessProj V * ρ.mat).trace.re := by
  unfold witnessMeasureProb satWitnessProj
  rw [Matrix.trace, Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  split_ifs <;> simp

/-- Every SAT witness basis state `|x⟩⟨x|` is an exact Deutsch fixed point of `deutschCTCChannel`. -/
theorem deutsch_ctc_witness_is_fixed_point {N : Nat} (V : Fin N → Bool) (hN : 0 < N)
    {x : Fin N} (hx : V x = true) :
    IsDeutschFixedPoint V hN (basisPureState x) := by
  apply DensityState.ext
  ext a b
  change (deutschCTCChannel V hN).apply (basisPureState x).mat a b = (basisPureState x).mat a b
  rw [deutschCTCChannel_apply_entry, basisPureState_mat_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.sum_filter]
    have hstepx : ctcStep V hN x = x := by simp [ctcStep, hx]
    rw [Finset.sum_eq_single x]
    · simp only [basisPureState_mat_apply, and_self, ↓reduceIte, hstepx]
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hxa, Ne.symm hxa]
    · intro j _ hjx
      simp [basisPureState_mat_apply, hjx]
    · intro hmem
      exact absurd (Finset.mem_univ x) hmem
  · rw [if_neg hab]
    have hne : ¬ (a = x ∧ b = x) := fun h => hab (h.1.trans h.2.symm)
    rw [if_neg hne]

/-- **Deutsch CTC Flagship 1 (`deutsch_ctc_sat_fixed_point_exists`):**
Whenever `V : Fin N → Bool` is satisfiable (`∃ x, V x = true`), there exists a pure
computational-basis Deutsch fixed point `|x⟩⟨x|` witnessing `V x = true`. -/
theorem deutsch_ctc_sat_fixed_point_exists {N : Nat} (V : Fin N → Bool) (hN : 0 < N)
    (hsat : ∃ x : Fin N, V x = true) :
    ∃ x : Fin N, V x = true ∧ IsDeutschFixedPoint V hN (basisPureState x) := by
  rcases hsat with ⟨x, hx⟩
  exact ⟨x, hx, deutsch_ctc_witness_is_fixed_point V hN hx⟩

/-- Preimage characterization for any non-witness `y` (`V y = false`): the only possible
preimage of `y` under `ctcStep V hN` is `ctcPrev hN y`, provided `V (ctcPrev hN y) = false`. -/
theorem ctcStep_eq_nonwitness_iff {N : Nat} (V : Fin N → Bool) (hN : 0 < N)
    {y : Fin N} (hy : V y = false) (j : Fin N) :
    ctcStep V hN j = y ↔ j = ctcPrev hN y ∧ V (ctcPrev hN y) = false := by
  constructor
  · intro hstep
    by_cases hj : V j = true
    · exfalso
      have hjy : j = y := by simpa [ctcStep, hj] using hstep
      rw [hjy, hy] at hj
      exact Bool.false_ne_true hj
    · have hjf : V j = false := Bool.eq_false_iff.mpr hj
      have hnext : ctcNext hN j = y := by simpa [ctcStep, hjf] using hstep
      have hjeq : j = ctcPrev hN y := (ctcNext_eq_iff hN j y).mp hnext
      refine ⟨hjeq, ?_⟩
      rwa [← hjeq]
  · rintro ⟨rfl, hprev⟩
    simp [ctcStep, hprev, ctcNext_ctcPrev]

/-- Diagonal recurrence of any Deutsch fixed point at a non-witness `y`:
`ρ_{y,y} = 0` if `V (ctcPrev y) = true`, and `ρ_{y,y} = ρ_{ctcPrev y, ctcPrev y}` if `V (ctcPrev y) = false`. -/
theorem deutsch_fixed_point_nonwitness_step {N : Nat} (V : Fin N → Bool) (hN : 0 < N)
    {ρ : DensityState (Fin N)} (hfix : IsDeutschFixedPoint V hN ρ)
    {y : Fin N} (hy : V y = false) :
    ρ.mat y y = if V (ctcPrev hN y) = false then ρ.mat (ctcPrev hN y) (ctcPrev hN y) else 0 := by
  have hentry : (deutschCTCChannel V hN).apply ρ.mat y y = ρ.mat y y := by
    have hmat := congrArg DensityState.mat hfix
    exact congrFun (congrFun hmat y) y
  rw [← hentry, deutschCTCChannel_apply_entry, if_pos rfl, Finset.sum_filter]
  by_cases hprev : V (ctcPrev hN y) = false
  · rw [if_pos hprev, Finset.sum_eq_single (ctcPrev hN y)]
    · rw [if_pos ((ctcStep_eq_nonwitness_iff V hN hy (ctcPrev hN y)).mpr ⟨rfl, hprev⟩)]
    · intro j _ hne
      have hnot : ctcStep V hN j ≠ y := fun h =>
        hne ((ctcStep_eq_nonwitness_iff V hN hy j).mp h).1
      rw [if_neg hnot]
    · intro hmem
      exact absurd (Finset.mem_univ (ctcPrev hN y)) hmem
  · rw [if_neg hprev]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ctcStep V hN j ≠ y := fun h =>
      hprev ((ctcStep_eq_nonwitness_iff V hN hy j).mp h).2
    rw [if_neg hnot]

/-- Backward cycle induction forcing `ρ_{y,y} = 0` at every non-witness `y` reachable in `k`
predecessor steps from a witness `x`. -/
theorem deutsch_fixed_point_zero_at_nonwitness_of_dist {N : Nat} (V : Fin N → Bool) (hN : 0 < N)
    {ρ : DensityState (Fin N)} (hfix : IsDeutschFixedPoint V hN ρ)
    {x : Fin N} (hx : V x = true) :
    ∀ (k : Nat) (y : Fin N), Nat.iterate (ctcPrev hN) k y = x → V y = false → ρ.mat y y = 0
  | 0, y, hreach, hy => by
    have hyx : y = x := hreach
    rw [hyx, hx] at hy
    exact Bool.noConfusion hy
  | k + 1, y, hreach, hy => by
    rw [deutsch_fixed_point_nonwitness_step V hN hfix hy]
    split_ifs with hprev
    · rw [Function.iterate_succ_apply] at hreach
      exact deutsch_fixed_point_zero_at_nonwitness_of_dist V hN hfix hx k (ctcPrev hN y)
        hreach hprev
    · rfl

/-- **Deutsch CTC Flagship 2 (`deutsch_ctc_sat_every_fixed_point_supported_on_witnesses`):**
Whenever `V : Fin N → Bool` is satisfiable, EVERY Deutsch fixed point `ρ` of
`deutschCTCChannel V hN` is diagonal, vanishes identically on every non-witness `y`,
and puts total probability mass `1` on the SAT witness set (`witnessMeasureProb V ρ = 1`). -/
theorem deutsch_ctc_sat_every_fixed_point_supported_on_witnesses {N : Nat}
    (V : Fin N → Bool) (hN : 0 < N) (hsat : ∃ x : Fin N, V x = true)
    {ρ : DensityState (Fin N)} (hfix : IsDeutschFixedPoint V hN ρ) :
    (∀ a b : Fin N, a ≠ b → ρ.mat a b = 0) ∧
    (∀ y : Fin N, V y = false → ρ.mat y y = 0) ∧
    witnessMeasureProb V ρ = 1 := by
  have hdiag : ∀ a b : Fin N, a ≠ b → ρ.mat a b = 0 := by
    intro a b hab
    have hentry : (deutschCTCChannel V hN).apply ρ.mat a b = ρ.mat a b := by
      have hmat := congrArg DensityState.mat hfix
      exact congrFun (congrFun hmat a) b
    rw [← hentry, deutschCTCChannel_apply_entry, if_neg hab]
  rcases hsat with ⟨x, hx⟩
  have hnonwit : ∀ y : Fin N, V y = false → ρ.mat y y = 0 := by
    intro y hy
    rcases exists_ctcPrev_iterate_eq hN y x with ⟨k, hk⟩
    exact deutsch_fixed_point_zero_at_nonwitness_of_dist V hN hfix hx k y hk hy
  have hprob : witnessMeasureProb V ρ = 1 := by
    have htr : ∑ y : Fin N, (ρ.mat y y).re = 1 := by
      rw [← Complex.re_sum]
      exact ρ.trace_re
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun y : Fin N => V y = true) (fun y : Fin N => (ρ.mat y y).re)
    have hzero : ∑ y ∈ Finset.univ.filter (fun y : Fin N => ¬ V y = true), (ρ.mat y y).re = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hvf : V y = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hy).2
      rw [hnonwit y hvf, Complex.zero_re]
    unfold witnessMeasureProb
    linarith
  exact ⟨hdiag, hnonwit, hprob⟩

/-- **Deutsch CTC Flagship 3 (`deutsch_ctc_unsat_unique_uniform_fixed_point`):**
When `V : Fin N → Bool` is unsatisfiable (`∀ x, V x = false`), `DensityState.maxMixed (Fin N)`
is a Deutsch fixed point AND is the UNIQUE Deutsch fixed point of `deutschCTCChannel V`. -/
theorem deutsch_ctc_unsat_unique_uniform_fixed_point {N : Nat} [NeZero N]
    (V : Fin N → Bool) (hunsat : ∀ x : Fin N, V x = false) :
    IsDeutschFixedPoint V (NeZero.pos N) (DensityState.maxMixed (Fin N)) ∧
    ∀ ρ : DensityState (Fin N),
      IsDeutschFixedPoint V (NeZero.pos N) ρ → ρ = DensityState.maxMixed (Fin N) := by
  have hN : 0 < N := NeZero.pos N
  constructor
  · apply DensityState.ext
    ext a b
    change (deutschCTCChannel V hN).apply (DensityState.maxMixed (Fin N)).mat a b =
      (DensityState.maxMixed (Fin N)).mat a b
    rw [deutschCTCChannel_apply_entry]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, Finset.sum_filter, Finset.sum_eq_single (ctcPrev hN a)]
      · rw [if_pos ((ctcStep_eq_nonwitness_iff V hN (hunsat a) (ctcPrev hN a)).mpr
          ⟨rfl, hunsat (ctcPrev hN a)⟩)]
        simp [DensityState.maxMixed]
      · intro j _ hne
        have hnot : ctcStep V hN j ≠ a := fun h =>
          hne ((ctcStep_eq_nonwitness_iff V hN (hunsat a) j).mp h).1
        rw [if_neg hnot]
      · intro hmem
        exact absurd (Finset.mem_univ (ctcPrev hN a)) hmem
    · rw [if_neg hab]
      simp [DensityState.maxMixed, Matrix.one_apply_ne hab]
  · intro ρ hfix
    have hdiag : ∀ a b : Fin N, a ≠ b → ρ.mat a b = 0 := by
      intro a b hab
      have hentry : (deutschCTCChannel V hN).apply ρ.mat a b = ρ.mat a b := by
        have hmat := congrArg DensityState.mat hfix
        exact congrFun (congrFun hmat a) b
      rw [← hentry, deutschCTCChannel_apply_entry, if_neg hab]
    have hstep : ∀ y : Fin N, ρ.mat y y = ρ.mat (ctcPrev hN y) (ctcPrev hN y) := by
      intro y
      have h := deutsch_fixed_point_nonwitness_step V hN hfix (hunsat y)
      simpa [hunsat (ctcPrev hN y)] using h
    have hiter : ∀ (k : Nat) (y : Fin N),
        ρ.mat y y = ρ.mat (Nat.iterate (ctcPrev hN) k y) (Nat.iterate (ctcPrev hN) k y) := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply, ← ih (ctcPrev hN y), ← hstep y]
    let z0 : Fin N := ⟨0, hN⟩
    have hconst : ∀ y : Fin N, ρ.mat y y = ρ.mat z0 z0 := by
      intro y
      rcases exists_ctcPrev_iterate_eq hN y z0 with ⟨k, hk⟩
      rw [hiter k y, hk]
    have htr : (N : ℂ) * ρ.mat z0 z0 = 1 := by
      have h1 : ∑ y : Fin N, ρ.mat y y = 1 := ρ.trace_one
      have h2 : ∑ y : Fin N, ρ.mat y y = (N : ℂ) * ρ.mat z0 z0 := by
        calc
          ∑ y : Fin N, ρ.mat y y = ∑ _y : Fin N, ρ.mat z0 z0 :=
            Finset.sum_congr rfl fun y _ => hconst y
          _ = (Fintype.card (Fin N) : ℂ) * ρ.mat z0 z0 := by simp
          _ = (N : ℂ) * ρ.mat z0 z0 := by rw [Fintype.card_fin]
      rw [← h2, h1]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hz0 : ρ.mat z0 z0 = ((1 / (N : ℝ) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hNne
      rw [htr]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      field_simp [hNne]
    apply DensityState.ext
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [hconst a, hz0]
      simp [DensityState.maxMixed]
    · rw [hdiag a b hab]
      simp [DensityState.maxMixed, Matrix.one_apply_ne hab]

/-- **Exact Single-Call SAT Decision via Deutschian CTC (`deutsch_ctc_decides_sat_exactly`):**
Measuring ANY Deutsch fixed point `ρ` of `deutschCTCChannel V` in the computational basis
yields a valid SAT witness with exact probability `1` whenever `V` is satisfiable, and
with exact probability `0` (on the unique uniform fixed point) whenever `V` is unsatisfiable. -/
theorem deutsch_ctc_decides_sat_exactly {N : Nat} [NeZero N]
    (V : Fin N → Bool) {ρ : DensityState (Fin N)}
    (hfix : IsDeutschFixedPoint V (NeZero.pos N) ρ) :
    ((∃ x : Fin N, V x = true) → witnessMeasureProb V ρ = 1) ∧
    ((∀ x : Fin N, V x = false) →
      ρ = DensityState.maxMixed (Fin N) ∧ witnessMeasureProb V ρ = 0) := by
  constructor
  · intro hsat
    exact (deutsch_ctc_sat_every_fixed_point_supported_on_witnesses V (NeZero.pos N) hsat hfix).2.2
  · intro hunsat
    refine ⟨(deutsch_ctc_unsat_unique_uniform_fixed_point V hunsat).2 ρ hfix, ?_⟩
    unfold witnessMeasureProb
    have hempty : Finset.univ.filter (fun y : Fin N => V y = true) = ∅ := by
      ext y
      simp [hunsat y]
    rw [hempty, Finset.sum_empty]

/-- Exact trace distance between a computational basis pure state `|x⟩⟨x|` and `I / N`. -/
theorem traceDist_basisPure_maxMixed {N : Nat} [NeZero N] (x : Fin N) :
    traceDist (basisPureState x) (DensityState.maxMixed (Fin N)) = 1 - 1 / (N : ℝ) := by
  have hN : 0 < N := NeZero.pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) / (N : ℝ) ≤ 1 := by
    exact div_le_one_of_le₀ (by exact_mod_cast hN) (le_of_lt hNpos)
  let e : Fin N → ℝ := fun y => (if y = x then 1 else 0) - 1 / (N : ℝ)
  let w : SpectralWitness ((basisPureState x).mat - (DensityState.maxMixed (Fin N)).mat) :=
    { U := 1
      unitary := isUnitary_one
      eigs := e
      decomp := by
        rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
        ext a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.sub_apply, basisPureState_mat_apply, and_self, DensityState.maxMixed,
            Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            Matrix.diagonal_apply_eq, Fintype.card_fin, e]
          split_ifs <;> simp
        · have hne : ¬ (a = x ∧ b = x) := fun h => hab (h.1.trans h.2.symm)
          simp [basisPureState_mat_apply, hne, DensityState.maxMixed, Matrix.one_apply_ne hab,
            Matrix.diagonal_apply_ne _ hab] }
  rw [traceDist, spectral_traceNormSplit w]
  have hsum : ∑ y : Fin N, |e y| = 2 * (1 - 1 / (N : ℝ)) := by
    have hsplit : ∑ y : Fin N, |e y| =
        |e x| + ∑ y ∈ Finset.univ.erase x, |e y| :=
      (Finset.add_sum_erase Finset.univ (fun y : Fin N => |e y|) (Finset.mem_univ x)).symm
    rw [hsplit]
    have hex : |e x| = 1 - 1 / (N : ℝ) := by
      dsimp only [e]
      rw [if_pos rfl, abs_of_nonneg (sub_nonneg.mpr h1N)]
    have herase : ∑ y ∈ Finset.univ.erase x, |e y| = ((N - 1 : Nat) : ℝ) * (1 / (N : ℝ)) := by
      calc
        ∑ y ∈ Finset.univ.erase x, |e y|
            = ∑ _y ∈ Finset.univ.erase x, (1 / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hne : y ≠ x := (Finset.mem_erase.mp hy).1
          dsimp only [e]
          rw [if_neg hne, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        _ = ((Finset.univ.erase x).card : ℝ) * (1 / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((N - 1 : Nat) : ℝ) * (1 / (N : ℝ)) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
    rw [hex, herase, Nat.cast_sub hN, Nat.cast_one]
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp [hNne]
    ring
  rw [hsum]
  ring

/-- **CTC Fixed-Point Separation Violates the Linear CPTP Exponential Wall
(`deutsch_ctc_unique_witness_violates_cptp_wall`):**
On `Fin (2 ^ n)` with `n ≥ 2`, if `V` has unique witness `x` (`satCount V = 1`, `V x = true`),
then the unique Deutsch fixed point of `V` is `|x⟩⟨x|`, the unique Deutsch fixed point of UNSAT
is `I / 2 ^ n`, their trace distance is `1 - 1 / 2 ^ n > 1 / 2 ^ n`, and NO linear CPTP
channel `Φ : KrausChannel ι (Fin 2) (Fin (2 ^ n))` can map `(flagState 0, satFlagState V)`
to `(DensityState.maxMixed (Fin (2 ^ n)), |x⟩⟨x|)`. -/
theorem deutsch_ctc_unique_witness_violates_cptp_wall {ι : Type*} [Fintype ι]
    {n : Nat} (hn : 2 ≤ n) (V : Fin (2 ^ n) → Bool) {x : Fin (2 ^ n)}
    (hx : V x = true) (huniq : satCount V = 1)
    (Φ : KrausChannel ι (Fin 2) (Fin (2 ^ n))) :
    (∀ ρ : DensityState (Fin (2 ^ n)),
      IsDeutschFixedPoint V (NeZero.pos (2 ^ n)) ρ → ρ = basisPureState x) ∧
    ¬ (Φ.applyDensity (flagState 0 le_rfl zero_le_one) = DensityState.maxMixed (Fin (2 ^ n)) ∧
       Φ.applyDensity (satFlagState V) = basisPureState x) := by
  have hsole : ∀ y : Fin (2 ^ n), y ≠ x → V y = false := by
    intro y hyx
    by_contra hnotf
    have hytrue : V y = true := Bool.eq_true_of_not_eq_false hnotf
    have hsub : ({x, y} : Finset (Fin (2 ^ n))) ⊆
        Finset.univ.filter (fun z : Fin (2 ^ n) => V z = true) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp [hx]
      · simp [hytrue]
    have hcard2 : 2 ≤ satCount V := by
      have hpair : ({x, y} : Finset (Fin (2 ^ n))).card = 2 :=
        Finset.card_pair (Ne.symm hyx)
      calc
        2 = ({x, y} : Finset (Fin (2 ^ n))).card := hpair.symm
        _ ≤ satCount V := Finset.card_le_card hsub
    omega
  constructor
  · intro ρ hfix
    have hall := deutsch_ctc_sat_every_fixed_point_supported_on_witnesses V (NeZero.pos (2 ^ n))
      ⟨x, hx⟩ hfix
    have hdiag : ∀ a b : Fin (2 ^ n), a ≠ b → ρ.mat a b = 0 := hall.1
    have hother : ∀ y : Fin (2 ^ n), y ≠ x → ρ.mat y y = 0 := fun y hy => hall.2.1 y (hsole y hy)
    have hxx : ρ.mat x x = 1 := by
      have htr : ∑ y : Fin (2 ^ n), ρ.mat y y = 1 := ρ.trace_one
      rw [Finset.sum_eq_single x] at htr
      · exact htr
      · intro y _ hyx
        exact hother y hyx
      · intro hmem
        exact absurd (Finset.mem_univ x) hmem
    apply DensityState.ext
    ext a b
    rw [basisPureState_mat_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hax : a = x
      · subst hax
        simp [hxx]
      · simp [hax, hother a hax]
    · have hne : ¬ (a = x ∧ b = x) := fun h => hab (h.1.trans h.2.symm)
      rw [if_neg hne, hdiag a b hab]
  · rintro ⟨h0, h1⟩
    have hwall := (linear_cptp_sat_single_witness_exponential_wall V huniq Φ).2
    rw [h0, h1, traceDist_symm, traceDist_basisPure_maxMixed x] at hwall
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h2 : (2 : ℝ) ^ (2 : Nat) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
      norm_num at h2
      exact h2
    have hinv : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hpow
    have hcast : ((2 ^ n : Nat) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    rw [hcast] at hwall
    linarith

/-! ## Section 3: Physical Post-Selection (`PostBQP` — Aaronson 2005) -/

/-- Exact Bayesian post-selection probability on a tilted acceptance event firing with
probability `1 - δ` on SAT (`p`) and `δ` on UNSAT (`1 - p`). -/
noncomputable def postSelectProb (p δ : ℝ) : ℝ :=
  (p * (1 - δ)) / (p * (1 - δ) + (1 - p) * δ)

/-- **Non-Vanishing Post-Selection Probability (`postSelect_denom_pos`):**
For every `p ∈ [0, 1]` and `δ ∈ (0, 1)`, the conditioning event occurs with strictly positive
probability. -/
theorem postSelect_denom_pos {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < p * (1 - δ) + (1 - p) * δ := by
  rcases eq_or_lt_of_le hp0 with rfl | hppos
  · linarith
  · have h1 : 0 < p * (1 - δ) := mul_pos hppos (sub_pos.mpr hδ1)
    have h2 : 0 ≤ (1 - p) * δ := mul_nonneg (sub_nonneg.mpr hp1) (le_of_lt hδ0)
    linarith

/-- Conditioning on a tilted trigger preserves exact zero SAT probability on UNSAT inputs. -/
theorem postSelect_unsat_zero (δ : ℝ) : postSelectProb 0 δ = 0 := by
  simp [postSelectProb]

theorem postSelect_nonneg {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 ≤ postSelectProb p δ := by
  unfold postSelectProb
  have hden := postSelect_denom_pos hp0 hp1 hδ0 hδ1
  exact div_nonneg (mul_nonneg hp0 (sub_nonneg.mpr (le_of_lt hδ1))) (le_of_lt hden)

theorem postSelect_le_one {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : postSelectProb p δ ≤ 1 := by
  unfold postSelectProb
  have hden := postSelect_denom_pos hp0 hp1 hδ0 hδ1
  rw [div_le_one hden]
  have hnonneg : 0 ≤ (1 - p) * δ := mul_nonneg (sub_nonneg.mpr hp1) (le_of_lt hδ0)
  linarith

/-- **Single-Call `PostBQP` Constant-Gap Amplification (`postSelect_sat_constant_gap`):**
With `δ = 1 / (4 * 2 ^ n)` (constructible in `O(n)` gates), any SAT signal `p ∈ [1 / 2 ^ n, 1]`
is amplified in one verifier call into `[3 / 5, 1]`, while UNSAT (`p = 0`) stays at `0`. -/
theorem postSelect_sat_constant_gap (n : Nat) {p : ℝ}
    (hp_lo : 1 / (2 : ℝ) ^ n ≤ p) (hp_hi : p ≤ 1) :
    (3 / 5 : ℝ) ≤ postSelectProb p (1 / (4 * (2 : ℝ) ^ n)) ∧
    postSelectProb p (1 / (4 * (2 : ℝ) ^ n)) ≤ 1 := by
  let δ : ℝ := 1 / (4 * (2 : ℝ) ^ n)
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hδ0 : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]
    have h4 : (4 : ℝ) ≤ 4 * (2 : ℝ) ^ n := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hδ1 : δ < 1 := by linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hp_lo
  have hden : 0 < p * (1 - δ) + (1 - p) * δ := postSelect_denom_pos hp0 hp_hi hδ0 hδ1
  refine ⟨?_, postSelect_le_one hp0 hp_hi hδ0 hδ1⟩
  change (3 / 5 : ℝ) ≤ (p * (1 - δ)) / (p * (1 - δ) + (1 - p) * δ)
  rw [le_div_iff₀ hden]
  have h1mδ : (3 / 4 : ℝ) ≤ 1 - δ := by linarith
  have hterm1 : (3 / 4 : ℝ) * (1 / (2 : ℝ) ^ n) ≤ p * (1 - δ) := by
    calc
      (3 / 4 : ℝ) * (1 / (2 : ℝ) ^ n)
          = (1 / (2 : ℝ) ^ n) * (3 / 4 : ℝ) := by ring
      _ ≤ p * (1 - δ) := mul_le_mul hp_lo h1mδ (by norm_num) hp0
  have hterm2 : (1 - p) * δ ≤ 1 / (4 * (2 : ℝ) ^ n) := by
    have h1mp : 1 - p ≤ 1 := by linarith
    calc
      (1 - p) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right h1mp (le_of_lt hδ0)
      _ = 1 / (4 * (2 : ℝ) ^ n) := by simp [δ]
  have hrel : (1 : ℝ) / (4 * (2 : ℝ) ^ n) = (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ n) := by
    field_simp [ne_of_gt hpow_pos]
  rw [hrel] at hterm2
  linarith

/-- **`PostBQP` Violates Linear CPTP DPI (`postSelect_violates_cptp_dpi`):**
For every `n ≥ 1`, no linear CPTP Kraus channel can implement the `δ = 1 / (4 * 2 ^ n)`
post-selection map on `{flagState 0, flagState (1 / 2 ^ n)}`. -/
theorem postSelect_violates_cptp_dpi {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2)) (n : Nat) (hn : 1 ≤ n) :
    ¬ (Φ.applyDensity (flagState 0 le_rfl zero_le_one) = flagState 0 le_rfl zero_le_one ∧
       Φ.applyDensity (flagState (1 / (2 : ℝ) ^ n) (inv_two_pow_nonneg n) (inv_two_pow_le_one n)) =
         flagState (postSelectProb (1 / (2 : ℝ) ^ n) (1 / (4 * (2 : ℝ) ^ n)))
           (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 5)
             (postSelect_sat_constant_gap n le_rfl (inv_two_pow_le_one n)).1)
           (postSelect_sat_constant_gap n le_rfl (inv_two_pow_le_one n)).2) := by
  rintro ⟨h0, h1⟩
  have hdpi := linear_cptp_cannot_amplify_sat_signal Φ (1 / (2 : ℝ) ^ n) (inv_two_pow_nonneg n)
    (inv_two_pow_le_one n)
  rw [h0, h1, traceDist_flagState_zero] at hdpi
  have hgap := (postSelect_sat_constant_gap n le_rfl (inv_two_pow_le_one n)).1
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hinv : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow
  linarith

/-! ## Section 4: Abrams–Lloyd Nonlinear Quantum State Amplification -/

/-- Smooth Abrams–Lloyd nonlinear probability amplification step `p ↦ (2 * p) / (1 + p)`. -/
noncomputable def nonlinearAmp (p : ℝ) : ℝ :=
  (2 * p) / (1 + p)

theorem nonlinearAmp_zero : nonlinearAmp 0 = 0 := by
  norm_num [nonlinearAmp]

theorem nonlinearAmp_one : nonlinearAmp 1 = 1 := by
  norm_num [nonlinearAmp]

/-- `nonlinearAmp` preserves `[0, 1]`. -/
theorem nonlinearAmp_mem_unit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ nonlinearAmp p ∧ nonlinearAmp p ≤ 1 := by
  unfold nonlinearAmp
  have hden : 0 < 1 + p := by linarith
  refine ⟨div_nonneg (by linarith) (le_of_lt hden), ?_⟩
  rw [div_le_one hden]
  linarith

theorem nonlinearAmp_iterate_zero (k : Nat) : Nat.iterate nonlinearAmp k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nonlinearAmp_zero]

theorem nonlinearAmp_iterate_mem_unit (k : Nat) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ Nat.iterate nonlinearAmp k p ∧ Nat.iterate nonlinearAmp k p ≤ 1 := by
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact nonlinearAmp_mem_unit ih.1 ih.2

/-- **Exact Closed-Form Nonlinear Iterate (`nonlinearAmp_iterate_eq`):**
For every `k : Nat` and `0 ≤ p`,
`nonlinearAmp^[k] p = (2 ^ k * p) / (1 + (2 ^ k - 1) * p)`. -/
theorem nonlinearAmp_iterate_eq (k : Nat) {p : ℝ} (hp : 0 ≤ p) :
    Nat.iterate nonlinearAmp k p =
      ((2 : ℝ) ^ k * p) / (1 + ((2 : ℝ) ^ k - 1) * p) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold nonlinearAmp
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hd1 : 0 < 1 + ((2 : ℝ) ^ k - 1) * p := by
      have hmul : 0 ≤ ((2 : ℝ) ^ k - 1) * p := mul_nonneg (sub_nonneg.mpr hpow_ge) hp
      linarith
    have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [pow_succ']
    have hd1_ne : 1 + ((2 : ℝ) ^ k - 1) * p ≠ 0 := ne_of_gt hd1
    have h1plus : 1 + ((2 : ℝ) ^ k * p) / (1 + ((2 : ℝ) ^ k - 1) * p) =
        (1 + ((2 : ℝ) ^ (k + 1) - 1) * p) / (1 + ((2 : ℝ) ^ k - 1) * p) := by
      rw [eq_div_iff hd1_ne, add_mul, one_mul, div_mul_cancel₀ _ hd1_ne, hpow_succ]
      ring
    rw [h1plus, mul_div_assoc', div_div_div_cancel_right₀ hd1_ne, hpow_succ, mul_assoc]

/-- **Linear-Step Abrams–Lloyd SAT Amplification (`nonlinearAmp_amplifies_sat_in_linear_steps`):**
For every `n : Nat` and `p ∈ [1 / 2 ^ n, 1]`, `n + 1` nonlinear iterations fix `0` while
amplifying `p` into `[2 / 3, 1]`. -/
theorem nonlinearAmp_amplifies_sat_in_linear_steps (n : Nat) {p : ℝ}
    (hp_lo : 1 / (2 : ℝ) ^ n ≤ p) (hp_hi : p ≤ 1) :
    Nat.iterate nonlinearAmp (n + 1) 0 = 0 ∧
    (2 / 3 : ℝ) ≤ Nat.iterate nonlinearAmp (n + 1) p ∧
    Nat.iterate nonlinearAmp (n + 1) p ≤ 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hp0 : 0 ≤ p := le_trans (by positivity) hp_lo
  refine ⟨nonlinearAmp_iterate_zero (n + 1), ?_,
    (nonlinearAmp_iterate_mem_unit (n + 1) hp0 hp_hi).2⟩
  rw [nonlinearAmp_iterate_eq (n + 1) hp0]
  have hpow_succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
  have hden : 0 < 1 + ((2 : ℝ) ^ (n + 1) - 1) * p := by
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hmul : 0 ≤ ((2 : ℝ) ^ (n + 1) - 1) * p := mul_nonneg (sub_nonneg.mpr hge) hp0
    linarith
  rw [le_div_iff₀ hden]
  have hxp : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * p := by
    rw [hpow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * p := by
      have hm := mul_le_mul_of_nonneg_left hp_lo (le_of_lt hpow_pos)
      have hcancel : (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n) = 1 := by
        field_simp [ne_of_gt hpow_pos]
      linarith
    linarith
  linarith

/-- **Abrams–Lloyd Nonlinear Evolution Violates Base-Norm CPTP DPI (`nonlinearAmp_violates_cptp_dpi`):**
For every `n ≥ 1` (in particular every `n ≥ 2`), NO linear CPTP Kraus channel `Φ` can realize
`nonlinearAmp^[n + 1]` on `{flagState 0, flagState (1 / 2 ^ n)}` — directly contrasting
`nonlinearAmp_amplifies_sat_in_linear_steps` against `linear_cptp_cannot_amplify_sat_signal`. -/
theorem nonlinearAmp_violates_cptp_dpi {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2)) (n : Nat) (hn : 1 ≤ n) :
    ¬ (Φ.applyDensity (flagState 0 le_rfl zero_le_one) = flagState 0 le_rfl zero_le_one ∧
       Φ.applyDensity (flagState (1 / (2 : ℝ) ^ n) (inv_two_pow_nonneg n) (inv_two_pow_le_one n)) =
         flagState (Nat.iterate nonlinearAmp (n + 1) (1 / (2 : ℝ) ^ n))
           (nonlinearAmp_iterate_mem_unit (n + 1) (inv_two_pow_nonneg n) (inv_two_pow_le_one n)).1
           (nonlinearAmp_iterate_mem_unit (n + 1) (inv_two_pow_nonneg n) (inv_two_pow_le_one n)).2) := by
  rintro ⟨h0, h1⟩
  have hdpi := linear_cptp_cannot_amplify_sat_signal Φ (1 / (2 : ℝ) ^ n)
    (inv_two_pow_nonneg n) (inv_two_pow_le_one n)
  rw [h0, h1, traceDist_flagState_zero] at hdpi
  have hamp := (nonlinearAmp_amplifies_sat_in_linear_steps n le_rfl (inv_two_pow_le_one n)).2.1
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hinv : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  linarith

end ComputationalArrow
