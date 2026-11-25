/-
AI-written surgical formal bridge (Hardcore Empirical Closed Loop, 25 November 2026).

Connects four concrete failure mechanisms surfaced by Retrospective Bridges 1-3 and Prospective
SQLite WAL Batch 1 directly into Becoming's zero-axiom core (`PremiseRecognition`, `SeamLoop`,
`HandoffOptionEntry`) with empty axiom reports (`#print axioms` empty for every declaration).
-/

import Becoming.PremiseRecognition
import Becoming.SeamLoop
import Becoming.HandoffOptionEntry

namespace EmpiricalLoopCracks

open Becoming
open Becoming.PremiseRecognition
open Becoming.SeamLoop

/-! ## 1. Actuation-Latency Crossing vs. Headroom Reservation (SQLite WAL v1 -> v2) -/

/-- If a budget breach occurs at or before `t_al + delta_act`, intervention with actuation delay
`delta_act` cannot complete strictly before the breach (`late_actuation = True`). -/
theorem actuation_latency_late_if_breach_within_delay
    (t_al delta_act t_br : Nat)
    (h_breach : t_br ≤ t_al + delta_act) :
    ¬ (t_al + delta_act < t_br) :=
  Nat.not_lt_of_ge h_breach

/-- Constructive headroom-reservation sufficiency: reserving `(delta_act + 1) * max_rate`
of budget when triggering at `t_al` forces actuation to finish strictly before `t_br` whenever
breaching within the latency window would require exceeding the reserve. -/
theorem headroom_reservation_guarantees_timely_actuation
    (wal_now wal_budget max_rate t_al delta_act t_br : Nat)
    (h_reserve : wal_now + (delta_act + 1) * max_rate ≤ wal_budget)
    (h_traj : t_br ≤ t_al + delta_act → wal_budget < wal_now + (delta_act + 1) * max_rate) :
    t_al + delta_act < t_br := by
  match Nat.lt_or_ge (t_al + delta_act) t_br with
  | Or.inl h_lt => exact h_lt
  | Or.inr h_ge => exact False.elim (Nat.not_lt_of_ge h_reserve (h_traj h_ge))

/-- Concrete timing witness matching Batch 1 seed 1021 (`delta_act = 3`, breach horizon `33`):
triggering only at `t_al = 30` fails strict pre-breach timeliness, whereas headroom reservation at
`t_al = 29` achieves `29 + 3 < 33`. -/
theorem wal_v1_vs_v2_latency_witness :
    ¬ (30 + 3 < 33) ∧ 29 + 3 < 33 :=
  And.intro (actuation_latency_late_if_breach_within_delay 30 3 33 (Nat.le_refl 33)) (Nat.lt_succ_self 32)

/-! ## 2. Fiber-Split Indistinguishability Refutes Factorizing Certificates (Bridge 1) -/

/-- Direct specialization of `Becoming.SeamLoop.agree_refutes_factorizing_cert`: whenever two
traces `u₁, u₂` share identical coarse observables `chiMap u₁ = chiMap u₂` while diverging on
downstream predicate `K`, no monitor factoring through `chiMap` can be both sound and complete. -/
theorem fiber_witness_refutes_factorizing_cert
    {U V : Type} {chiMap : U → V} {K : U → Prop} {u₁ u₂ : U}
    (h_obs : chiMap u₁ = chiMap u₂) (h₁ : K u₁) (h₂ : ¬ K u₂) (Kq : V → Prop) :
    ¬ ((∀ u, K u → Kq (chiMap u)) ∧ (∀ u, Kq (chiMap u) → K u)) :=
  (agree_refutes_factorizing_cert (Agree := fun x y => chiMap x = chiMap y)
    h_obs h₁ h₂ (fun u => Kq (chiMap u))
    (fun _ _ h hq => by dsimp only at h hq ⊢; rw [← h]; exact hq)).2.2

/-! ## 3. Multi-Step L1 Compounding vs. One-Step Envelope (Bridge 3 LA4) -/

/-- Triangle inequality for `Becoming.PremiseRecognition.distNat`. -/
theorem distNat_tri (a b c : Nat) : distNat a c ≤ distNat a b + distNat b c := by
  apply (distNat_le_iff a c (distNat a b + distNat b c)).mpr
  refine And.intro ?_ ?_
  · have h1 : a ≤ b + distNat a b := le_add_distNat_left a b
    have h2 : b ≤ c + distNat b c := le_add_distNat_left b c
    have h3 : b + distNat a b ≤ (c + distNat b c) + distNat a b := Nat.add_le_add_right h2 (distNat a b)
    have h4 : (c + distNat b c) + distNat a b = c + (distNat a b + distNat b c) := by
      rw [Nat.add_assoc, Nat.add_comm (distNat b c) (distNat a b)]
    rw [← h4]
    exact Nat.le_trans h1 h3
  · have h1 : c ≤ b + distNat b c := le_add_distNat_right b c
    have h2 : b ≤ a + distNat a b := le_add_distNat_right a b
    have h3 : b + distNat b c ≤ (a + distNat a b) + distNat b c := Nat.add_le_add_right h2 (distNat b c)
    have h4 : (a + distNat a b) + distNat b c = a + (distNat a b + distNat b c) := Nat.add_assoc a _ _
    rw [← h4]
    exact Nat.le_trans h1 h3

/-- Inductive sum of non-negative per-step shifts over horizon `n`. -/
def cumulativeShift (steps : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumulativeShift steps n + steps n

/-- Cumulative step variation bounds endpoint displacement over any horizon `n`. -/
theorem trajectory_distNat_le_cumulative (traj : Nat → Nat) :
    ∀ n : Nat,
      distNat (traj n) (traj 0) ≤ cumulativeShift (fun t => distNat (traj (t + 1)) (traj t)) n
  | 0 => (distNat_le_iff (traj 0) (traj 0) 0).mpr (And.intro (Nat.le_refl _) (Nat.le_refl _))
  | n + 1 => by
    have ih := trajectory_distNat_le_cumulative traj n
    have h_tri : distNat (traj (n + 1)) (traj 0) ≤
        distNat (traj (n + 1)) (traj n) + distNat (traj n) (traj 0) :=
      distNat_tri (traj (n + 1)) (traj n) (traj 0)
    have h_step : distNat (traj (n + 1)) (traj n) + distNat (traj n) (traj 0) ≤
        cumulativeShift (fun t => distNat (traj (t + 1)) (traj t)) n + distNat (traj (n + 1)) (traj n) := by
      have h_add := Nat.add_le_add_right ih (distNat (traj (n + 1)) (traj n))
      rw [Nat.add_comm] at h_add
      exact h_add
    exact Nat.le_trans h_tri h_step

/-- Uniform per-step bound `eps` compounds linearly (`≤ n * eps`) across `n` steps. -/
theorem cumulativeShift_le_mul (steps : Nat → Nat) (eps : Nat) (h_step : ∀ t, steps t ≤ eps) :
    ∀ n : Nat, cumulativeShift steps n ≤ n * eps
  | 0 => by
    change 0 ≤ 0 * eps
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | n + 1 => by
    have ih := cumulativeShift_le_mul steps eps h_step n
    have h_add := Nat.add_le_add ih (h_step n)
    rw [← Nat.succ_mul] at h_add
    exact h_add

/-- Multi-step endpoint compounding bound: if every single checkpoint step moves by at most `eps`,
then the `n`-step endpoint shift is bounded by `n * eps` (not by `eps`). -/
theorem trajectory_end_shift_le_mul_step_bound
    (traj : Nat → Nat) (eps n : Nat)
    (h_step : ∀ t, distNat (traj (t + 1)) (traj t) ≤ eps) :
    distNat (traj n) (traj 0) ≤ n * eps :=
  Nat.le_trans (trajectory_distNat_le_cumulative traj n)
    (cumulativeShift_le_mul (fun t => distNat (traj (t + 1)) (traj t)) eps h_step n)

/-- Witness sequence drifting linearly at rate `eps` per checkpoint. -/
def compoundingDriftWitness (eps t : Nat) : Nat := t * eps

/-- Sharpness: every single step of `compoundingDriftWitness eps` respects 1-step bound `eps`,
yet by horizon `2` cumulative endpoint drift (`2 * eps`) strictly exceeds `eps` whenever `0 < eps`. -/
theorem compounding_exceeds_one_step_envelope
    (eps : Nat) (h_pos : 0 < eps) (t : Nat) :
    distNat (compoundingDriftWitness eps (t + 1)) (compoundingDriftWitness eps t) ≤ eps ∧
      eps < distNat (compoundingDriftWitness eps 2) (compoundingDriftWitness eps 0) := by
  refine And.intro ?_ ?_
  · apply (distNat_le_iff (compoundingDriftWitness eps (t + 1)) (compoundingDriftWitness eps t) eps).mpr
    refine And.intro ?_ ?_
    · change (t + 1) * eps ≤ t * eps + eps
      rw [Nat.succ_mul]
      exact Nat.le_refl _
    · change t * eps ≤ (t + 1) * eps + eps
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · have h_zero : compoundingDriftWitness eps 0 = 0 := Nat.zero_mul eps
    have h_two : compoundingDriftWitness eps 2 = eps + eps := by
      change 2 * eps = eps + eps
      rw [Nat.succ_mul, Nat.one_mul]
    have h_ge : eps + eps ≤ distNat (compoundingDriftWitness eps 2) (compoundingDriftWitness eps 0) := by
      have hl := le_add_distNat_left (compoundingDriftWitness eps 2) (compoundingDriftWitness eps 0)
      conv at hl => lhs; rw [h_two]
      conv at hl => rhs; lhs; rw [h_zero]
      rw [Nat.zero_add] at hl
      exact hl
    have h_lt : eps < eps + eps := by
      conv => lhs; rw [← Nat.add_zero eps]
      exact Nat.add_lt_add_left h_pos eps
    exact Nat.lt_of_lt_of_le h_lt h_ge

/-! ## 4. Matched-Control Common-Mode Drift Conflation & Differencing (Bridge 3 LA4 v2) -/

/-- Constructive (0-axiom) left-cancellation for `≤` under addition on `Nat`. -/
theorem nat_le_of_add_le_add_left : ∀ k a b : Nat, k + a ≤ k + b → a ≤ b
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | k + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_le_of_add_le_add_left k a b (Nat.le_of_succ_le_succ h)

/-- Constructive (0-axiom) cancellation `(k + m) - k = m` on `Nat`. -/
theorem nat_add_sub_cancel_left : ∀ k m : Nat, (k + m) - k = m
  | 0, m => by rw [Nat.zero_add]; exact Nat.sub_zero m
  | k + 1, m => by
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact nat_add_sub_cancel_left k m

/-- Comparing a drifted shared-parameter arm (`base + drift + 0`) against its static initial
baseline `base` registers positive departure `drift > 0` even when true selection `effect = 0`. -/
theorem static_baseline_conflates_common_drift
    (base drift : Nat) (h_drift : 0 < drift) :
    distNat (base + drift + 0) base = drift ∧ 0 < distNat (base + drift + 0) base := by
  have h_le : distNat (base + drift + 0) base ≤ drift :=
    (distNat_le_iff (base + drift + 0) base drift).mpr
      (And.intro (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right base drift) (Nat.le_add_right _ _)))
  have h_ge : drift ≤ distNat (base + drift + 0) base := by
    have hl := le_add_distNat_left (base + drift + 0) base
    rw [Nat.add_zero] at hl
    exact nat_le_of_add_le_add_left base drift (distNat (base + drift + 0) base) hl
  have h_eq : distNat (base + drift + 0) base = drift := Nat.le_antisymm h_le h_ge
  refine And.intro h_eq ?_
  rw [h_eq]
  exact h_drift

/-- Paired control differencing `(base + drift + effect) - (base + drift)` cancels any
shared background drift `drift`, recovering the isolated selection excess `effect`. -/
theorem control_differencing_cancels_common_drift (base drift effect : Nat) :
    (base + drift + effect) - (base + drift) = effect :=
  nat_add_sub_cancel_left (base + drift) effect

/-- Concrete witness mirroring Bridge 3 LA4 (`base = 10`, common drift `= 24`, `effect = 0`):
static comparison reports drift `24 > 0`, while control differencing yields `0`. -/
theorem control_drift_vs_differencing_witness :
    distNat (10 + 24 + 0) 10 = 24 ∧ (10 + 24 + 0) - (10 + 24) = 0 :=
  And.intro (static_baseline_conflates_common_drift 10 24 (Nat.zero_lt_succ 23)).1
    (control_differencing_cancels_common_drift 10 24 0)

end EmpiricalLoopCracks
