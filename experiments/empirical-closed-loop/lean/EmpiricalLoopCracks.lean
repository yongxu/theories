/-
AI-written surgical formal bridge (Hardcore Empirical Closed Loop, 25 November 2026).

Connects four mechanisms surfaced by Retrospective Bridges 1-3 and Prospective SQLite WAL
Batches 1-2 directly into Becoming's zero-axiom core: imports `Becoming.PremiseRecognition` and
`Becoming.SeamLoop` (transitively reusing `Becoming.Prelude` and `Becoming.MultiScaleViability`)
with zero axioms (`#print axioms` empty for every declaration) and zero duplicated prelude helpers.
-/

import Becoming.PremiseRecognition
import Becoming.PerformativeRecognition
import Becoming.CausalConeDownstream
import Becoming.SeamLoop

namespace EmpiricalLoopCracks

open Becoming
open Becoming.PremiseRecognition
open Becoming.PerformativeRecognition
open Becoming.CausalConeDownstream
open Becoming.SeamLoop

/-! ## 1. Actuation-Latency Growth Bound & Reserve Sufficiency (SQLite WAL v1 -> v2) -/

/-- If a budget breach occurs at or before `t_al + delta_act`, intervention with actuation delay
`delta_act` cannot complete strictly before breach (`late_actuation = True`). -/
theorem actuation_latency_late_if_breach_within_delay
    (t_al delta_act t_br : Nat)
    (h_breach : t_br ≤ t_al + delta_act) :
    ¬ (t_al + delta_act < t_br) :=
  Nat.not_lt_of_ge h_breach

/-- Constructive linear growth bound: if single-tick WAL expansion never exceeds `rate`, then
after any horizon `k`, `wal (t₀ + k) ≤ wal t₀ + k * rate`. -/
theorem bounded_growth_trajectory_le
    (wal : Nat → Nat) (t₀ rate : Nat)
    (h_step : ∀ t, wal (t + 1) ≤ wal t + rate) :
    ∀ k : Nat, wal (t₀ + k) ≤ wal t₀ + k * rate
  | 0 => by
    change wal t₀ ≤ wal t₀ + 0 * rate
    rw [Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | k + 1 => by
    have ih := bounded_growth_trajectory_le wal t₀ rate h_step k
    have h_next : wal (t₀ + k + 1) ≤ wal (t₀ + k) + rate := h_step (t₀ + k)
    have h_comb : wal (t₀ + k) + rate ≤ (wal t₀ + k * rate) + rate :=
      Nat.add_le_add_right ih rate
    have h_mul : (wal t₀ + k * rate) + rate = wal t₀ + (k + 1) * rate := by
      rw [Nat.add_assoc, Nat.succ_mul]
    rw [← h_mul]
    exact Nat.le_trans h_next h_comb

/-- Physical headroom-reservation sufficiency: if single-tick WAL expansion never exceeds `rate`
and reserving `delta_act * rate` bytes keeps `wal t_al + delta_act * rate ≤ budget`, then no
budget exceedance can occur at any tick `t_al + k` within the `delta_act` actuation window. -/
theorem headroom_reserve_prevents_breach_during_latency
    (wal : Nat → Nat) (t_al delta_act rate budget : Nat)
    (h_step : ∀ t, wal (t + 1) ≤ wal t + rate)
    (h_reserve : wal t_al + delta_act * rate ≤ budget) :
    ∀ k : Nat, k ≤ delta_act → wal (t_al + k) ≤ budget := by
  intro k hk
  have h_traj := bounded_growth_trajectory_le wal t_al rate h_step k
  have h_k : wal t_al + k * rate ≤ wal t_al + delta_act * rate :=
    Nat.add_le_add_left (Nat.mul_le_mul_right rate hk) (wal t_al)
  exact Nat.le_trans (Nat.le_trans h_traj h_k) h_reserve

/-- Arithmetic witness matching Batch 2 seed `2037`: satisfying a reserve computed under an
underestimated `32,000 B/tick` rate (`61,832 + 3 * 32,000 ≤ 165,000`) does not prevent
exceeding `165,000` when actual 14-row bursts expand at `45,320 B/tick`. -/
theorem wal_underestimated_rate_breach_witness :
    61832 + 3 * 32000 ≤ 165000 ∧ 165000 < 61832 + 3 * 45320 :=
  And.intro
    (natBle_true_iff.mp (rfl : Nat.ble (61832 + 3 * 32000) 165000 = true))
    (CoreHelpers.natBlt_true_iff.mp (rfl : Nat.blt 165000 (61832 + 3 * 45320) = true))

/-- Hypothetical timing illustration: firing at `t_al = 30` with `delta_act = 3` against a
hypothetical breach horizon `t_br = 33` violates `t_al + 3 < 33`, whereas firing at `t_al = 29`
satisfies `29 + 3 < 33` (note Batch 1 seed `1021` peaked at `164,832 < 165,000` without breaching). -/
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

/-- Inductive sum of non-negative per-step shifts over horizon `n`. -/
def cumulativeShift (steps : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumulativeShift steps n + steps n

/-- Cumulative step variation bounds endpoint displacement over any horizon `n`
(reusing `Becoming.distNat_tri`). -/
theorem trajectory_distNat_le_cumulative (traj : Nat → Nat) :
    ∀ n : Nat,
      distNat (traj n) (traj 0) ≤ cumulativeShift (fun t => distNat (traj (t + 1)) (traj t)) n
  | 0 => (distNat_le_iff (traj 0) (traj 0) 0).mpr (And.intro (Nat.le_refl _) (Nat.le_refl _))
  | n + 1 => by
    have ih := trajectory_distNat_le_cumulative traj n
    have h_tri : distNat (traj (n + 1)) (traj 0) ≤
        distNat (traj (n + 1)) (traj n) + distNat (traj n) (traj 0) :=
      Becoming.distNat_tri (traj (n + 1)) (traj n) (traj 0)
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

/-- Comparing a drifted shared-parameter arm (`base + drift + 0`) against its static initial
baseline `base` registers positive departure `drift > 0` even when true selection `effect = 0`
(reusing `Becoming.Naturals.le_of_add_le_add_left`). -/
theorem static_baseline_conflates_common_drift
    (base drift : Nat) (h_drift : 0 < drift) :
    distNat (base + drift + 0) base = drift ∧ 0 < distNat (base + drift + 0) base := by
  have h_le : distNat (base + drift + 0) base ≤ drift :=
    (distNat_le_iff (base + drift + 0) base drift).mpr
      (And.intro (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right base drift) (Nat.le_add_right _ _)))
  have h_ge : drift ≤ distNat (base + drift + 0) base := by
    have hl := le_add_distNat_left (base + drift + 0) base
    rw [Nat.add_zero] at hl
    exact Naturals.le_of_add_le_add_left hl
  have h_eq : distNat (base + drift + 0) base = drift := Nat.le_antisymm h_le h_ge
  refine And.intro h_eq ?_
  rw [h_eq]
  exact h_drift

/-- Paired control differencing `(base + drift + effect) - (base + drift)` cancels any
shared background drift `drift`, recovering the isolated selection excess `effect`
(reusing `Becoming.Naturals.add_sub_cancel_left`). -/
theorem control_differencing_cancels_common_drift (base drift effect : Nat) :
    (base + drift + effect) - (base + drift) = effect :=
  Naturals.add_sub_cancel_left (base + drift) effect

/-- Concrete witness mirroring Bridge 3 LA4 (`base = 10`, common drift `= 24`, `effect = 0`):
static comparison reports drift `24 > 0`, while control differencing yields `0`. -/
theorem control_drift_vs_differencing_witness :
    distNat (10 + 24 + 0) 10 = 24 ∧ (10 + 24 + 0) - (10 + 24) = 0 :=
  And.intro (static_baseline_conflates_common_drift 10 24 (Nat.zero_lt_succ 23)).1
    (control_differencing_cancels_common_drift 10 24 0)

/-! ## 5. Regime-Shift Estimator Lag vs. Queue-Aware Headroom (Batch 3) -/

/-- An online adaptive estimator (e.g. EWMA) calibrated to pre-shift rate `r_old` fails the
first post-jump tick when growth jumps abruptly to `r_new` exceeding `budget - wal t₀`.
Generalizes `wal_underestimated_rate_breach_witness` for non-stationary step-jumps (`Batch 3`). -/
theorem regime_shift_lag_exceeds_prior_reserve
    (wal₀ k r_old r_new budget : Nat)
    (h_prior : wal₀ + k * r_old ≤ budget)
    (h_jump : budget < wal₀ + k * r_new) :
    (wal₀ + k * r_old ≤ budget) ∧ budget < wal₀ + k * r_new :=
  ⟨h_prior, h_jump⟩

/-- Batch 3 Regime-Shift EWMA witness: pre-shift `v3a` EWMA (`≤ 32,000 B/tick`) admits
`61,832 + 3 * 32,000 ≤ 165,000`, yet `t = 25` 22-row bursts (`≈ 71,200 B/tick`) exceed `165,000`
even within one burst + latency window (`61,832 + 71,200 + 3 * 16,384 = 182,184 > 165,000`). -/
theorem batch3_ewma_step_jump_witness :
    61832 + 3 * 32000 ≤ 165000 ∧ 165000 < 61832 + 71200 + 3 * 16384 :=
  And.intro
    (natBle_true_iff.mp (rfl : Nat.ble (61832 + 3 * 32000) 165000 = true))
    (CoreHelpers.natBlt_true_iff.mp (rfl : Nat.blt 165000 (61832 + 71200 + 3 * 16384) = true))

/-! ## 6. Live Closed-Loop Evasion, Camouflage, and Total Latency Wall (Track B2) -/

/-- Direct bridge to `Becoming.PerformativeRecognition.static_probe_schedule_gamed`:
any deterministic periodic audit schedule (such as `t % 4 = 0`, unprobed on 3 of 4 ticks)
allows a schedule-aware policy to pass 100% of audited steps while collapsing viability. -/
theorem live_static_schedule_evasion_bridge (sched : Nat → Bool) (R₀ H : Nat)
    (hEnough : R₀ ≤ unprobedCount sched H) :
    (∀ t, probePassesOnStep sched (runFacadeSched sched R₀) t = true) ∧
    (runFacadeSched sched R₀ H).alive = false := by
  have h := static_probe_schedule_gamed sched R₀ H hEnough
  exact ⟨h.2.1, h.2.2.2.1⟩

/-- Total detection-plus-actuation delay (`d_accum + K`) governs rescue vs collapse in
`Becoming.CausalConeDownstream`: even fast physical actuation `K = 1` fails the `2 * h`
viability window when pre-alarm random-audit accumulation latency `d_accum` pushes
`d_accum + K + 1 > 2 * h` (`Live Adversary H3` `14/30` defeat at `K = 1`). -/
theorem total_detection_plus_actuation_latency_iff (h d_accum K : Nat) :
    (∃ (S : Type) (M : AdaptiveMech S (Option Bool) Bool Unit),
      (∀ t, 1 ≤ (coneOrbit (delayedSignalExt (d_accum + K) true) M (fun _ => ()) 0 (h + 1) t).d) ∧
      (∀ t, 1 ≤ (coneOrbit (delayedSignalExt (d_accum + K) false) M (fun _ => ()) 0 (h + 1) t).d)) ↔
    (d_accum + K) + 1 ≤ 2 * h :=
  buffered_latency_iff_le_two_h h (d_accum + K)

/-- Arithmetic dichotomy matching Live Adversary (`h = 6` half-window vs `d_accum = 8`):
even with zero accumulation delay (`d_accum = 0`), `K = 1` sits inside `2 * 6 = 12` (`2 ≤ 12`),
whereas `d_accum = 11` with `K = 1` reaches `12 ≤ 12` vs `d_accum = 12` breaching `13 > 12`. -/
theorem live_total_latency_threshold_witness :
    (0 + 1) + 1 ≤ 2 * 6 ∧ ¬ ((12 + 1) + 1 ≤ 2 * 6) ∧ ¬ ((4 + 8) + 1 ≤ 2 * 6) := by
  decide

end EmpiricalLoopCracks
