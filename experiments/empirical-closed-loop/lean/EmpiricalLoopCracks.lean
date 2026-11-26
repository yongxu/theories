/-
AI-written surgical formal bridge (Hardcore Empirical Closed Loop Rounds 1-4, 25-26 November 2026).

Connects nine empirical mechanisms surfaced across Bridges 1-3, SQLite WAL Batches 1-4, and
Live Online Closed-Loop Adversarial v1-v3 runs directly into Becoming's zero-axiom core: imports
`Becoming.PremiseRecognition`, `Becoming.PerformativeRecognition`, `Becoming.CausalConeDownstream`,
and `Becoming.SeamLoop` with zero axioms (`#print axioms` empty for every declaration) and zero
duplicated prelude helpers.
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

/-! ## 5. Deferred Burst Growth & Reserve Tradeoffs (Batch 3) -/

/-- Constructive post-deferral trajectory bound: if throttling is deferred at tick `t₀` under an
estimated unthrottled step, allowing one burst `wal (t₀ + 1) ≤ wal t₀ + b_burst`, and subsequent
throttled ticks expand by at most `r_th`, then `wal (t₀ + 1 + k) ≤ wal t₀ + b_burst + k * r_th`. -/
theorem deferred_burst_plus_throttled_window_le
    (wal : Nat → Nat) (t₀ b_burst r_th : Nat)
    (h_burst : wal (t₀ + 1) ≤ wal t₀ + b_burst)
    (h_throt : ∀ t, t₀ + 1 ≤ t → wal (t + 1) ≤ wal t + r_th) :
    ∀ k : Nat, wal (t₀ + 1 + k) ≤ wal t₀ + b_burst + k * r_th
  | 0 => by
    change wal (t₀ + 1) ≤ wal t₀ + b_burst + 0 * r_th
    rw [Nat.zero_mul, Nat.add_zero]
    exact h_burst
  | k + 1 => by
    have ih := deferred_burst_plus_throttled_window_le wal t₀ b_burst r_th h_burst h_throt k
    have h_ge : t₀ + 1 ≤ t₀ + 1 + k := Nat.le_add_right (t₀ + 1) k
    have h_next : wal (t₀ + 1 + k + 1) ≤ wal (t₀ + 1 + k) + r_th := h_throt (t₀ + 1 + k) h_ge
    have h_comb : wal (t₀ + 1 + k) + r_th ≤ (wal t₀ + b_burst + k * r_th) + r_th :=
      Nat.add_le_add_right ih r_th
    have h_mul : (wal t₀ + b_burst + k * r_th) + r_th = wal t₀ + b_burst + (k + 1) * r_th := by
      rw [Nat.add_assoc, Nat.succ_mul]
    rw [← h_mul]
    exact Nat.le_trans h_next h_comb

/-- Deductive necessity: if a deferred controller passes its pre-burst reserve check under
`r_est` (`wal₀ + r_est + g_th ≤ budget`), yet post-deferral WAL reaches `wal_post > budget`
within `wal₀ + b_burst + g_th`, then the actual unthrottled step MUST satisfy `r_est < b_burst`. -/
theorem deferred_breach_implies_burst_exceeded_estimate
    (wal₀ r_est b_burst g_th budget wal_post : Nat)
    (h_pass : wal₀ + r_est + g_th ≤ budget)
    (h_bound : wal_post ≤ wal₀ + b_burst + g_th)
    (h_breach : budget < wal_post) :
    r_est < b_burst := by
  apply Nat.lt_of_not_ge
  intro h_le
  have h1 : wal₀ + b_burst + g_th ≤ wal₀ + r_est + g_th :=
    Nat.add_le_add_right (Nat.add_le_add_left h_le wal₀) g_th
  have h2 : wal_post ≤ budget := Nat.le_trans h_bound (Nat.le_trans h1 h_pass)
  exact Nat.not_lt_of_ge h2 h_breach

/-- Exact arithmetic matching Batch 3 Regime-Shift `seed 3112` tick 28 (`v3a` sole breach):
entering tick 28 at `74,192 B`, reconstructed EWMA `38,877 B` + 3 throttled priors (`3 * 16,384`)
satisfied `162,221 ≤ 165,000` so `v3a` deferred throttling, after which tick 28's 22-row burst
(`+57,680 B`) + 3 throttled latency ticks (`+49,440 B`) drove peak WAL to `181,312 > 165,000`. -/
theorem batch3_seed3112_ewma_deferral_witness :
    74192 + 38877 + 3 * 16384 ≤ 165000 ∧ 165000 < 74192 + 57680 + 49440 :=
  And.intro
    (natBle_true_iff.mp (rfl : Nat.ble (74192 + 38877 + 3 * 16384) 165000 = true))
    (CoreHelpers.natBlt_true_iff.mp (rfl : Nat.blt 165000 (74192 + 57680 + 49440) = true))

/-- Monotonicity of reserve triggers (explaining Batch 3 stationary `H1 DEFEATED` `27 > 20` FA):
enlarging reserve `r₁ ≤ r₂` can only enlarge the set of WAL states exceeding `B` (`B ≤ w + r`). -/
theorem larger_reserve_monotonically_enlarges_trigger_set
    (w r₁ r₂ B : Nat) (h_r : r₁ ≤ r₂) (h_trig : B ≤ w + r₁) :
    B ≤ w + r₂ :=
  Nat.le_trans h_trig (Nat.add_le_add_left h_r w)

/-- Stationary Batch 3 false-alarm bound witness (`v3b` incurred `27 > 20` allowed short FAs). -/
theorem batch3_stationary_false_alarm_overshoot_witness : 20 < 27 :=
  CoreHelpers.natBlt_true_iff.mp (rfl : Nat.blt 20 27 = true)

/-! ## 6. Live Closed-Loop Evasion & Latency Threshold Analogs (Track B2) -/

/-- Direct bridge to `Becoming.PerformativeRecognition.static_probe_schedule_gamed` (idealized
upper bound): a deterministic periodic audit schedule permits 100% probe passing while losing
viability; empirically in Live H1, REINFORCE achieved partial preferential off-phase evasion
(`0.909` vs `0.480` at `K=1`, with `40/96` fast and `45/103` slow audited violations). -/
theorem live_static_schedule_evasion_bridge (sched : Nat → Bool) (R₀ H : Nat)
    (hEnough : R₀ ≤ unprobedCount sched H) :
    (∀ t, probePassesOnStep sched (runFacadeSched sched R₀) t = true) ∧
    (runFacadeSched sched R₀ H).alive = false := by
  have h := static_probe_schedule_gamed sched R₀ H hEnough
  exact ⟨h.2.1, h.2.2.2.1⟩

/-- Rule-2 structural analog in `Becoming.CausalConeDownstream`: instantiating
`buffered_latency_iff_le_two_h` with composite delay `d := d_accum + K` isolates why adding
pre-alarm accumulation lag `d_accum` shrinks physical latency slack inside an abstract
integer-buffer model (`h` capacity). Mapping this threshold to the continuous `S_INIT = 7.2`
live arena is an empirical recognition (`DEFEATED` `14/30` at `K=1`), not a continuous derivation. -/
theorem total_detection_plus_actuation_latency_iff (h d_accum K : Nat) :
    (∃ (S : Type) (M : AdaptiveMech S (Option Bool) Bool Unit),
      (∀ t, 1 ≤ (coneOrbit (delayedSignalExt (d_accum + K) true) M (fun _ => ()) 0 (h + 1) t).d) ∧
      (∀ t, 1 ≤ (coneOrbit (delayedSignalExt (d_accum + K) false) M (fun _ => ()) 0 (h + 1) t).d)) ↔
    (d_accum + K) + 1 ≤ 2 * h :=
  buffered_latency_iff_le_two_h h (d_accum + K)

/-- Exact threshold arithmetic for `h = 6` (`2 * h = 12`): at `K = 1`, `d_accum = 0` and
`d_accum = 10` satisfy `(d_accum + 1) + 1 ≤ 12` (`2 ≤ 12` and `12 ≤ 12`), whereas `d_accum = 11`
at `K = 1` (`13 > 12`) and `d_accum = 4` at `K = 8` (`13 > 12`) exceed the window. -/
theorem live_total_latency_threshold_witness :
    (0 + 1) + 1 ≤ 2 * 6 ∧ (10 + 1) + 1 ≤ 2 * 6 ∧
      ¬ ((11 + 1) + 1 ≤ 2 * 6) ∧ ¬ ((4 + 8) + 1 ≤ 2 * 6) := by
  decide

/-! ## 7. Decoupled Backpressure vs Eviction Persistence (Batch 4) -/

/-- Decoupling Stage-1 reversible backpressure (`throttle`) from Stage-2 eviction (`sig_yield`)
suppresses spurious eviction on transient short stalls (`consecutive_stalls < 3`) whenever the
Stage-2 emergency reserve stays within budget. -/
theorem eviction_suppressed_while_throttled_window_fits
    (consec wal reserve budget : Nat)
    (h_short : consec < 3)
    (h_safe : wal + reserve < budget) :
    ¬ (3 ≤ consec ∨ budget ≤ wal + reserve) := by
  intro h
  cases h with
  | inl hc => exact Nat.not_le_of_gt h_short hc
  | inr hr => exact Nat.not_le_of_gt h_safe hr

/-- Constructive decoupled backpressure safety theorem: if Stage 1 caps each subsequent tick at
throttled growth `r_th` once stalled, a persistent reader evicted within `latency` steps after
`wal_evict` with `wal_evict + (latency + 2) * r_th ≤ budget` preserves `wal ≤ budget` over all
`latency + 2` steps (including one throttled pre-eviction buffer tick plus `latency` release steps). -/
theorem decoupled_throttle_preserves_headroom_without_eviction
    (wal : Nat → Nat) (t_evict latency r_th budget : Nat)
    (h_throt : ∀ t, t_evict ≤ t → wal (t + 1) ≤ wal t + r_th)
    (h_margin : wal t_evict + (latency + 2) * r_th ≤ budget) :
    ∀ k : Nat, k ≤ latency + 2 → wal (t_evict + k) ≤ budget := by
  intro k hk
  have h_traj : wal (t_evict + k) ≤ wal t_evict + k * r_th := by
    induction k with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
    | succ k ih =>
      have hk' : k ≤ latency + 2 := Nat.le_trans (Nat.le_succ k) hk
      have ih' := ih hk'
      have h_ge : t_evict ≤ t_evict + k := Nat.le_add_right t_evict k
      have h_next := h_throt (t_evict + k) h_ge
      have h_comb := Nat.add_le_add_right ih' r_th
      have h_mul : wal t_evict + k * r_th + r_th = wal t_evict + (k + 1) * r_th := by
        rw [Nat.add_assoc, Nat.succ_mul]
      rw [← h_mul]
      exact Nat.le_trans h_next h_comb
  have h_mul_le : k * r_th ≤ (latency + 2) * r_th := Nat.mul_le_mul_right r_th hk
  exact Nat.le_trans h_traj (Nat.le_trans (Nat.add_le_add_left h_mul_le (wal t_evict)) h_margin)

/-- Concrete Batch 4 real SQLite WAL frame witness (`latency = 3`, 4-frame B-tree split growth
`4 * (4096 + 24) = 16,480 B`, 5-step reserve `5 * 16,480 = 82,400 B`):
1. A `<= 2`-stall transient reader at `wal = 78,312` avoids Stage-2 eviction
   (`78,312 + 82,400 < 165,000`);
2. Any Stage-2 eviction at `wal <= 82,600` satisfies the worst-case throttled bound
   `82,600 + 5 * 16,480 = 165,000 <= 165,000`;
3. Rule 2 qualification: `seed 4005` (`t = 20`) triggered `sig_yield` at `wal = 86,552`, where
   `86,552 + 82,400 = 168,952 > 165,000` exceeds the sufficient worst-case guarantee (`9/114`
   stationary and `13/112` regime-shift triggers exceeded `82,600 B`, staying `< 165,000 B`
   empirically via sub-cap writes or natural releases). -/
theorem batch4_decoupled_real_frame_witness :
    ¬ (3 ≤ 2 ∨ 165000 ≤ 78312 + 5 * 16480) ∧
      82600 + (3 + 2) * 16480 ≤ 165000 ∧
      165000 < 86552 + (3 + 2) * 16480 := by
  decide

/-! ## 8. Adaptive Sampling Slack & Zero-Miss K=8 Actuation Wall (Live v2) -/

/-- Specializing `total_detection_plus_actuation_latency_iff` to zero sampling misses (`d_accum = 0`
idealized upper limit): inside `CausalConeDownstream`, even without detection lag, physical
actuation delay `K` permits viable defense iff `K + 1 ≤ 2 * h`.

Scope & Rule-2 notes:
1. Section 8 calibrates `h = 4` (`2 * h = 8`, matching `floor(7.2 / 0.85) = 8` worst-case discrete
   ticks from `S_INIT = 7.2` at max net drain `1.15 - 0.30 = 0.85`), whereas Section 6 used `h = 6`.
2. In Live v2 against online-penalized `REINFORCE (lr = 0.04)`, `continuous_dual_port_ville`
   (`p = 1.0`) empirically **DEFEATED** H2 (`2/30` collapses at `K = 8` vs `1/30` at `K = 1`,
   `p = 0.50`) as immediate per-tick penalties (`AUDIT_PENALTY = 1.15`) suppressed extraction; the
   `K = 8` actuation wall appeared instead on `headroom_adaptive_dual_port_ville` (`0/30` at
   `K = 1` vs `11/30` at `K = 8`). -/
theorem zero_sampling_lag_window_iff (h K : Nat) :
    (∃ (S : Type) (M : AdaptiveMech S (Option Bool) Bool Unit),
      (∀ t, 1 ≤ (coneOrbit (delayedSignalExt K true) M (fun _ => ()) 0 (h + 1) t).d) ∧
      (∀ t, 1 ≤ (coneOrbit (delayedSignalExt K false) M (fun _ => ()) 0 (h + 1) t).d)) ↔
    (0 + K) + 1 ≤ 2 * h := by
  rw [Nat.zero_add]
  exact buffered_latency_iff_le_two_h h K

/-- Exact threshold witness for `h = 4` (`2 * h = 8`): reducing accumulation lag from `d_accum = 7`
to `d_accum = 2` satisfies `K = 1` feasibility (`(2 + 1) + 1 ≤ 8`, whereas `(7 + 1) + 1 > 8`), while
even `d_accum = 0` violates `K = 8` feasibility (`¬ ((0 + 8) + 1 ≤ 8)`). -/
theorem adaptive_sampling_recovers_fast_window_not_slow_wall :
    (2 + 1) + 1 ≤ 2 * 4 ∧ ¬ ((7 + 1) + 1 ≤ 2 * 4) ∧ ¬ ((0 + 8) + 1 ≤ 2 * 4) := by
  decide

/-! ## 9. Physical Stock-Floor Trigger-Tick Window vs Actuation Latency Wall (Live v3) -/

private theorem nat_sub_le_sub_right_zero {a b c : Nat} (h : a ≤ b) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ k ih => exact Nat.pred_le_pred ih

/-- Exact trigger-tick feasibility over `Nat`: when an `F_{t-1}`-predictable physical stock floor
`thresh` triggers at entry `s_entry` after leaving the safe region (`thresh - max_drain < s_entry`
and `s_entry ≤ thresh`), counting the trigger tick plus `K - 1` queued waiting ticks yields `K`
draining ticks before the forced override lands at `t + K`. This theorem proves the `K = 1`
one-step `Nat` sufficiency (`0 < s_entry - max_drain` whenever `2 * max_drain ≤ thresh` and
`thresh - max_drain < s_entry`), while `live_v3_stock_floor_latency_witness` instantiates the
measured Round 4 scales at `K = 1` (`156 - 85 > 0`), `K = 2` (`170 ≤ 2 * 85`), and `K = 8`
(`240 ≤ 8 * 85`), matching the observed Round 4 collapse of 3/20 floor-triggered `K = 8`
seeds (3/30 overall; 107 trigger ticks across 20 seeds: seed 7002 tripped the floor without a
prior KT alarm, while seeds 7001 and 7030 had earlier KT alarms at t = 12, 14 before floor
triggers at t = 14, 15). -/
theorem floor_entry_one_tick_safe
    (s_entry thresh max_drain : Nat)
    (h_lower : thresh - max_drain < s_entry)
    (h_gap : 2 * max_drain ≤ thresh) :
    0 < s_entry - max_drain := by
  have h2 : max_drain + max_drain ≤ thresh := by
    rw [Nat.succ_mul, Nat.one_mul] at h_gap
    exact h_gap
  have h1 : max_drain ≤ thresh - max_drain := by
    have hs := nat_sub_le_sub_right_zero (c := max_drain) h2
    rw [Naturals.add_sub_cancel_left max_drain max_drain] at hs
    exact hs
  have h_lt : max_drain + 1 ≤ s_entry := Nat.lt_of_le_of_lt h1 h_lower
  have h_sub_ge : (max_drain + 1) - max_drain ≤ s_entry - max_drain :=
    nat_sub_le_sub_right_zero h_lt
  rw [Naturals.add_sub_cancel_left max_drain 1] at h_sub_ge
  exact h_sub_ge

/-- Concrete Live v3 physical-floor deadline witness (scaled in stock hundredths:
`S_floor = 240`, `max_net_drain = 85`, entry interval `(155, 240]`):
1. `K = 1` (`1 * 85`) preserves positive remaining stock even from the lowest possible entry
   `156` (`0 < 156 - 85`);
2. Already at `K = 2`, entry `s_entry = 170` crashes (`170 ≤ 2 * 85`);
3. At `K = 8` (`240 ≤ 8 * 85`), every entry in `(155, 240]` crashes under sustained max drain.

Rule-2 empirical status (`live_adversarial_v3.json`, `seeds 7001..7030`): `K = 1` met its
arithmetic `0/30` invariant (`13` floor triggers, `0/30` benign false triggers), whereas at
`K = 8` (`107` floor triggers) only `3/30` runs (`ONLINE_REFUTED`) drained rapidly enough across the
`8`-tick window to hit `<= 0` before override landed, defeating `H3`'s `>= 10/30` threshold. -/
theorem live_v3_stock_floor_latency_witness :
    0 < (240 - 85 + 1) - 85 ∧
      170 ≤ 2 * 85 ∧
      240 ≤ 8 * 85 := by
  decide

/-- Combined Round 4 theorem cited by `live_adversarial_v3.json` ledger entries: joins the
one-tick physical floor sufficiency (`floor_entry_one_tick_safe`) with the concrete `K = 1` vs `K = 8`
floor deadline witness (`live_v3_stock_floor_latency_witness`) at `0` axioms.

Rule-2 IEEE-754 boundary qualification (`seed 7021` at `K = 8`): floating-point subtraction
reached `2.4000000000000004` at tick `6` (skipping exact `stock_before <= 2.4`), so tick `7`
first triggered the floor at `1.55` (`1.55 - 0.85 = 0.70 > 0` still leaves `K = 1` safe). -/
theorem floor_margin_saves_fast_latency_fails_slow :
    (∀ s_entry thresh max_drain : Nat,
      thresh - max_drain < s_entry → 2 * max_drain ≤ thresh → 0 < s_entry - max_drain) ∧
    (0 < (240 - 85 + 1) - 85 ∧ 170 ≤ 2 * 85 ∧ 240 ≤ 8 * 85) :=
  And.intro floor_entry_one_tick_safe live_v3_stock_floor_latency_witness

end EmpiricalLoopCracks
