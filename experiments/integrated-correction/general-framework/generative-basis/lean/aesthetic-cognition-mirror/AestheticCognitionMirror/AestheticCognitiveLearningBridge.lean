import HarmonyAesthetics.TruthAndTimeCore
import HarmonyAesthetics.HarmonyCore
import HarmonyAesthetics.EntrainmentAndCraftPhase
import NeuralCognitiveDynamics.DualTimescalePlasticity
import NeuralCognitiveDynamics.PrecisionAndEoS
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Mathlib.Tactic

/-!
# Aesthetic–Cognitive–Learning Bridge (`AestheticCognitiveLearningBridge`)

HA2 Track 5, 6 December 2026. Mathlib L2 module (standard Lean axioms
`{propext, Classical.choice, Quot.sound}`, no custom axiom, no `sorry`). HA1
(`HarmonyAesthetics`, #107) proved five structural facts about art and harmony; the neural and
cognitive neighbours (`NeuralCognitiveDynamics`, #108) proved the fast–slow plasticity tube, its
two walls, and the over-precision lock. This module states that the aesthetic theorems and the
learning theorems are the SAME theorems read on a second carrier, by calling them, not by copying
them:

* a memoryless reader of the final chord (HA1, `Kernel.Modal.merged_reads_alike`) and a memoryless
  reader of the final training loss are one quotient blindness;
* negative space `空/止` (HA1 `negative_space_slack_and_co_creation_port`) and plasticity headroom
  (`DualTimescale` tube and walls) are one two-sided sandwich: no slack → `同` (frozen, collapse
  under any drift), too much gain → `乱` (runaway / overshoot), calibrated slack → `和` (tube);
* a sealed illusion (HA1 `closed_illusion_meets_internal_four_yet_fails_truth`, `幻`) and closed
  synthetic self-training (`over_precision_delusion_lock_wall`) are one port-closed drift, which no
  finite prefix of internal loss can refute (`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`);
* rhythmic entrainment across a bistable barrier (HA1
  `rhythmic_entrainment_escapes_bistable_trust_with_lower_peak_cost`) is interleaved consolidation
  under a per-step update cap.

## Limitations & Failure Walls

What is not proved: (1) that any actual network, brain, curriculum, or art practice meets these
premises — applying a theorem is a recognition (Rule 2), and the tiny-MLP stress lab
`experiments/aesthetic-cognition-mirror-lab/t5_cognitive_learning/` is empirical contact, not
proof; (2) the learning traces of §1 and the echo traces of §3 are finite witnesses with natural
numbers standing for loss and real-world error; they show that the blindness is possible for every
reader of the stated kind, not how often it occurs; (3) the plasticity sandwich of §2 is scalar and
linear (`e' = (1 - g) e`) beside the cited two-dimensional fast–slow tube; nonlinear networks,
noise, and the exact location of the forgetting threshold in a real MLP are outside the proof;
(4) the bistable barrier of §4 is HA1's replicator regime with tipping point `1/3` and cap `1/10`;
that a transfer/retention plateau in a real learner is such a barrier is a reading, tested (and
possibly defeated) only in the lab; (5) the drift wall is kept: under abrupt drift larger than the
tube radius the tube theorem does not apply, and no finite clean log certifies tracking (`验 ⊭`,
instantiated in §3); (6) no theorem here says that learning, compression, or harmony is good: the
`独 ⊭` instance in §5 shows the acquisition law leaves every evaluative parameter open.

## What is proved

1. `memoryless_loss_confuses_flat_start_and_compression_progress`: every scorer of the final loss
   (and every scorer of the final chord) gives a flat plateau and a real acquisition the same value;
   compression progress separates them (`0` vs `8`); no final-loss-closed certifier is sound and
   complete for acquisition (`final_loss_certifier_misses_acquisition`).
2. `plasticity_gain_sharp_sandwich` and `plasticity_slack_sandwich_vs_collapse_and_forgetting`:
   gain `0` freezes the error; gain in `(0, 2)` contracts; gain above `2` escapes every bound;
   joined with HA1's negative-space theorem and the `DualTimescale` frozen wall, runaway wall, and
   moving-target tube.
3. `closed_synthetic_recursion_drifts_into_huan_illusion`: HA1's sealed illusion, an internal-loss
   prefix shared by a grounded and a closed echo for every length `T`, a sound monitor that must
   pass the closed echo, and the over-precision lock (belief stays near the prior, world error
   leaves every radius).
4. `rhythmic_interleaved_consolidation_beats_single_shot_update`: any single push across `1/3`
   from `1/6` exceeds the cap `1/10`; a capped single push then free consolidation stays in the low
   basin and decays to `0`; two capped interleaved pulses cross and converge to `1`; the cap is a
   contracting gain of §2.
5. `aesthetic_cognitive_master_synthesis`: the four joins plus the `独 ⊭` instance
   `learning_persistence_leaves_value_open`.
-/

namespace AestheticCognitionMirrorDynamics

open OperationalSpace.Willems
open NeuralCognitiveDynamics.DualTimescale
open OpenConcern.ReplicatorThresholds
open AffectiveAttractorsDynamics

/-! ## §1. Memoryless loss readers vs compression progress (`Aha!` / resolved cadence) -/

/-- A learning trace: prediction losses along the way, and the final loss. -/
structure LearningTrace where
  losses : List Nat
  finalLoss : Nat
  deriving DecidableEq

/-- A stagnant, easy plateau: the loss starts low and stays low (the learning `flatStart`). -/
def flatPlateau : LearningTrace := ⟨[1, 1, 1], 1⟩

/-- A real acquisition: high surprise resolved to the same final loss (the learning
`resolvedCadence`). -/
def conceptAcquisition : LearningTrace := ⟨[9, 5, 1], 1⟩

/-- The first loss of the trace (the final loss if the trace is empty). -/
def initialLoss (t : LearningTrace) : Nat :=
  match t.losses with
  | [] => t.finalLoss
  | l :: _ => l

/-- Compression progress: how much prediction loss the trace removed. -/
def compressionProgress (t : LearningTrace) : Nat :=
  initialLoss t - t.finalLoss

/-- Genuine acquisition: the trace removed at least one unit of prediction loss. -/
def GenuineAcquisition (t : LearningTrace) : Prop :=
  1 ≤ compressionProgress t

/-- **No final-loss certifier detects acquisition (`final_loss_certifier_misses_acquisition`):**
every certifier closed under equality of the final loss fails to be both sound and complete for
`GenuineAcquisition` (via `Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem final_loss_certifier_misses_acquisition :
    ∀ cert : LearningTrace → Prop,
      Becoming.Kernel.Modal.Closed (fun a b => a.finalLoss = b.finalLoss) cert →
      ¬ ((∀ t, GenuineAcquisition t → cert t) ∧ (∀ t, cert t → GenuineAcquisition t)) := by
  intro cert hClosed
  have hYes : GenuineAcquisition conceptAcquisition := by
    show 1 ≤ compressionProgress conceptAcquisition
    decide
  have hNo : ¬ GenuineAcquisition flatPlateau := by
    show ¬ (1 ≤ compressionProgress flatPlateau)
    decide
  have hAgree : conceptAcquisition.finalLoss = flatPlateau.finalLoss := rfl
  exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun (a b : LearningTrace) => a.finalLoss = b.finalLoss)
    (PropU := GenuineAcquisition) (u₁ := conceptAcquisition) (u₂ := flatPlateau)
    hAgree hYes hNo cert hClosed).2.2

/-- **Memoryless loss confuses flat start and compression progress
(`memoryless_loss_confuses_flat_start_and_compression_progress`):**
1. every scorer of the final loss gives `flatPlateau` and `conceptAcquisition` the same value
   (`Becoming.Kernel.Modal.merged_reads_alike`, the same call as HA1's chord theorem);
2. every scorer of the final chord gives HA1's `flatStart` and `resolvedCadence` the same value
   (`HarmonyAesthetics.memoryless_quotient_confuses_resolved_cadence_and_flat_start`);
3. compression progress (`0` vs `8`) and trajectory depth (`1` vs `3`) separate them;
4. no final-loss-closed certifier is sound and complete for acquisition. -/
theorem memoryless_loss_confuses_flat_start_and_compression_progress
    {V : Type} (lossScore : Nat → V) (chordScore : HarmonyAesthetics.ChordState → V) :
    lossScore flatPlateau.finalLoss = lossScore conceptAcquisition.finalLoss ∧
    chordScore HarmonyAesthetics.flatStart.finalState =
      chordScore HarmonyAesthetics.resolvedCadence.finalState ∧
    compressionProgress flatPlateau = 0 ∧
    compressionProgress conceptAcquisition = 8 ∧
    HarmonyAesthetics.flatStart.steps.length ≠ HarmonyAesthetics.resolvedCadence.steps.length ∧
    (∀ cert : LearningTrace → Prop,
      Becoming.Kernel.Modal.Closed (fun a b => a.finalLoss = b.finalLoss) cert →
      ¬ ((∀ t, GenuineAcquisition t → cert t) ∧ (∀ t, cert t → GenuineAcquisition t))) := by
  have hLoss : lossScore flatPlateau.finalLoss = lossScore conceptAcquisition.finalLoss :=
    Becoming.Kernel.Modal.merged_reads_alike (reads := fun (w v : V) => w = v) (same := Eq)
      (fun _ _ _ ha hb => ha.symm.trans hb) (judge := lossScore)
      (k := flatPlateau.finalLoss) (k' := conceptAcquisition.finalLoss) rfl rfl rfl
  have hChord : chordScore HarmonyAesthetics.flatStart.finalState =
      chordScore HarmonyAesthetics.resolvedCadence.finalState :=
    HarmonyAesthetics.memoryless_quotient_confuses_resolved_cadence_and_flat_start chordScore
  have hFlat : compressionProgress flatPlateau = 0 := by decide
  have hAcq : compressionProgress conceptAcquisition = 8 := by decide
  have hDepth :
      HarmonyAesthetics.flatStart.steps.length ≠ HarmonyAesthetics.resolvedCadence.steps.length := by
    decide
  have hCert := final_loss_certifier_misses_acquisition
  exact ⟨hLoss, hChord, hFlat, hAcq, hDepth, hCert⟩

/-! ## §2. Plasticity slack sandwich: `同` (frozen / collapse) · `和` (tube) · `乱` (runaway) -/

/-- Slow-weight tracking error under plasticity gain `g`: `e_{t+1} = (1 - g) * e_t`. -/
def plasticityErrorOrbit (g e₀ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | t + 1 => (1 - g) * plasticityErrorOrbit g e₀ t

/-- Closed form `e_t = (1 - g)^t * e₀`. -/
theorem plasticityErrorOrbit_closed (g e₀ : ℝ) (t : ℕ) :
    plasticityErrorOrbit g e₀ t = (1 - g) ^ t * e₀ := by
  induction t with
  | zero => simp [plasticityErrorOrbit]
  | succ k ih =>
    dsimp [plasticityErrorOrbit]
    rw [ih]
    ring

/-- **Sharp plasticity-gain sandwich (`plasticity_gain_sharp_sandwich`):**
1. gain `0` (no slack, frozen weights): the error never moves;
2. gain in `(0, 2)` (calibrated headroom): `|1 - g| < 1` and the error never grows;
3. gain above `2` (excess plasticity): every nonzero error escapes every bound `R`. -/
theorem plasticity_gain_sharp_sandwich (e₀ : ℝ) :
    (∀ t : ℕ, plasticityErrorOrbit 0 e₀ t = e₀) ∧
    (∀ g : ℝ, 0 < g → g < 2 →
      |1 - g| < 1 ∧ ∀ t : ℕ, |plasticityErrorOrbit g e₀ t| ≤ |e₀|) ∧
    (∀ g : ℝ, 2 < g → e₀ ≠ 0 → ∀ R : ℝ, ∃ t : ℕ, R < |plasticityErrorOrbit g e₀ t|) := by
  have hFrozen : ∀ t : ℕ, plasticityErrorOrbit 0 e₀ t = e₀ := by
    intro t
    rw [plasticityErrorOrbit_closed]
    simp
  have hCalib : ∀ g : ℝ, 0 < g → g < 2 →
      |1 - g| < 1 ∧ ∀ t : ℕ, |plasticityErrorOrbit g e₀ t| ≤ |e₀| := by
    intro g hg0 hg2
    have hAbsLt : |1 - g| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨hAbsLt, fun t => ?_⟩
    rw [plasticityErrorOrbit_closed, abs_mul, abs_pow]
    have hPowLe : |1 - g| ^ t ≤ 1 := pow_le_one₀ (abs_nonneg _) hAbsLt.le
    calc |1 - g| ^ t * |e₀|
        ≤ 1 * |e₀| := mul_le_mul_of_nonneg_right hPowLe (abs_nonneg _)
      _ = |e₀| := one_mul _
  have hRunaway : ∀ g : ℝ, 2 < g → e₀ ≠ 0 → ∀ R : ℝ,
      ∃ t : ℕ, R < |plasticityErrorOrbit g e₀ t| := by
    intro g hg he R
    have hBase : 1 < g - 1 := by linarith
    have hePos : 0 < |e₀| := abs_pos.mpr he
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / |e₀|) hBase
    refine ⟨n, ?_⟩
    have hAbs : |1 - g| = g - 1 := by
      rw [abs_of_neg (by linarith : 1 - g < 0)]
      ring
    rw [plasticityErrorOrbit_closed, abs_mul, abs_pow, hAbs]
    exact (div_lt_iff₀ hePos).mp hn
  exact ⟨hFrozen, hCalib, hRunaway⟩

/-- **Plasticity slack sandwich vs collapse and forgetting
(`plasticity_slack_sandwich_vs_collapse_and_forgetting`):**
1. `同` / mode collapse: a zero-slack frame breaks under every positive load (HA1
   `negative_space_slack_and_co_creation_port`), and frozen slow weights (`λ = 1`, `ε = 0`) leave
   every tracking radius under any positive drift (`dualTimescale_frozen_plasticity_wall`);
2. `乱` / catastrophic forgetting: loop gain above `1` escapes every storage cap
   (`dualTimescale_runaway_escape_wall`);
3. `和` / calibrated residual headroom: loads within the slack fit, and the weighted fast–slow
   tracking tube is an eternal viability kernel under bounded drift
   (`dualTimescale_moving_target_tracking_tube`). -/
theorem plasticity_slack_sandwich_vs_collapse_and_forgetting
    (f : HarmonyAesthetics.NegativeSpaceFrame)
    {α_f β_fw Δ : ℝ} (hΔ : 0 < Δ) (s₀ : DualTrackingState) (R : ℝ)
    {γ_fast γ_slow : ℝ} (hγf : 0 < γ_fast) (hγs : 0 < γ_slow) (hProd : 1 < γ_fast * γ_slow)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) {w_f w_s : ℝ} (hwf : 0 < w_f) (hws : 0 < w_s)
    {α β ε c lam v_f v_s q b_f Δw Rw : ℝ}
    (hvf : 0 ≤ v_f) (hvs : 0 ≤ v_s) (hε : 0 ≤ ε) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc0 : v_f * |α| + v_s * (ε * |c|) ≤ q * v_f)
    (hc1 : v_f * |β| + v_s * |lam| ≤ q * v_s)
    (hR : (v_f * b_f + v_s * Δw) / (1 - q) ≤ Rw) :
    ((f.slack = 0 → ∀ δ : Nat, 0 < δ → f.cap < f.fill + δ) ∧
      ¬ Becoming.Viability.Kernel
        (Becoming.Viability.disturbed (dualTrackingStep α_f β_fw 0 0 1)
          (fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ))
        (fun s : DualTrackingState => |s.2.1 - s.2.2| ≤ R) s₀) ∧
    ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp γ_fast) (gainComp γ_slow))
        (fun x => w_f * (gainComp γ_fast).storage x.1 + w_s * (gainComp γ_slow).storage x.2 ≤ R)
        x₀ ∧
    ((∀ δ obsIn : Nat, δ + obsIn ≤ f.slack → f.fill + δ + obsIn ≤ f.cap) ∧
      ∀ s : DualTrackingState, dualTrackingEnergy v_f v_s s ≤ Rw →
        Becoming.Viability.Kernel
          (Becoming.Viability.disturbed (dualTrackingStep α β ε c lam)
            (fun u : ℝ × ℝ => |u.1| ≤ b_f ∧ |u.2| ≤ Δw))
          (fun s' : DualTrackingState => dualTrackingEnergy v_f v_s s' ≤ Rw) s) := by
  have hSlack := HarmonyAesthetics.negative_space_slack_and_co_creation_port f
  have hTong : f.slack = 0 → ∀ δ : Nat, 0 < δ → f.cap < f.fill + δ :=
    fun h0 => (hSlack.1 h0).1
  have hFrozen := (dualTimescale_frozen_plasticity_wall (α_f := α_f) (β_fw := β_fw) hΔ s₀ R).2
  have hLuan := (dualTimescale_runaway_escape_wall hγf hγs hProd hx₀ hwf hws R).2
  have hHe : ∀ δ obsIn : Nat, δ + obsIn ≤ f.slack → f.fill + δ + obsIn ≤ f.cap := hSlack.2
  have hTube := (dualTimescale_moving_target_tracking_tube (α_f := α) (β_fw := β) (ε := ε)
    (c := c) (lam := lam) (b_f := b_f) (Δ := Δw) (R := Rw)
    hvf hvs hε hq0 hq1 hc0 hc1 hR).2
  exact ⟨⟨hTong, hFrozen⟩, hLuan, ⟨hHe, hTube⟩⟩

/-! ## §3. Closed synthetic recursion drifts into `幻` (and no finite prefix refutes it) -/

/-- An echo trace: at each step, `(internal synthetic loss, real-world tracking error)`. -/
abbrev EchoTrace : Type := Nat → Nat × Nat

/-- What a closed self-training loop can read: the first `T` internal synthetic losses. -/
def syntheticLossPrefix (T : Nat) (tr : EchoTrace) : List Nat :=
  (List.range T).map (fun i => (tr i).1)

/-- Port open: internal loss `0`, real-world error `0`. -/
def groundedEcho : EchoTrace := fun _ => (0, 0)

/-- Port closed: internal loss `0`, real-world error drifting upward without bound. -/
def closedEcho : EchoTrace := fun i => (0, i)

/-- Real tracking: the real-world error never exceeds `1`. -/
def RealTracking (tr : EchoTrace) : Prop :=
  ∀ i, (tr i).2 ≤ 1

/-- **A sound synthetic-loss monitor passes the closed echo
(`synthetic_prefix_monitor_passes_closed_echo`):** for every length `T` the grounded and closed
echoes share the internal-loss prefix; the grounded one tracks reality and the closed one does not;
so every sound refuter reading only that prefix passes the closed echo
(`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`, `验 ⊭`). -/
theorem synthetic_prefix_monitor_passes_closed_echo :
    (∀ T : Nat, syntheticLossPrefix T groundedEcho = syntheticLossPrefix T closedEcho) ∧
    RealTracking groundedEcho ∧ ¬ RealTracking closedEcho ∧
    (∀ (T : Nat) (refutes : List Nat → Bool),
      (∀ tr, RealTracking tr → refutes (syntheticLossPrefix T tr) = false) →
      refutes (syntheticLossPrefix T closedEcho) = false) := by
  have hAgree : ∀ T : Nat, syntheticLossPrefix T groundedEcho = syntheticLossPrefix T closedEcho :=
    fun _ => rfl
  have hGood : RealTracking groundedEcho := by
    intro i
    exact Nat.zero_le 1
  have hBad : ¬ RealTracking closedEcho := by
    intro h
    have h2 : (closedEcho 2).2 ≤ 1 := h 2
    exact absurd h2 (by decide)
  have hMon : ∀ (T : Nat) (refutes : List Nat → Bool),
      (∀ tr, RealTracking tr → refutes (syntheticLossPrefix T tr) = false) →
      refutes (syntheticLossPrefix T closedEcho) = false :=
    fun T refutes hSound =>
      Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        (TailProp := RealTracking) (tGood := groundedEcho) (tBad := closedEcho)
        syntheticLossPrefix T (hAgree T) hGood refutes hSound
  exact ⟨hAgree, hGood, hBad, hMon⟩

/-- Closed self-training step: the belief is pulled to its own prior `μ_prior` with weight
`α_prior` and no sensory gain, while the world moves by `Δy`. -/
noncomputable def synthEchoStep (μ_prior α_prior : ℝ) : (ℝ × ℝ) → ℝ → (ℝ × ℝ) :=
  fun s Δy => (s.1 - α_prior * (s.1 - μ_prior), s.2 + Δy)

/-- **Closed synthetic recursion drifts into `幻` (`closed_synthetic_recursion_drifts_into_huan_illusion`):**
1. HA1's sealed illusion: the same internal readouts as the real world, yet not grounded;
2. the grounded and closed echoes share every internal-loss prefix, and every sound prefix monitor
   passes the closed echo;
3. the over-precision lock (`over_precision_delusion_lock_wall`): the closed loop's belief never
   moves further from its prior than it started (internal loss looks flat), while the real-world
   error leaves every radius `R` (`¬ Becoming.Viability.Kernel`). -/
theorem closed_synthetic_recursion_drifts_into_huan_illusion
    (μ_prior α_prior Δ : ℝ) (hα0 : 0 ≤ α_prior) (hα1 : α_prior ≤ 1) (hΔ : 0 < Δ)
    (s₀ : ℝ × ℝ) (R : ℝ) :
    (HarmonyAesthetics.InternalObs HarmonyAesthetics.wReal =
        HarmonyAesthetics.InternalObs HarmonyAesthetics.wIllusion ∧
      ¬ HarmonyAesthetics.ZhenGrounded HarmonyAesthetics.wIllusion) ∧
    (∀ T : Nat, syntheticLossPrefix T groundedEcho = syntheticLossPrefix T closedEcho) ∧
    (∀ (T : Nat) (refutes : List Nat → Bool),
      (∀ tr, RealTracking tr → refutes (syntheticLossPrefix T tr) = false) →
      refutes (syntheticLossPrefix T closedEcho) = false) ∧
    (∀ t : ℕ,
      |(Becoming.Viability.history (synthEchoStep μ_prior α_prior) s₀ (fun _ => Δ) t).1 -
          μ_prior| ≤ |s₀.1 - μ_prior|) ∧
    ¬ Becoming.Viability.Kernel
      (Becoming.Viability.disturbed (synthEchoStep μ_prior α_prior) (fun Δy : ℝ => |Δy| ≤ Δ))
      (fun s => |s.1 - s.2| ≤ R) s₀ := by
  have hIll := HarmonyAesthetics.closed_illusion_meets_internal_four_yet_fails_truth
  have hObs : HarmonyAesthetics.InternalObs HarmonyAesthetics.wReal =
      HarmonyAesthetics.InternalObs HarmonyAesthetics.wIllusion := hIll.1
  have hNotZhen : ¬ HarmonyAesthetics.ZhenGrounded HarmonyAesthetics.wIllusion := hIll.2.2.2.2.1
  have hEcho := synthetic_prefix_monitor_passes_closed_echo
  have hAgree : ∀ T : Nat, syntheticLossPrefix T groundedEcho = syntheticLossPrefix T closedEcho :=
    hEcho.1
  have hMon : ∀ (T : Nat) (refutes : List Nat → Bool),
      (∀ tr, RealTracking tr → refutes (syntheticLossPrefix T tr) = false) →
      refutes (syntheticLossPrefix T closedEcho) = false := hEcho.2.2.2
  have hDelusion := NeuralCognitiveDynamics.PrecisionEoS.over_precision_delusion_lock_wall
    μ_prior α_prior Δ hα0 hα1 hΔ s₀ R
  have hLock : ∀ t : ℕ,
      |(Becoming.Viability.history (synthEchoStep μ_prior α_prior) s₀ (fun _ => Δ) t).1 -
          μ_prior| ≤ |s₀.1 - μ_prior| := hDelusion.1
  have hNoKern : ¬ Becoming.Viability.Kernel
      (Becoming.Viability.disturbed (synthEchoStep μ_prior α_prior) (fun Δy : ℝ => |Δy| ≤ Δ))
      (fun s => |s.1 - s.2| ≤ R) s₀ := hDelusion.2.2
  exact ⟨⟨hObs, hNotZhen⟩, hAgree, hMon, hLock, hNoKern⟩

/-! ## §4. Rhythmic interleaved consolidation vs a single-shot update -/

/-- **Rhythmic interleaved consolidation beats a single-shot update
(`rhythmic_interleaved_consolidation_beats_single_shot_update`):** on HA1's bistable regime
(barrier `1/3`, start `1/6`, per-step cap `1/10`):
1. any single push across the barrier exceeds the cap;
2. a capped single push followed by free consolidation stays in the low basin
   (`Becoming.Viability.Kernel` on `(0, 1/6 + u]`) and decays to `0`;
3. two capped interleaved pulses cross the barrier and converge to `1`
   (`rhythmic_entrainment_escapes_bistable_trust_with_lower_peak_cost`);
4. the cap `1/10` is a contracting plasticity gain of §2 (`|1 - 1/10| < 1`). -/
theorem rhythmic_interleaved_consolidation_beats_single_shot_update :
    (∀ u : ℝ, tippingPoint benignTrustRegime < (1 / 6 : ℝ) + u → (1 / 10 : ℝ) < u) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 / 10 →
      (1 / 6 : ℝ) + u < tippingPoint benignTrustRegime ∧
      Becoming.Viability.Kernel (OperationalSpace.detProcess (synergyStep benignTrustRegime))
        (fun x => 0 < x ∧ x ≤ (1 / 6 : ℝ) + u) ((1 / 6 : ℝ) + u) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        synergyOrbit benignTrustRegime ((1 / 6 : ℝ) + u) n < ε) ∧
    (tippingPoint benignTrustRegime <
        HarmonyAestheticsDynamics.rhythmicPulseStep
          (HarmonyAestheticsDynamics.rhythmicPulseStep (1 / 6) (1 / 10)) (1 / 10) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε < synergyOrbit benignTrustRegime
          (HarmonyAestheticsDynamics.rhythmicPulseStep
            (HarmonyAestheticsDynamics.rhythmicPulseStep (1 / 6) (1 / 10)) (1 / 10)) n) ∧
    |1 - (1 / 10 : ℝ)| < 1 := by
  have hTip : tippingPoint benignTrustRegime = (1 : ℝ) / 3 := by
    unfold tippingPoint benignTrustRegime
    norm_num
  have hSingle : ∀ u : ℝ, tippingPoint benignTrustRegime < (1 / 6 : ℝ) + u → (1 / 10 : ℝ) < u :=
    fun u hu =>
      HarmonyAestheticsDynamics.rhythmic_entrainment_escapes_bistable_trust_with_lower_peak_cost.2.1
        u hu
  have hTrapped : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 10 →
      (1 / 6 : ℝ) + u < tippingPoint benignTrustRegime ∧
      Becoming.Viability.Kernel (OperationalSpace.detProcess (synergyStep benignTrustRegime))
        (fun x => 0 < x ∧ x ≤ (1 / 6 : ℝ) + u) ((1 / 6 : ℝ) + u) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        synergyOrbit benignTrustRegime ((1 / 6 : ℝ) + u) n < ε := by
    intro u hu0 hu1
    have hLt : (1 / 6 : ℝ) + u < tippingPoint benignTrustRegime := by
      rw [hTip]
      linarith
    have hPos : (0 : ℝ) < 1 / 6 + u := by linarith
    obtain ⟨hKern, _, _, _, _, hDecay⟩ :=
      (synergyOrbit_two_basins_at_tippingPoint benignTrustRegime).2.2.1 ((1 / 6 : ℝ) + u) hPos hLt
    exact ⟨hLt, hKern, hDecay⟩
  have hTwo :=
    HarmonyAestheticsDynamics.rhythmic_entrainment_escapes_bistable_trust_with_lower_peak_cost.2.2
  have hCross : tippingPoint benignTrustRegime <
      HarmonyAestheticsDynamics.rhythmicPulseStep
        (HarmonyAestheticsDynamics.rhythmicPulseStep (1 / 6) (1 / 10)) (1 / 10) := hTwo.1
  have hConverge : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 - ε < synergyOrbit benignTrustRegime
        (HarmonyAestheticsDynamics.rhythmicPulseStep
          (HarmonyAestheticsDynamics.rhythmicPulseStep (1 / 6) (1 / 10)) (1 / 10)) n :=
    hTwo.2.2.2
  have hCapGain : |1 - (1 / 10 : ℝ)| < 1 :=
    ((plasticity_gain_sharp_sandwich 1).2.1 (1 / 10) (by norm_num) (by norm_num)).1
  exact ⟨hSingle, hTrapped, ⟨hCross, hConverge⟩, hCapGain⟩

/-! ## §5. `独 ⊭`: learning persistence leaves value open, and the master synthesis -/

/-- The acquisition law, read at an evaluative parameter it does not consult. -/
def acquisitionLaw (t : LearningTrace) (_ : Bool) : Prop :=
  GenuineAcquisition t

/-- An evaluative target: the parameter says "valued". -/
def valueTarget (_ : LearningTrace) (v : Bool) : Prop :=
  v = true

/-- **Learning persistence leaves value open (`learning_persistence_leaves_value_open`):**
the acquisition law is independent of the evaluative parameter
(`Becoming.EvaluativeIndependence.independent_of_dynamics`), holds at `conceptAcquisition`, and
the counter-parameter `false` fails the target there; so the law does not entail the target
(`Becoming.EvaluativeIndependence.Independent.not_entails_dep`). -/
theorem learning_persistence_leaves_value_open :
    Becoming.EvaluativeIndependence.Independent acquisitionLaw ∧
    acquisitionLaw conceptAcquisition true ∧
    ¬ valueTarget conceptAcquisition false ∧
    ¬ (∀ (t : LearningTrace) (v : Bool), acquisitionLaw t v → valueTarget t v) := by
  have hInd : Becoming.EvaluativeIndependence.Independent acquisitionLaw :=
    Becoming.EvaluativeIndependence.independent_of_dynamics (V := Bool) GenuineAcquisition
  have hHolds : acquisitionLaw conceptAcquisition true := by
    show 1 ≤ compressionProgress conceptAcquisition
    decide
  have hFails : ¬ valueTarget conceptAcquisition false :=
    fun h => Bool.noConfusion (show false = true from h)
  have hOpen : ¬ (∀ (t : LearningTrace) (v : Bool), acquisitionLaw t v → valueTarget t v) :=
    fun hEnt =>
      (Becoming.EvaluativeIndependence.Independent.not_entails_dep (law := acquisitionLaw)
        (Target := valueTarget) (d := conceptAcquisition) (v₀ := false) (v := true)
        hInd hEnt hFails) hHolds
  exact ⟨hInd, hHolds, hFails, hOpen⟩

/-- **Aesthetic–cognitive master synthesis (`aesthetic_cognitive_master_synthesis`):**
1. no final-loss-closed certifier detects acquisition (§1);
2. the plasticity-gain sandwich: frozen at `0`, contracting on `(0, 2)`, runaway above `2` (§2);
3. every sound synthetic-loss prefix monitor passes the closed echo (§3, `验 ⊭`);
4. a single push across the barrier exceeds the cap, two capped pulses cross (§4);
5. the acquisition law is evaluatively independent and entails no value target (`独 ⊭`). -/
theorem aesthetic_cognitive_master_synthesis :
    (∀ cert : LearningTrace → Prop,
      Becoming.Kernel.Modal.Closed (fun a b => a.finalLoss = b.finalLoss) cert →
      ¬ ((∀ t, GenuineAcquisition t → cert t) ∧ (∀ t, cert t → GenuineAcquisition t))) ∧
    ((∀ t : ℕ, plasticityErrorOrbit 0 1 t = 1) ∧
      (∀ g : ℝ, 0 < g → g < 2 → |1 - g| < 1) ∧
      (∀ g : ℝ, 2 < g → ∀ R : ℝ, ∃ t : ℕ, R < |plasticityErrorOrbit g 1 t|)) ∧
    (∀ (T : Nat) (refutes : List Nat → Bool),
      (∀ tr, RealTracking tr → refutes (syntheticLossPrefix T tr) = false) →
      refutes (syntheticLossPrefix T closedEcho) = false) ∧
    ((∀ u : ℝ, tippingPoint benignTrustRegime < (1 / 6 : ℝ) + u → (1 / 10 : ℝ) < u) ∧
      tippingPoint benignTrustRegime <
        HarmonyAestheticsDynamics.rhythmicPulseStep
          (HarmonyAestheticsDynamics.rhythmicPulseStep (1 / 6) (1 / 10)) (1 / 10)) ∧
    (Becoming.EvaluativeIndependence.Independent acquisitionLaw ∧
      ¬ (∀ (t : LearningTrace) (v : Bool), acquisitionLaw t v → valueTarget t v)) := by
  have hMemoryless := final_loss_certifier_misses_acquisition
  have hSandwich := plasticity_gain_sharp_sandwich 1
  have hFrozen : ∀ t : ℕ, plasticityErrorOrbit 0 1 t = 1 := hSandwich.1
  have hCalib : ∀ g : ℝ, 0 < g → g < 2 → |1 - g| < 1 :=
    fun g hg0 hg2 => (hSandwich.2.1 g hg0 hg2).1
  have hRunaway : ∀ g : ℝ, 2 < g → ∀ R : ℝ, ∃ t : ℕ, R < |plasticityErrorOrbit g 1 t| :=
    fun g hg R => hSandwich.2.2 g hg one_ne_zero R
  have hHuan := synthetic_prefix_monitor_passes_closed_echo.2.2.2
  have hRhythm := rhythmic_interleaved_consolidation_beats_single_shot_update
  have hSingle : ∀ u : ℝ, tippingPoint benignTrustRegime < (1 / 6 : ℝ) + u → (1 / 10 : ℝ) < u :=
    hRhythm.1
  have hCross : tippingPoint benignTrustRegime <
      HarmonyAestheticsDynamics.rhythmicPulseStep
        (HarmonyAestheticsDynamics.rhythmicPulseStep (1 / 6) (1 / 10)) (1 / 10) :=
    hRhythm.2.2.1.1
  have hDu := learning_persistence_leaves_value_open
  have hInd : Becoming.EvaluativeIndependence.Independent acquisitionLaw := hDu.1
  have hOpen : ¬ (∀ (t : LearningTrace) (v : Bool), acquisitionLaw t v → valueTarget t v) :=
    hDu.2.2.2
  exact ⟨hMemoryless, ⟨hFrozen, hCalib, hRunaway⟩, hHuan, ⟨hSingle, hCross⟩, ⟨hInd, hOpen⟩⟩

end AestheticCognitionMirrorDynamics
