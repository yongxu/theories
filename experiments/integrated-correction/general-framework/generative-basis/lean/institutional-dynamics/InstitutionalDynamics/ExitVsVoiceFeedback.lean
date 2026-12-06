import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Hirschman Exit-vs-Voice Feedback (`InstitutionalDynamics.ExitVsVoiceFeedback`)

Row `FM2` Phase 2 (`leanprover/lean4:v4.30.0-rc2` kernel-compiled & `collectAxioms`-verified, `-DwarningAsError=true`,
`0` warnings; `0`-axiom `[]`, `Init`-only, zero `Mathlib`, zero `Classical.*`, zero `by_cases`,
zero `funext`), formalizing the structural separation between captured internal
voice and credible external exit (`s-cybernetics-sty-fork-without-amnesia`).

## What is proved
1. **Captured Internal Voice Blindness (`internal_voice_blind_to_captured_degradation`):**
   Any internal voice judge reading solely through a coarse/captured equivalence `q : S → Q`
   assigns `same` outputs to `sBase` and `sDeg` whenever `q sBase = q sDeg`
   (`Becoming.Kernel.Modal.merged_reads_alike`), refuting every `q`-factored judge when true
   quality diverges (`Becoming.Kernel.Modal.merged_refutes_judge`).
2. **Inductive Partition Invariance (`inductive_partition_voice_invariance` &
   `captured_voice_trace_stays_silent`):**
   Every transition relation `R` preserving `q`-fibers keeps `q`-closed voice certificates
   inductively invariant across arbitrary finite paths (`FiberReach R`), so a captured voice
   trace starting from a healthy baseline remains certified silent even after entering a degraded
   state merged into `q sBase`.
3. **Credible External Exit vs. Monopoly / Blocked Exit:**
   - Under credible external exit (`0 < exitCap` and `inflow < baseDrain + exitCap`), constructive
     net drain `netGap := (baseDrain + exitCap) - inflow > 0` drives reserve to or below
     `threshold` in at most `exitTriggerSteps cfg := (initReserve - threshold + netGap - 1) / netGap`
     steps (`credible_exit_triggers_finite_step_correction`) and triggers any cumulative drain
     threshold `drainThreshold ≤ initReserve` (`credible_exit_reaches_drain_threshold`).
   - Under monopoly / blocked exit (`exitCap = 0` and `baseDrain ≤ inflow`), reserve never drops
     below `initReserve`, so `threshold < initReserve` leaves capture unchecked forever
     (`monopoly_blocked_exit_unchecked_forever`).
4. **Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`):**
   - `exit_voice_finite_prefix_never_certifies`: a finite quiet prefix up to horizon `T` matches a
     capture-bound failure trace, so any sound finite-prefix monitor returns `false` (undecided)
     on the capture-bound continuation (`Becoming.FinitePrefixFirewall`).
   - `exit_voice_mechanics_never_entails_value`: `ExitVoiceLaw` is
     `Becoming.EvaluativeIndependence.Independent` of normative priority `ExitVoiceNormative`,
     is constructively satisfiable, and therefore never entails any normative prescription.

## Limitations & Failure Walls
What is not proved: (1) empirical correspondence between any real community platform, model host,
or governance institution and this discrete `Nat` reserve/summary model is outside the proof
(Rule 2 correspondence boundary); (2) credible exit triggers a governance threshold only when
`inflow < baseDrain + exitCap` — if switching friction or lock-in reduces `exitCap` so that
`baseDrain + exitCap ≤ inflow`, or if actuation lag exceeds remaining reserve headroom below
`threshold`, exit fails to prevent ruin (examined empirically in
`experiments/institutional-dynamics-lab/` as `WALL_ID1_excess_friction`); (3) finite quiet
prefixes never certify eternal absence of capture (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`);
and (4) exit/voice mechanics never entail normative commitments (`独 ⊭`).
-/

namespace InstitutionalDynamics

namespace ExitVsVoiceFeedback

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## §1. Coarse / Captured Internal Voice & Inductive Partition Invariance -/

/-- Fiber equivalence induced by a coarse internal summary `q : S → Q`. -/
def FiberEq {S Q : Type} (q : S → Q) (s t : S) : Prop :=
  q s = q t

/-- Reflexive-transitive reachability along a transition relation `R : S → S → Prop`. -/
inductive FiberReach {S : Type} (R : S → S → Prop) : S → S → Prop where
  | refl (s : S) : FiberReach R s s
  | step {s m t : S} : R s m → FiberReach R m t → FiberReach R s t

/-- **Internal Voice Blindness (`internal_voice_blind_to_captured_degradation`):**
When an internal voice judge reads a state only through `q : S → Q`, and a healthy baseline
`sBase` and degraded/captured state `sDeg` satisfy `q sBase = q sDeg`:
(1) every judge reading both states assigns `same` to their true values;
(2) whenever true values differ (`¬ same (val sBase) (val sDeg)`), no judge reading solely
    through `q` can read `val` accurately at both states. -/
theorem internal_voice_blind_to_captured_degradation
    {S Q W V : Type} {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {q : S → Q} {val : S → V} {sBase sDeg : S} (hMerge : q sBase = q sDeg) :
    (∀ voice : Q → W,
      reads (voice (q sBase)) (val sBase) →
      reads (voice (q sDeg)) (val sDeg) →
      same (val sBase) (val sDeg)) ∧
    (¬ same (val sBase) (val sDeg) →
      ¬ ∃ voice : Q → W,
        ∀ u, (u = sBase ∨ u = sDeg) → reads (voice (q u)) (val u)) := by
  refine ⟨fun voice hb hd => merged_reads_alike hOne hMerge hb hd, ?_⟩
  intro hApart
  exact merged_refutes_judge (D := fun u => u = sBase ∨ u = sDeg)
    hOne (Or.inl rfl) (Or.inr rfl) hMerge hApart

/-- **Inductive Partition Invariance (`inductive_partition_voice_invariance`):**
Any transition relation `R` preserving `q`-fibers keeps every `FiberEq q`-closed voice
certificate `voiceCert` closed under `R` and invariant along arbitrary finite paths `FiberReach R`. -/
theorem inductive_partition_voice_invariance {S Q : Type} (q : S → Q)
    (R : S → S → Prop) (hPres : ∀ s t, R s t → q s = q t)
    (voiceCert : S → Prop) (hClosed : Closed (FiberEq q) voiceCert) :
    Closed R voiceCert ∧
    (∀ s t, FiberReach R s t → voiceCert s → voiceCert t) := by
  have hClosedR : Closed R voiceCert := closed_antitone_rel hPres hClosed
  have hReach : ∀ s t, FiberReach R s t → voiceCert s → voiceCert t := by
    intro s t hR
    induction hR with
    | refl _ => exact fun hs => hs
    | step hStep _ ih => exact fun hs => ih (hClosedR _ hs _ hStep)
  exact ⟨hClosedR, hReach⟩

/-- **Captured Voice Trace Stays Silent (`captured_voice_trace_stays_silent`):**
If `sBase` is healthy and passes a `FiberEq q`-closed `voiceCert`, and internal transitions `R`
preserve `q`-fibers while reaching `sDeg` with `¬ Healthy sDeg`, then `voiceCert sDeg` still
holds even though true health has failed. -/
theorem captured_voice_trace_stays_silent {S Q : Type} (q : S → Q)
    (R : S → S → Prop) (hPres : ∀ s t, R s t → q s = q t)
    (Healthy voiceCert : S → Prop) (hClosed : Closed (FiberEq q) voiceCert)
    {sBase sDeg : S} (hHealth : Healthy sBase) (hVoice : voiceCert sBase)
    (hReach : FiberReach R sBase sDeg) (hDegraded : ¬ Healthy sDeg) :
    Healthy sBase ∧ ¬ Healthy sDeg ∧ voiceCert sDeg :=
  ⟨hHealth, hDegraded, (inductive_partition_voice_invariance q R hPres voiceCert hClosed).2
    sBase sDeg hReach hVoice⟩

/-! ## §2. Credible External Exit vs. Monopoly / Blocked Exit -/

/-- Institutional reserve configuration for exit-vs-voice feedback. -/
structure ExitConfig where
  initReserve : Nat
  threshold : Nat
  inflow : Nat
  baseDrain : Nat
  exitCap : Nat

/-- Single-step reserve update under inflow and total drain. -/
def stepReserve (inflow drain r : Nat) : Nat :=
  r + inflow - drain

/-- Deterministic `t`-step reserve trajectory from `r0`. -/
def reserveTrace (inflow drain r0 : Nat) : Nat → Nat
  | 0 => r0
  | t + 1 => stepReserve inflow drain (reserveTrace inflow drain r0 t)

/-- Response trigger predicate: reserve has fallen to or below `threshold`. -/
def ResponseTriggered (reserve threshold : Nat) : Prop :=
  reserve ≤ threshold

/-- Cumulative drain reached predicate: `drainThreshold ≤ initReserve - reserve`. -/
def DrainThresholdReached (initReserve reserve drainThreshold : Nat) : Prop :=
  drainThreshold ≤ initReserve - reserve

/-- Net exit-induced drain gap when `exitCap` is active. -/
def netExitGap (cfg : ExitConfig) : Nat :=
  (cfg.baseDrain + cfg.exitCap) - cfg.inflow

/-- Constructive ceiling steps needed for net drain `netExitGap cfg` to push reserve to
`cfg.threshold`. -/
def exitTriggerSteps (cfg : ExitConfig) : Nat :=
  (cfg.initReserve - cfg.threshold + netExitGap cfg - 1) / netExitGap cfg

theorem stepReserve_sub_of_le {inflow drain : Nat} (hLe : inflow ≤ drain) (r : Nat) :
    stepReserve inflow drain r = r - (drain - inflow) :=
  have hDecomp : drain = inflow + (drain - inflow) := (Naturals.add_sub_of_le hLe).symm
  (congrArg (fun d => r + inflow - d) hDecomp).trans
    ((Naturals.sub_sub (r + inflow) inflow (drain - inflow)).symm.trans
      (congrArg (· - (drain - inflow)) (Naturals.add_sub_cancel r inflow)))

theorem reserveTrace_eq_sub {inflow drain r0 : Nat} (hLe : inflow ≤ drain) :
    ∀ t : Nat, reserveTrace inflow drain r0 t = r0 - t * (drain - inflow)
  | 0 => (congrArg (r0 - ·) (Nat.zero_mul (drain - inflow))).symm
  | t + 1 => by
    have ih : reserveTrace inflow drain r0 t = r0 - t * (drain - inflow) :=
      reserveTrace_eq_sub (r0 := r0) hLe t
    show stepReserve inflow drain (reserveTrace inflow drain r0 t) =
      r0 - (t + 1) * (drain - inflow)
    rw [stepReserve_sub_of_le hLe, ih, Naturals.sub_sub,
        (Nat.succ_mul t (drain - inflow)).symm]

theorem sub_le_of_sub_le {r0 threshold s : Nat} (h : r0 - threshold ≤ s) :
    r0 - s ≤ threshold := by
  have h1 : r0 ≤ threshold + (r0 - threshold) := CoreHelpers.le_add_sub_self_nat r0 threshold
  have h2 : r0 ≤ threshold + s := Nat.le_trans h1 (Nat.add_le_add_left h threshold)
  exact Naturals.sub_le_of_le_add (Nat.add_comm threshold s ▸ h2)

theorem stepReserve_ge_of_le {inflow drain : Nat} (hStab : drain ≤ inflow) (r : Nat) :
    r ≤ stepReserve inflow drain r := by
  have h1 : drain + r ≤ r + inflow := Nat.add_comm r drain ▸ Nat.add_le_add_left hStab r
  exact Naturals.le_sub_of_add_le h1

theorem reserveTrace_ge_init {inflow drain r0 : Nat} (hStab : drain ≤ inflow) :
    ∀ t : Nat, r0 ≤ reserveTrace inflow drain r0 t
  | 0 => Nat.le_refl r0
  | t + 1 => Nat.le_trans (reserveTrace_ge_init hStab t) (stepReserve_ge_of_le hStab _)

theorem netExitGap_pos {cfg : ExitConfig} (hNet : cfg.inflow < cfg.baseDrain + cfg.exitCap) :
    0 < netExitGap cfg := by
  have h1 : cfg.inflow + 1 ≤ cfg.baseDrain + cfg.exitCap := hNet
  exact Naturals.le_sub_of_add_le h1

theorem sub_self_sub_ge {r0 s d : Nat} (hd : d ≤ r0) (hs : d ≤ s) :
    d ≤ r0 - (r0 - s) := by
  match Nat.lt_or_ge r0 s with
  | .inl hlt =>
    have hz : r0 - s = 0 := sub_eq_zero_of_le (Nat.le_of_lt hlt)
    rw [hz]
    exact hd
  | .inr hge =>
    have hSubLe : r0 - s ≤ r0 := Naturals.sub_le_of_le_add (Nat.le_add_left r0 s)
    have hEq : r0 - (r0 - s) = s := by
      apply add_right_cancel (r0 - s)
      exact (Naturals.sub_add_cancel hSubLe).trans (Naturals.add_sub_of_le hge).symm
    rw [hEq]
    exact hs

/-- **Credible External Exit Triggers Finite-Step Correction (`credible_exit_triggers_finite_step_correction`):**
Whenever credible exit makes total drain exceed inflow (`inflow < baseDrain + exitCap`),
in at most `T := exitTriggerSteps cfg` steps the reserve falls to or below `cfg.threshold`,
triggering the governance correction response; and `T` is sharp (for every `t < T`, reserve
remains strictly above `cfg.threshold`). -/
theorem credible_exit_triggers_finite_step_correction (cfg : ExitConfig)
    (hExitPos : 0 < cfg.exitCap) (hNet : cfg.inflow < cfg.baseDrain + cfg.exitCap) :
    0 < cfg.exitCap ∧
    ResponseTriggered
      (reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve (exitTriggerSteps cfg))
      cfg.threshold ∧
    (∀ t : Nat, t < exitTriggerSteps cfg →
      cfg.threshold < reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve t) := by
  have hGapPos : 0 < netExitGap cfg := netExitGap_pos hNet
  have hLe : cfg.inflow ≤ cfg.baseDrain + cfg.exitCap := Nat.le_of_lt hNet
  let T := exitTriggerSteps cfg
  have hNotLt : ¬ T * netExitGap cfg < cfg.initReserve - cfg.threshold := fun hLt =>
    Nat.lt_irrefl T ((CoreHelpers.lt_ceil_div_iff hGapPos T (cfg.initReserve - cfg.threshold)).mp hLt)
  have hGe : cfg.initReserve - cfg.threshold ≤ T * netExitGap cfg := Nat.ge_of_not_lt hNotLt
  have hTraceT : reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve T =
      cfg.initReserve - T * netExitGap cfg := reserveTrace_eq_sub hLe T
  have hTrig : ResponseTriggered
      (reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve T) cfg.threshold := by
    show reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve T ≤ cfg.threshold
    rw [hTraceT]
    exact sub_le_of_sub_le hGe
  have hSharp : ∀ t : Nat, t < T →
      cfg.threshold < reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve t := by
    intro t ht
    have hProdLt : t * netExitGap cfg < cfg.initReserve - cfg.threshold :=
      (CoreHelpers.lt_ceil_div_iff hGapPos t (cfg.initReserve - cfg.threshold)).mpr ht
    have hPosDiff : 0 < cfg.initReserve - cfg.threshold :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) hProdLt
    have hThreshLe : cfg.threshold ≤ cfg.initReserve := by
      match Nat.lt_or_ge cfg.initReserve cfg.threshold with
      | .inl hlt =>
        have hz : cfg.initReserve - cfg.threshold = 0 := sub_eq_zero_of_le (Nat.le_of_lt hlt)
        exact absurd (hz ▸ hPosDiff) (Nat.lt_irrefl 0)
      | .inr hge => exact hge
    have hSum : cfg.threshold + (t * netExitGap cfg + 1) ≤ cfg.initReserve := by
      calc cfg.threshold + (t * netExitGap cfg + 1)
          ≤ cfg.threshold + (cfg.initReserve - cfg.threshold) := Nat.add_le_add_left hProdLt cfg.threshold
        _ = cfg.initReserve := Naturals.add_sub_of_le hThreshLe
    have hEq : t * netExitGap cfg + (cfg.threshold + 1) =
        cfg.threshold + (t * netExitGap cfg + 1) := by
      rw [Nat.add_comm (t * netExitGap cfg) (cfg.threshold + 1), Nat.add_assoc,
          Nat.add_comm 1 (t * netExitGap cfg)]
    have hTrace_t : reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve t =
        cfg.initReserve - t * netExitGap cfg := reserveTrace_eq_sub hLe t
    rw [hTrace_t]
    exact Naturals.le_sub_of_add_le (hEq.symm ▸ hSum)
  exact ⟨hExitPos, hTrig, hSharp⟩

/-- **Drain Threshold Formulation (`credible_exit_reaches_drain_threshold`):**
For any `drainThreshold ≤ cfg.initReserve`, whenever `drainThreshold ≤ t * netExitGap cfg`
(in particular at `t := (drainThreshold + netExitGap cfg - 1) / netExitGap cfg`), cumulative
drain reaches `drainThreshold`, triggering the correction response. -/
theorem credible_exit_reaches_drain_threshold (cfg : ExitConfig)
    (hNet : cfg.inflow < cfg.baseDrain + cfg.exitCap)
    {drainThreshold : Nat} (hInit : drainThreshold ≤ cfg.initReserve) :
    let tReq := (drainThreshold + netExitGap cfg - 1) / netExitGap cfg
    DrainThresholdReached cfg.initReserve
      (reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve tReq)
      drainThreshold := by
  intro tReq
  have hGapPos : 0 < netExitGap cfg := netExitGap_pos hNet
  have hLe : cfg.inflow ≤ cfg.baseDrain + cfg.exitCap := Nat.le_of_lt hNet
  have hNotLt : ¬ tReq * netExitGap cfg < drainThreshold := fun hLt =>
    Nat.lt_irrefl tReq ((CoreHelpers.lt_ceil_div_iff hGapPos tReq drainThreshold).mp hLt)
  have hGe : drainThreshold ≤ tReq * netExitGap cfg := Nat.ge_of_not_lt hNotLt
  show drainThreshold ≤
      cfg.initReserve - reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve tReq
  rw [reserveTrace_eq_sub hLe tReq]
  exact sub_self_sub_ge hInit hGe

/-- **Monopoly / Blocked Exit Leaves Capture Unchecked Forever (`monopoly_blocked_exit_unchecked_forever`):**
When exit is blocked (`cfg.exitCap = 0`) and baseline drain stays within inflow (`cfg.baseDrain ≤ cfg.inflow`)
while `cfg.threshold < cfg.initReserve`, reserve never drops to `cfg.threshold` at any step `t : Nat`,
and a `q`-closed internal voice certificate remains invariant along any `q`-preserving internal trajectory. -/
theorem monopoly_blocked_exit_unchecked_forever (cfg : ExitConfig)
    (hBlocked : cfg.exitCap = 0) (hStab : cfg.baseDrain ≤ cfg.inflow)
    (hAbove : cfg.threshold < cfg.initReserve) :
    (∀ t : Nat, ¬ ResponseTriggered
      (reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve t)
      cfg.threshold) ∧
    (∀ {S Q : Type} (q : S → Q) (R : S → S → Prop)
      (_ : ∀ s t, R s t → q s = q t) (voiceCert : S → Prop),
      Closed (FiberEq q) voiceCert →
      ∀ sBase sDeg, FiberReach R sBase sDeg → voiceCert sBase → voiceCert sDeg) := by
  have hDrainStab : cfg.baseDrain + cfg.exitCap ≤ cfg.inflow := by
    rw [hBlocked, Nat.add_zero]
    exact hStab
  have hNever : ∀ t : Nat, ¬ ResponseTriggered
      (reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve t)
      cfg.threshold := by
    intro t hTrig
    have hGe := reserveTrace_ge_init (r0 := cfg.initReserve) hDrainStab t
    exact Nat.not_le_of_lt hAbove (Nat.le_trans hGe hTrig)
  have hVoice : ∀ {S Q : Type} (q : S → Q) (R : S → S → Prop)
      (_ : ∀ s t, R s t → q s = q t) (voiceCert : S → Prop),
      Closed (FiberEq q) voiceCert →
      ∀ sBase sDeg, FiberReach R sBase sDeg → voiceCert sBase → voiceCert sDeg :=
    fun q R hPres voiceCert hClosed sBase sDeg hReach hBase =>
      (inductive_partition_voice_invariance q R hPres voiceCert hClosed).2 sBase sDeg hReach hBase
  exact ⟨hNever, hVoice⟩

/-! ## §3. Non-Entailment Walls: `验 ⊭` and `独 ⊭` -/

/-- Length-`T` prefix of an observation stream `tr : Nat → Q`. -/
def voicePrefix {Q : Type} : Nat → (Nat → Q) → List Q
  | 0, _ => []
  | T + 1, tr => tr T :: voicePrefix T tr

/-- Trace that stays at baseline `good` for `< T` and switches to captured/degraded `bad` from `T`. -/
def captureTurnTrace {S : Type} (good bad : S) (T : Nat) (t : Nat) : S :=
  if t < T then good else bad

theorem captureTurnTrace_prefix_agrees {S Q : Type} (q : S → Q) (good bad : S) (T : Nat)
    (hMerge : q good = q bad) :
    ∀ k : Nat, voicePrefix k (fun _ => q good) =
      voicePrefix k (fun t => q (captureTurnTrace good bad T t))
  | 0 => rfl
  | k + 1 => by
    have hHead : q good = q (captureTurnTrace good bad T k) := by
      dsimp [captureTurnTrace]
      cases Nat.decLt k T with
      | isTrue hlt => rw [if_pos hlt]
      | isFalse hge => rw [if_neg hge]; exact hMerge
    have hTail := captureTurnTrace_prefix_agrees q good bad T hMerge k
    exact (congrArg (fun x => x :: voicePrefix k (fun _ => q good)) hHead).trans
      (congrArg (q (captureTurnTrace good bad T k) :: ·) hTail)

/-- **Non-Entailment 1 (`验 ⊭`, `exit_voice_finite_prefix_never_certifies`):**
For any horizon `T`, any `good`/`bad` state pair merged by internal summary `q` (`q good = q bad`)
where `Healthy good` and `¬ Healthy bad`, any sound finite-prefix Boolean refuter reading
`voicePrefix T` returns `false` (undecided) on the capture-bound continuation `captureTurnTrace`,
and `captureTurnTrace` is not eternally healthy (`Becoming.FinitePrefixFirewall`). -/
theorem exit_voice_finite_prefix_never_certifies {S Q : Type} (q : S → Q)
    (Healthy : S → Prop) (good bad : S)
    (hGood : Healthy good) (hBad : ¬ Healthy bad) (hMerge : q good = q bad)
    (T : Nat) (refutes : List Q → Bool)
    (hSound : ∀ tr : Nat → S, (∀ t, Healthy (tr t)) →
      refutes (voicePrefix T (fun t => q (tr t))) = false) :
    refutes (voicePrefix T (fun t => q (captureTurnTrace good bad T t))) = false ∧
    ¬ (∀ t, Healthy (captureTurnTrace good bad T t)) := by
  have hPass : refutes (voicePrefix T (fun t => q (captureTurnTrace good bad T t))) = false :=
    FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      (prefixOf := fun k (tr : Nat → S) => voicePrefix k (fun t => q (tr t)))
      T (TailProp := fun tr : Nat → S => ∀ t, Healthy (tr t))
      (tGood := fun _ => good) (tBad := captureTurnTrace good bad T)
      (captureTurnTrace_prefix_agrees q good bad T hMerge T)
      (fun _ => hGood) refutes hSound
  have hNotEternal : ¬ (∀ t, Healthy (captureTurnTrace good bad T t)) := by
    intro hAll
    have hAtT := hAll T
    dsimp [captureTurnTrace] at hAtT
    rw [if_neg (Nat.lt_irrefl T)] at hAtT
    exact hBad hAtT
  exact ⟨hPass, hNotEternal⟩

/-- Evaluative orientation parameter for exit/voice governance choices (`独 ⊭`). -/
structure ExitVoiceValue where
  preferLoyaltyOverExit : Bool
  protectExitChannel : Bool

/-- Mechanical exit-vs-voice dynamical law (independent of `ExitVoiceValue`). -/
def ExitVoiceMechanicsLaw (cfg : ExitConfig) (_ : ExitVoiceValue) : Prop :=
  0 < cfg.exitCap ∧
  cfg.inflow < cfg.baseDrain + cfg.exitCap ∧
  ResponseTriggered
    (reserveTrace cfg.inflow (cfg.baseDrain + cfg.exitCap) cfg.initReserve (exitTriggerSteps cfg))
    cfg.threshold

/-- Normative prescription target: obligates loyalty preservation over exit. -/
def ExitVoiceNormativeTarget (_ : ExitConfig) (v : ExitVoiceValue) : Prop :=
  v.preferLoyaltyOverExit = true ∧ v.protectExitChannel = true

/-- Concrete exit-capable dynamical witness configuration. -/
def exitVoiceWitnessCfg : ExitConfig :=
  { initReserve := 10, threshold := 4, inflow := 2, baseDrain := 2, exitCap := 2 }

theorem exitVoiceWitnessCfg_satisfies (v : ExitVoiceValue) :
    ExitVoiceMechanicsLaw exitVoiceWitnessCfg v := by
  have hExitPos : 0 < exitVoiceWitnessCfg.exitCap := Nat.succ_pos 1
  have hNet : exitVoiceWitnessCfg.inflow <
      exitVoiceWitnessCfg.baseDrain + exitVoiceWitnessCfg.exitCap :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
  exact ⟨hExitPos, hNet,
    (credible_exit_triggers_finite_step_correction exitVoiceWitnessCfg hExitPos hNet).2.1⟩

/-- **Non-Entailment 2 (`独 ⊭`, `exit_voice_mechanics_never_entails_value`):**
`ExitVoiceMechanicsLaw` is `Becoming.EvaluativeIndependence.Independent` of `ExitVoiceValue`,
is constructively satisfiable, and never entails `ExitVoiceNormativeTarget`. -/
theorem exit_voice_mechanics_never_entails_value :
    EvaluativeIndependence.Independent ExitVoiceMechanicsLaw ∧
    ¬ (∀ cfg v, ExitVoiceMechanicsLaw cfg v → ExitVoiceNormativeTarget cfg v) := by
  have hInd : EvaluativeIndependence.Independent ExitVoiceMechanicsLaw := fun _ _ _ h => h
  have hSat : ExitVoiceMechanicsLaw exitVoiceWitnessCfg ⟨true, true⟩ :=
    exitVoiceWitnessCfg_satisfies ⟨true, true⟩
  have hNot : ¬ (∀ cfg v, ExitVoiceMechanicsLaw cfg v → ExitVoiceNormativeTarget cfg v) :=
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := ExitVoiceNormativeTarget) hSat (v₀ := ⟨false, true⟩)
      (fun h => Bool.noConfusion h.1)
  exact ⟨hInd, hNot⟩

end ExitVsVoiceFeedback

end InstitutionalDynamics
