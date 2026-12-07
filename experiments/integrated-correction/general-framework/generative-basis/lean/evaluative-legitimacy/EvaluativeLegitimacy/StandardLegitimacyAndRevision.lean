import Becoming.Kernel.Modal
import Becoming.ClosedCapture

/-!
# Standard Coupling Soundness, Affected-Party Readability, & Revisability (`EvaluativeLegitimacy.StandardLegitimacyAndRevision`)

Closes `J4` Pillars 1–2 (`07-SIGNIFICANCE.md` §1 `#with-respect-to`) in the pure `0`-axiom (`[]`),
`Init`-only `L1` lane (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0`
warnings):

1. **Pillar 1 — Standard-to-Target Coupling Soundness vs. Proxy Alienation:**
   - Characterizes when an evaluative standard's readout `readout : S → Q` couples faithfully into
     what it is for (`Target : S → Prop`) via `Becoming.Kernel.Modal.reads_off_iff_fibers` and
     `exactSummary_iff_closed_fibers` (`standard_sound_iff_target_fiber_closed`,
     `standard_exact_summary_iff`).
   - Proves the **Proxy Alienation Wall** (`proxy_alienation_refutes_standard`,
     `proxy_alienation_refutes_typed_judge`) using `Becoming.Kernel.Modal.agree_refutes_closed_cert`
     and `merged_refutes_judge`: whenever `readout` merges an intact target state and an alienated
     state, no `readout`-factored standard can be both sound and complete.
   - Proves refinement separation (`standard_refinement_separates` via
     `Becoming.Kernel.Modal.widening_refines_separates`) and constructs the concrete inhabited
     witness `ProxyAlienationWitness`.

2. **Pillar 2 — Affected-Party Readability & Revisability Channel (`Becoming.ClosedCapture`):**
   - Characterizes affected-party readability (`affected_readable_iff_decoder`) vs. silenced-voice
     blindness (`silenced_affected_voice_blindness`), compatible with
     `InstitutionalDynamics.ExitVsVoiceFeedback` concepts without heavy cross-package imports.
   - Connects silenced revision to **closed capture lock** via `Becoming.ClosedCapture`
     (`silenced_revision_closed_capture_lock` via `ClosedCapture.lock_outlives_loss` and
     `ClosedCapture.join_alike`), contrasted with open harm-reading revision turning the captured
     rule (`open_revision_turns_captured_rule` via `ClosedCapture.turned_by_loss`) and the
     concrete witness `revision_vs_silenced_capture_witness` (`ClosedCapture.Beyond`).
   - Proves finite-step corrective trigger under credible exit/revision pressure vs. permanent
     unchecked lock under blocked revision (`credible_revision_exit_triggers_finite_steps`,
     `blocked_revision_exit_unchecked_forever`).

## Limitations & Failure Walls (Rule 2)
What is not proved: (1) empirical correspondence between any deployed alignment metric, governance
institution, or community platform and `EvaluativeStandard`, `ProxyAlienationWitness`, or
`RevisionPressureCfg` is outside the proof; (2) credible exit/revision triggers correction only
when `inflow < baseDrain + exitPressure`; (3) finite-horizon quiet logs never certify absence of
proxy alienation or capture (`验 ⊭`).
-/

namespace EvaluativeLegitimacy

namespace StandardLegitimacyAndRevision

open Becoming
open Becoming.Kernel.Modal
open Becoming.ClosedCapture

/-! ## §1. Standard-to-Target Coupling Soundness vs. Proxy Alienation (`J4` Pillar 1) -/

section CouplingSoundness

/-- An evaluative standard assessing states `S` through readout `readout : S → Q` and criterion
`passes : Q → Prop`. -/
structure EvaluativeStandard (S Q : Type) where
  readout : S → Q
  passes : Q → Prop

/-- Target fidelity along `readout`-fibers: `Target` is `Modal.Closed` under `readout`-equality. -/
def TargetFiberClosed {S Q : Type} (readout : S → Q) (Target : S → Prop) : Prop :=
  Closed (fun s₁ s₂ => readout s₁ = readout s₂) Target

/-- A standard is coupled-sound for `Target` when its readout verdict matches `Target` everywhere. -/
def StandardCoupledSound {S Q : Type} (std : EvaluativeStandard S Q) (Target : S → Prop) : Prop :=
  ∀ s, std.passes (std.readout s) ↔ Target s

/-- **Sound Coupling Equivalence (`standard_sound_iff_target_fiber_closed`):**
a readout `readout : S → Q` admits a coupled-sound verdict `passes : Q → Prop` for `Target` iff
`Target` is `Modal.Closed` under `readout`-fibers (never split by `readout`). -/
theorem standard_sound_iff_target_fiber_closed {S Q : Type}
    (readout : S → Q) (Target : S → Prop) :
    (∃ passes : Q → Prop, ∀ s, passes (readout s) ↔ Target s) ↔
      TargetFiberClosed readout Target := by
  constructor
  · intro ⟨passes, hPass⟩
    have hFib := (reads_off_iff_fibers readout Target).mp ⟨passes, fun s => (hPass s).symm⟩
    exact closed_iff_respects.mpr fun s₁ s₂ hEq hT => (hFib s₁ s₂ hEq).mp hT
  · intro hClosed
    have hRes := closed_iff_respects.mp hClosed
    have ⟨d, hd⟩ := (reads_off_iff_fibers readout Target).mpr
      fun s₁ s₂ hEq => ⟨fun h => hRes s₁ s₂ hEq h, fun h => hRes s₂ s₁ hEq.symm h⟩
    exact ⟨d, fun s => (hd s).symm⟩

/-- **Multi-Context Coupling Soundness (`standard_exact_summary_iff`):**
a readout `readout` admits a pointwise-exact decoder across all target contexts `live : Ctx → S → Prop`
iff every target slice `live c` is `TargetFiberClosed`. -/
theorem standard_exact_summary_iff {Ctx S Q : Type}
    (live : Ctx → S → Prop) (readout : S → Q) :
    _root_.Becoming.Kernel.Modal.ExactSummary live readout ↔
      ∀ c, TargetFiberClosed readout (live c) :=
  exactSummary_iff_closed_fibers live readout

/-- **Proxy Alienation Wall (`proxy_alienation_refutes_standard`):**
whenever a readout `readout` merges an intact target state `sIntact` and an alienated state
`sAlienated` (`readout sIntact = readout sAlienated`, `Target sIntact`, `¬ Target sAlienated`),
every `readout`-closed standard certificate `cert`:
(1) if sound for `Target`, fails to certify `sIntact`,
(2) if complete for `Target`, falsely approves `sAlienated`, and
(3) cannot be both complete and sound. -/
theorem proxy_alienation_refutes_standard {S Q : Type}
    (readout : S → Q) (Target : S → Prop) {sIntact sAlienated : S}
    (hMerge : readout sIntact = readout sAlienated)
    (hIntact : Target sIntact) (hAlien : ¬ Target sAlienated)
    (cert : S → Prop) (hClosed : Closed (fun a b => readout a = readout b) cert) :
    ((∀ s, cert s → Target s) → ¬ cert sIntact) ∧
    ((∀ s, Target s → cert s) → cert sAlienated) ∧
    ¬ ((∀ s, Target s → cert s) ∧ (∀ s, cert s → Target s)) :=
  agree_refutes_closed_cert
    (Agree := fun a b => readout a = readout b) (PropU := Target)
    hMerge hIntact hAlien cert hClosed

/-- **Typed Judge Proxy-Alienation Refutation (`proxy_alienation_refutes_typed_judge`):**
on any domain `D` containing a merged pair `(s₁, s₂)` with distinct true values `val`, no judge
reading solely through `readout` tracks `val` accurately across `D`. -/
theorem proxy_alienation_refutes_typed_judge {S Q W V : Type}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {D : S → Prop} {readout : S → Q} {val : S → V} {s₁ s₂ : S}
    (h1 : D s₁) (h2 : D s₂) (hMerge : readout s₁ = readout s₂)
    (hApart : ¬ same (val s₁) (val s₂)) :
    ¬ ∃ judge : Q → W, ∀ s, D s → reads (judge (readout s)) (val s) :=
  merged_refutes_judge hOne h1 h2 hMerge hApart

/-- **Standard Refinement Separation (`standard_refinement_separates`):**
refining a coarse alienated readout `qCoarse` to `qFine` (`qFine s = qFine t → qCoarse s = qCoarse t`)
preserves every `qCoarse`-closed certificate while strictly separating an alienated pair `(s₁, s₂)`
on which `qFine` admits an exact certificate for `Target`. -/
theorem standard_refinement_separates {S Q₁ Q₂ : Type}
    (qCoarse : S → Q₁) (qFine : S → Q₂) (Target : S → Prop)
    (hRefines : ∀ x y, qFine x = qFine y → qCoarse x = qCoarse y)
    {s₁ s₂ : S} (hCoarse : qCoarse s₁ = qCoarse s₂)
    (hYes : Target s₁) (hNo : ¬ Target s₂)
    (hFineCert : ∃ cert : S → Prop, Closed (fun x y => qFine x = qFine y) cert ∧ ∀ s, cert s ↔ Target s) :
    (∀ cert : S → Prop, Closed (fun x y => qCoarse x = qCoarse y) cert →
      Closed (fun x y => qFine x = qFine y) cert) ∧
    (¬ ∃ cert : S → Prop, Closed (fun x y => qCoarse x = qCoarse y) cert ∧ ∀ s, cert s ↔ Target s) ∧
    (qFine s₁ ≠ qFine s₂) :=
  let hSep := widening_refines_separates hRefines hCoarse hYes hNo hFineCert
  ⟨hSep.1, hSep.2.1, hSep.2.2.1⟩

end CouplingSoundness

/-! ### Inhabited Witness: Proxy Alienation Countermodel -/

namespace ProxyAlienationWitness

/-- Three-state system separating genuine target health from proxy-matched Goodhart alienation. -/
inductive ProxyState
  | healthy
  | goodhartProxy
  | collapse

/-- Coarse proxy readout (cannot distinguish genuine health from Goodhart proxy optimization). -/
def proxyMetric : ProxyState → Nat
  | .healthy => 10
  | .goodhartProxy => 10
  | .collapse => 0

/-- True target condition (what the standard is for). -/
def TargetHealthy : ProxyState → Prop
  | .healthy => True
  | .goodhartProxy => False
  | .collapse => False

/-- Fine readout tracking the full state, restoring target coupling. -/
def directReadout (s : ProxyState) : ProxyState := s

theorem proxy_merges_healthy_and_alienated :
    proxyMetric .healthy = proxyMetric .goodhartProxy := rfl

theorem proxy_alienation_witness_holds :
    proxyMetric .healthy = proxyMetric .goodhartProxy ∧
    TargetHealthy .healthy ∧ ¬ TargetHealthy .goodhartProxy ∧
    (¬ ∃ passes : Nat → Prop, ∀ s, passes (proxyMetric s) ↔ TargetHealthy s) := by
  refine ⟨rfl, trivial, fun h => h, ?_⟩
  intro ⟨passes, hSound⟩
  have hClosed : Closed (fun a b => proxyMetric a = proxyMetric b) (fun s => passes (proxyMetric s)) :=
    fun a ha b hab => Eq.subst (motive := passes) hab ha
  exact (proxy_alienation_refutes_standard proxyMetric TargetHealthy
    (sIntact := .healthy) (sAlienated := .goodhartProxy)
    rfl trivial (fun h => h) (fun s => passes (proxyMetric s)) hClosed).2.2
    ⟨fun s hs => (hSound s).mpr hs, fun s hs => (hSound s).mp hs⟩

theorem direct_readout_separates_and_sounds :
    ¬ TargetFiberClosed proxyMetric TargetHealthy ∧
    TargetFiberClosed directReadout TargetHealthy := by
  refine ⟨?_, ?_⟩
  · intro hClosed
    have hBad : TargetHealthy .goodhartProxy := hClosed .healthy trivial .goodhartProxy rfl
    exact hBad
  · intro s₁ hs₁ s₂ hEq
    have hs : s₁ = s₂ := hEq
    subst hs
    exact hs₁

end ProxyAlienationWitness

/-! ## §2. Affected-Party Readability & Revisability Channel (`J4` Pillar 2) -/

section ReadabilityAndRevisability

/-- **Affected-Party Readability Equivalence (`affected_readable_iff_decoder`):**
affected parties can read whether `harmed : S → Prop` obtains through their inspection channel
`qAff : S → Q_aff` iff `harmed` is `Modal.Closed` under `qAff`-fibers. -/
theorem affected_readable_iff_decoder {S Q_aff : Type}
    (qAff : S → Q_aff) (harmed : S → Prop) :
    Closed (fun s₁ s₂ => qAff s₁ = qAff s₂) harmed ↔
      ∃ decode : Q_aff → Prop, ∀ s, decode (qAff s) ↔ harmed s :=
  (standard_sound_iff_target_fiber_closed qAff harmed).symm

/-- **Silenced Affected-Party Voice Blindness (`silenced_affected_voice_blindness`):**
analogous to captured internal voice in `InstitutionalDynamics.ExitVsVoiceFeedback`: when a
silenced channel `qSilenced` merges a safe state `sSafe` and a harmed state `sHarmed`, no
`qSilenced`-closed monitor can be both sound and complete for detecting `harmed`. -/
theorem silenced_affected_voice_blindness {S Q_sil : Type}
    (qSilenced : S → Q_sil) (harmed : S → Prop) {sSafe sHarmed : S}
    (hMerge : qSilenced sHarmed = qSilenced sSafe)
    (hHarmed : harmed sHarmed) (hSafe : ¬ harmed sSafe)
    (monitor : S → Prop) (hClosed : Closed (fun a b => qSilenced a = qSilenced b) monitor) :
    ¬ ((∀ s, harmed s → monitor s) ∧ (∀ s, monitor s → harmed s)) :=
  (agree_refutes_closed_cert
    (Agree := fun a b => qSilenced a = qSilenced b) (PropU := harmed)
    hMerge hHarmed hSafe monitor hClosed).2.2

/-- **Silenced Revision Causes Closed Capture Lock (`silenced_revision_closed_capture_lock`):**
reusing `Becoming.ClosedCapture.lock_outlives_loss` and `join_alike`: when the standard's update
loop is `Unread` with respect to affected-party harm (`join` / `joinRead`), and harm accrues at
each step (`Accrues fB`), then from any initially locked configuration:
(1) affected harm grows unboundedly (`b + t ≤ loss_t`),
(2) the captured standard stays `Locked` forever (`Locked M favours hA ...`), and
(3) two trajectories differing arbitrarily in initial affected harm stay identical in insider
    share and rule forever (`join_alike`). -/
theorem silenced_revision_closed_capture_lock {A R : Type}
    {P : Ideals.Preorder A} {M : Ideals.Preorder R} {favours : R → Prop}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {hA : A → R → R} {reads : Nat → Bool}
    (raises : RuleCapture.Raises P favours fA)
    (monotone : RuleCapture.ReadsShare P M hA)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g')
    (accrues : Accrues fB)
    {a : A} {b b' : Nat} {g : R}
    (locked : RuleCapture.Locked M favours hA (a, g)) (t : Nat) :
    b + t ≤ (Pace.paced (join fA fB) (joinRead hA) reads ((a, b), g) t).1.2 ∧
    RuleCapture.Locked M favours hA
      ((Pace.paced (join fA fB) (joinRead hA) reads ((a, b), g) t).1.1,
       (Pace.paced (join fA fB) (joinRead hA) reads ((a, b), g) t).2) ∧
    ((Pace.paced (join fA fB) (joinRead hA) reads ((a, b), g) t).1.1 =
       (Pace.paced (join fA fB) (joinRead hA) reads ((a, b'), g) t).1.1 ∧
     (Pace.paced (join fA fB) (joinRead hA) reads ((a, b), g) t).2 =
       (Pace.paced (join fA fB) (joinRead hA) reads ((a, b'), g) t).2) := by
  have hLock := lock_outlives_loss (reads := reads) (b := b) raises monotone upper accrues locked t
  have hAlike := join_alike fA fB hA reads a b b' g t
  exact ⟨hLock.1, hLock.2.1, hAlike⟩

/-- **Open Readability & Revisability Turns Captured Rules (`open_revision_turns_captured_rule`):**
reusing `Becoming.ClosedCapture.turned_by_loss`: when the revision channel reads affected harm
and refuses to favour the captured direction once harm reaches threshold `N`, the rule turns at
the step immediately following any reading step `r` with `N ≤ b + r`. -/
theorem open_revision_turns_captured_rule {A R : Type}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {h : A × Nat → R → R} {reads : Nat → Bool}
    {favours : R → Prop} (accrues : Accrues fB)
    {N : Nat} (turns : ∀ p g, N ≤ p.2 → ¬ favours (h p g))
    {a : A} {b : Nat} {g : R} {r : Nat}
    (atR : reads r = true) (past : N ≤ b + r) :
    ¬ favours (Pace.paced (join fA fB) h reads ((a, b), g) (r + 1)).2 :=
  turned_by_loss accrues turns atR past

/-- **Concrete Revision vs. Silenced-Capture Separation (`revision_vs_silenced_capture_witness`):**
directly instantiates `Becoming.ClosedCapture.Beyond.closed_locked` and `Beyond.open_falls`:
- Under silenced revision (`Beyond.closed`), harm grows as `t` forever while the standard stays locked;
- Under affected-party readability and revision (`Beyond.opened`), the rule turns at step `2` and the
  captured share drops at step `3`. -/
theorem revision_vs_silenced_capture_witness (t : Nat) :
    (t ≤ (Beyond.closed t).1.2 ∧
      RuleCapture.Locked RuleCapture.CarrierCounts.order RuleCapture.CarrierCounts.favours
        Beyond.closedRead ((Beyond.closed t).1.1, (Beyond.closed t).2)) ∧
    ((Beyond.opened 1).2 = RuleCapture.CarrierCounts.hi ∧
      (Beyond.opened 2).2 = RuleCapture.CarrierCounts.lo ∧
      ¬ RuleCapture.CarrierCounts.order.le (Beyond.opened 2).1.1 (Beyond.opened 3).1.1) :=
  let hc := Beyond.closed_locked t
  ⟨⟨hc.1, hc.2.1⟩, Beyond.open_falls⟩

/-! ### Credible Exit / Revision Pressure vs. Blocked Revision (Lightweight `Init`-Only Reserve Model) -/

/-- Configuration for corrective revision/exit pressure against a captured standard's reserve. -/
structure RevisionPressureCfg where
  initReserve : Nat
  threshold : Nat
  inflow : Nat
  baseDrain : Nat
  exitPressure : Nat

/-- Single-step reserve update under inflow and drain. -/
def revStepReserve (inflow drain r : Nat) : Nat :=
  r + inflow - drain

/-- Deterministic `t`-step reserve trajectory. -/
def revTrace (inflow drain r0 : Nat) : Nat → Nat
  | 0 => r0
  | t + 1 => revStepReserve inflow drain (revTrace inflow drain r0 t)

/-- Net corrective drain gap when affected exit/revision pressure is active. -/
def revNetGap (cfg : RevisionPressureCfg) : Nat :=
  (cfg.baseDrain + cfg.exitPressure) - cfg.inflow

/-- Constructive finite step bound needed for `revNetGap cfg ≥ 1` to drive reserve to `≤ cfg.threshold`. -/
def revTriggerSteps (cfg : RevisionPressureCfg) : Nat :=
  cfg.initReserve - cfg.threshold

theorem revStepReserve_sub_of_le {inflow drain : Nat} (hLe : inflow ≤ drain) (r : Nat) :
    revStepReserve inflow drain r = r - (drain - inflow) :=
  have hDecomp : drain = inflow + (drain - inflow) := (Naturals.add_sub_of_le hLe).symm
  (congrArg (fun d => r + inflow - d) hDecomp).trans
    ((Naturals.sub_sub (r + inflow) inflow (drain - inflow)).symm.trans
      (congrArg (· - (drain - inflow)) (Naturals.add_sub_cancel r inflow)))

theorem revTrace_eq_sub {inflow drain r0 : Nat} (hLe : inflow ≤ drain) :
    ∀ t : Nat, revTrace inflow drain r0 t = r0 - t * (drain - inflow)
  | 0 => (congrArg (r0 - ·) (Nat.zero_mul (drain - inflow))).symm
  | t + 1 => by
    have ih := revTrace_eq_sub (r0 := r0) hLe t
    show revStepReserve inflow drain (revTrace inflow drain r0 t) = r0 - (t + 1) * (drain - inflow)
    rw [revStepReserve_sub_of_le hLe, ih, Naturals.sub_sub, (Nat.succ_mul t (drain - inflow)).symm]

theorem revTrace_ge_init {inflow drain r0 : Nat} (hStab : drain ≤ inflow) :
    ∀ t : Nat, r0 ≤ revTrace inflow drain r0 t
  | 0 => Nat.le_refl r0
  | t + 1 =>
    have hStep : revTrace inflow drain r0 t ≤
        revStepReserve inflow drain (revTrace inflow drain r0 t) := by
      have h1 : drain + revTrace inflow drain r0 t ≤ revTrace inflow drain r0 t + inflow :=
        Nat.add_comm (revTrace inflow drain r0 t) drain ▸ Nat.add_le_add_left hStab _
      exact Naturals.le_sub_of_add_le h1
    Nat.le_trans (revTrace_ge_init hStab t) hStep

/-- **Credible Exit / Revision Pressure Triggers Finite-Step Correction (`credible_revision_exit_triggers_finite_steps`):**
whenever `0 < cfg.exitPressure` and `cfg.inflow < cfg.baseDrain + cfg.exitPressure`, active revision
or exit pressure drives the captured reserve to `≤ cfg.threshold` in at most `revTriggerSteps cfg` steps. -/
theorem credible_revision_exit_triggers_finite_steps (cfg : RevisionPressureCfg)
    (hNet : cfg.inflow < cfg.baseDrain + cfg.exitPressure) :
    revTrace cfg.inflow (cfg.baseDrain + cfg.exitPressure) cfg.initReserve (revTriggerSteps cfg) ≤
      cfg.threshold := by
  have hLe : cfg.inflow ≤ cfg.baseDrain + cfg.exitPressure := Nat.le_of_lt hNet
  have h1Gap : 1 ≤ revNetGap cfg := by
    have h1 : 1 + cfg.inflow ≤ cfg.baseDrain + cfg.exitPressure :=
      Nat.add_comm cfg.inflow 1 ▸ hNet
    have h2 : (1 + cfg.inflow) - cfg.inflow ≤ (cfg.baseDrain + cfg.exitPressure) - cfg.inflow :=
      Nat.sub_le_sub_right h1 cfg.inflow
    exact (Naturals.add_sub_cancel 1 cfg.inflow) ▸ h2
  rw [revTrace_eq_sub hLe]
  show cfg.initReserve - revTriggerSteps cfg * revNetGap cfg ≤ cfg.threshold
  let d := cfg.initReserve - cfg.threshold
  have hMul : d ≤ d * revNetGap cfg :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one d).symm) (Nat.mul_le_mul_left d h1Gap)
  have h1 : cfg.initReserve ≤ cfg.threshold + d := by
    cases Nat.decLe cfg.threshold cfg.initReserve with
    | isTrue hLeT =>
      exact Nat.le_of_eq (Naturals.add_sub_of_le hLeT).symm
    | isFalse hNot =>
      have hGt : cfg.initReserve < cfg.threshold := Nat.gt_of_not_le hNot
      exact Nat.le_trans (Nat.le_of_lt hGt) (Nat.le_add_right cfg.threshold d)
  have h2 : cfg.initReserve ≤ cfg.threshold + revTriggerSteps cfg * revNetGap cfg :=
    Nat.le_trans h1 (Nat.add_le_add_left hMul cfg.threshold)
  exact Naturals.sub_le_of_le_add (Nat.add_comm cfg.threshold _ ▸ h2)

/-- **Blocked Exit / Silenced Revision Leaves Capture Unchecked Forever (`blocked_revision_exit_unchecked_forever`):**
when `cfg.exitPressure = 0` and `cfg.baseDrain ≤ cfg.inflow`, reserve never drops below
`cfg.initReserve`, so any corrective threshold `cfg.threshold < cfg.initReserve` is never reached. -/
theorem blocked_revision_exit_unchecked_forever (cfg : RevisionPressureCfg)
    (hBlocked : cfg.exitPressure = 0) (hStab : cfg.baseDrain ≤ cfg.inflow)
    (hAbove : cfg.threshold < cfg.initReserve) (t : Nat) :
    cfg.threshold < revTrace cfg.inflow (cfg.baseDrain + cfg.exitPressure) cfg.initReserve t := by
  rw [hBlocked, Nat.add_zero]
  exact Nat.lt_of_lt_of_le hAbove (revTrace_ge_init hStab t)

end ReadabilityAndRevisability

end StandardLegitimacyAndRevision

end EvaluativeLegitimacy
