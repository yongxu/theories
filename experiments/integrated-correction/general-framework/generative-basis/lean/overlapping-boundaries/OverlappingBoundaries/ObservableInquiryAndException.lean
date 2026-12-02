import OverlappingBoundaries.StoppingConflictCore
import Becoming.Kernel.Modal
import GenerativeViability.HoldBeforeSteering
import GenerativeViability.NonPossessiveSupport
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Observable Inquiry & Anti-Exception Boundaries (`OverlappingBoundaries.ObservableInquiryAndException`)

3 December 2026 (Row `SB1`). Pure `0`-axiom (`Init` + `Becoming.*` + `GenerativeViability.*` +
`ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` + `OverlappingBoundaries.StoppingConflictCore`)
L1 relational harvest joining two structural mechanisms from May 2026 (`Sincerity.lean`,
`X_反施密特.md`) into the current `OverlappingBoundaries` / `止戈` spine without ethical smuggling:

1. **Anti-Mind-Reading (`反诛心` — Observable Quotient Blindness & Coherence vs. Truth):**
   - `mindreading_verdict_refuted_on_agreeing_observables`: instantiates `Becoming.Kernel.Modal.agree_refutes_closed_cert`
     on an observable projection `obs : S → Obs` and an unobservable inner predicate `Inner : S → Prop`.
     Whenever two states share the same observable record (`obs s₁ = obs s₂`) while differing on `Inner`,
     no observable-closed classifier `cert` can be both sound and complete.
   - `observable_consistency_not_entails_truth`: exhibits a concrete `0`-axiom consistent-mismatch
     trajectory (`speech = act = const false`, `truth = true`) and proves via `ParamIndep.cannot_entail`
     that speech–act coherence (`∀ t, speech t = act t`) never entails external truth.

2. **Inquiry-Before-Verdict (`失齐先询，不以诛心绝路` — Open Future & Inhibitory Headroom):**
   - `verdict_escalation_loses_openFuture` vs. `inquiry_hold_preserves_openFuture`: compares an
     irreversible punitive-verdict escalation (`verdictEscalationProcess`) that remains inside a static
     guard while closing `OpenFuture` back to `.aligned`, against a reversible inquiry hold
     (`inquiryHoldProcess`) that preserves `OpenFuture` at every reachable state.
   - `inquiry_pause_widens_headroom_over_verdict`: joins
     `HoldBeforeSteering.inhibitory_hold_strictly_widens_steerable_headroom` (an inhibitory pause
     `dHold < dFast` keeps `Viability.Kernel` where immediate reflexive steering crashes) with
     `ReflectiveCapture.openFuture_preserved_under_revocable_handoff`.
   - `anti_mindreading_observable_inquiry_synthesis`: joins all three pieces into one proof term.

3. **Anti-Schmitt (`反施密特` — Friend–Enemy Collapse, Exception Puncture, & Firewall 2):**
   - `friend_enemy_binary_closes_reopening_middle`: characterizes `IsFriendEnemyBinary` on
     `DefenseMode` (blocking `.deterrenceHold` and making `.permanentWar` absorbing) and proves it
     destroys `OpenFuture _ peaceTarget .peace`, contrasted with `zhigeReopening_preserves_openFuture`.
   - `exception_puncture_breaks_symmetric_viability`: shows that exempting one actor from
     `careFieldGate` (`sharedOrbitUncond` with `Y + cPred < dBase + dPred`) drives the shared pool
     below `floor` in finite steps (`unguarded_field_predator_drain_wall`), whereas symmetric
     `careFieldGate` preserves `Viability.Kernel` (`symmetric_careFieldGate_admits_vulnerability_and_blocks_predation`).
   - `anti_schmitt_dynamics_not_entails_normative`: proves via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`
     that dynamical collapse of friend–enemy / exception-punctured rules entails no normative or
     political target without an explicit evaluative premise (Firewall 2).

4. **Unified synthesis:** `observable_inquiry_and_anti_schmitt_synthesis`.

All declarations use strictly `0` axioms (`[]`), zero `sorry`/`admit`, zero `private`/`lemma`/`class`,
zero `native_decide`, and zero disallowed market words.
-/

namespace OverlappingBoundaries

open Becoming
open Becoming.EndogenousHeadroomDP
open Generative
open GenerativeViability
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Anti-Mind-Reading (`反诛心`): Observable Quotient Blindness & Coherence vs. Truth -/

/-- **Observable Quotient Blindness (`mindreading_verdict_refuted_on_agreeing_observables`):**
Any certificate `cert` closed under observable equivalence (`obs x = obs y`) cannot be both sound
and complete for an unobservable inner state predicate `Inner` whenever two states agree on
observations (`obs s₁ = obs s₂`) yet split on `Inner`. -/
theorem mindreading_verdict_refuted_on_agreeing_observables
    {S Obs : Type} (obs : S → Obs) (Inner : S → Prop)
    {s₁ s₂ : S} (hObs : obs s₁ = obs s₂) (hIn : Inner s₁) (hOut : ¬ Inner s₂)
    (cert : S → Prop) (hClosed : Kernel.Modal.Closed (fun x y => obs x = obs y) cert) :
    ((∀ s, cert s → Inner s) → ¬ cert s₁) ∧
    ((∀ s, Inner s → cert s) → cert s₂) ∧
    ¬ ((∀ s, Inner s → cert s) ∧ (∀ s, cert s → Inner s)) :=
  Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun x y => obs x = obs y) (PropU := Inner) hObs hIn hOut cert hClosed

/-- Observable speech–act coherence predicate (`∀ t, d.1 t = d.2 t`), independent of any
external truth parameter `v : Bool`. -/
def observableCoherenceLaw (d : (Nat → Bool) × (Nat → Bool)) (_v : Bool) : Prop :=
  ∀ t : Nat, d.1 t = d.2 t

/-- **Coherence Is Not Truth (`observable_consistency_not_entails_truth`):**
1. Concrete witness: `speech = act = const false` achieves complete speech–act coherence at every
   step while disagreeing with `truth = true` everywhere.
2. Firewall 2 (`ParamIndep.cannot_entail`): speech–act coherence never entails an external truth
   target `Target : Bool → Prop` that fails at `true`. -/
theorem observable_consistency_not_entails_truth :
    (∃ (speech act : Nat → Bool) (truth : Bool),
      (∀ t, speech t = act t) ∧ ∀ t, speech t ≠ truth) ∧
    (∀ (Target : Bool → Prop), ¬ Target true →
      ¬ (∀ d v, observableCoherenceLaw d v → Target v)) := by
  refine ⟨⟨fun _ => false, fun _ => false, true, fun _ => rfl,
    fun _ h => Bool.noConfusion h⟩, ?_⟩
  intro Target hFails
  have hInd : Kernel.Modal.ParamIndep observableCoherenceLaw :=
    fun _ _ _ holds => holds
  have hHolds : observableCoherenceLaw (fun _ => false, fun _ => false) false :=
    fun _ => rfl
  exact hInd.cannot_entail hHolds hFails

/-! ## 2. Inquiry-Before-Verdict (`失齐先询`): Open Future & Inhibitory Headroom -/

/-- Three response postures upon observing speech–act discrepancy: aligned equilibrium,
temporary inquiry hold (`止` / asking before judging), and irreversible punitive break. -/
inductive InquiryMode where
  | aligned
  | inquiryHold
  | permanentBreak

/-- Target predicate family picking out return to `.aligned`. -/
def alignedTarget (g : InquiryMode → Prop) : Prop :=
  g = fun m => m = .aligned

/-- Irreversible verdict escalation: discrepancy from `.aligned` drops directly to absorbing
`.permanentBreak` without entering `.inquiryHold`. -/
def verdictEscalationStep (s : InquiryMode) (_ : Unit) (t : InquiryMode) : Prop :=
  match s with
  | .aligned => match t with
    | .aligned => True
    | .inquiryHold => False
    | .permanentBreak => True
  | .inquiryHold => False
  | .permanentBreak => match t with
    | .aligned => False
    | .inquiryHold => False
    | .permanentBreak => True

def verdictEscalationProcess : Process InquiryMode Unit :=
  ⟨verdictEscalationStep⟩

/-- Static guard excluding `.inquiryHold` while permitting `.permanentBreak` (trap branch). -/
def verdictStaticGuard : InquiryMode → Prop
  | .aligned => True
  | .inquiryHold => False
  | .permanentBreak => True

theorem verdictEscalation_guard_inv :
    Invariant verdictEscalationProcess verdictStaticGuard := by
  intro s a t hstep hs
  cases a
  cases s <;> cases t <;> first | exact trivial | exact False.elim hstep

theorem permanentBreak_absorbing :
    Invariant verdictEscalationProcess (fun m => m = .permanentBreak) := by
  intro s a t hstep hs
  cases a
  cases s with
  | aligned => exact False.elim (InquiryMode.noConfusion hs)
  | inquiryHold => exact False.elim (InquiryMode.noConfusion hs)
  | permanentBreak =>
    cases t with
    | aligned => exact False.elim hstep
    | inquiryHold => exact False.elim hstep
    | permanentBreak => rfl

/-- **Punitive Verdict Escalation Loses `OpenFuture`:** stays inside its static guard eternally
yet permanently forecloses return to `.aligned`. -/
theorem verdict_escalation_loses_openFuture :
    Viability.Kernel verdictEscalationProcess verdictStaticGuard .aligned ∧
    ¬ OpenFuture verdictEscalationProcess alignedTarget .aligned := by
  refine ⟨fun t hreach => verdictEscalation_guard_inv.reach hreach trivial, fun hOpen => ?_⟩
  obtain ⟨u, hreach, hu⟩ :=
    hOpen .permanentBreak (Reach.of_step (a := ()) trivial) (fun m => m = .aligned) rfl
  have hBreak : u = .permanentBreak := permanentBreak_absorbing.reach hreach rfl
  rw [hBreak] at hu
  exact InquiryMode.noConfusion hu

/-- Reversible inquiry-hold process: `.aligned` and `.inquiryHold` transition symmetrically
without ever entering `.permanentBreak`. -/
def inquiryHoldStep (s : InquiryMode) (_ : Unit) (t : InquiryMode) : Prop :=
  match s with
  | .aligned => match t with
    | .aligned => True
    | .inquiryHold => True
    | .permanentBreak => False
  | .inquiryHold => match t with
    | .aligned => True
    | .inquiryHold => True
    | .permanentBreak => False
  | .permanentBreak => match t with
    | .aligned => False
    | .inquiryHold => False
    | .permanentBreak => False

def inquiryHoldProcess : Process InquiryMode Unit :=
  ⟨inquiryHoldStep⟩

theorem inquiryHold_never_break :
    Invariant inquiryHoldProcess (fun m => m = .aligned ∨ m = .inquiryHold) := by
  intro s a t hstep hs
  cases a
  cases s with
  | aligned =>
    cases t with
    | aligned => exact Or.inl rfl
    | inquiryHold => exact Or.inr rfl
    | permanentBreak => exact False.elim hstep
  | inquiryHold =>
    cases t with
    | aligned => exact Or.inl rfl
    | inquiryHold => exact Or.inr rfl
    | permanentBreak => exact False.elim hstep
  | permanentBreak =>
    cases hs with
    | inl h => exact False.elim (InquiryMode.noConfusion h)
    | inr h => exact False.elim (InquiryMode.noConfusion h)

/-- **Inquiry Hold Preserves `OpenFuture`:** from `.aligned` and after every reachable
`.inquiryHold` step, `.aligned` remains reachable (`OpenFuture`). -/
theorem inquiry_hold_preserves_openFuture :
    Invariant inquiryHoldProcess (fun m => m = .aligned ∨ m = .inquiryHold) ∧
    OpenFuture inquiryHoldProcess alignedTarget .aligned := by
  refine ⟨inquiryHold_never_break, ?_⟩
  intro t hreach g hg
  have ht : t = .aligned ∨ t = .inquiryHold :=
    inquiryHold_never_break.reach hreach (Or.inl rfl)
  rw [hg]
  cases ht with
  | inl ha =>
    subst ha
    exact ⟨.aligned, Reach.of_step (a := ()) trivial, rfl⟩
  | inr hi =>
    subst hi
    exact ⟨.aligned, Reach.of_step (a := ()) trivial, rfl⟩

/-- **Inhibitory Inquiry Pause Widens Headroom Over Reflexive Verdict:**
joins `HoldBeforeSteering.inhibitory_hold_strictly_widens_steerable_headroom` (`dHold < dFast` keeps
`Viability.Kernel` at `resCrit` where direct `gatedSteerStep` crashes below `floor`) with
`ReflectiveCapture.openFuture_preserved_under_revocable_handoff`. -/
theorem inquiry_pause_widens_headroom_over_verdict
    (fp : Becoming.PacedStock.ThreePhaseParams)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hSafe : fp.dSafe ≤ fp.renewSafe)
    {S A C B : Type} {P : Process S A} {Q : Process C B} (π : C → S)
    {targets : (S → Prop) → Prop} {s₀ : S} {c₀ : C}
    (hOpen : OpenFuture P targets s₀)
    (hRevocable : ∀ c, Reach Q c₀ c →
      ∃ c_ret, Reach Q c c_ret ∧
        Reach P s₀ (π c_ret) ∧
        ∀ u, Reach P (π c_ret) u → ∃ c_u, Reach Q c_ret c_u ∧ π c_u = u) :
    (let resCrit := fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))
     Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
       (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit) ∧
     (gatedSteerOrbit fp resCrit fp.lag).res < fp.floor ∧
     ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
         (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit)) ∧
    OpenFuture Q (liftTargets π targets) c₀ :=
  deescalation_via_inhibitory_hold_and_revocable_offramp
    fp hFloor hLag hHoldLt hSafe π hOpen hRevocable

/-- **Combined Anti-Mind-Reading & Observable Inquiry Synthesis (`anti_mindreading_observable_inquiry_synthesis`):**
joins quotient blindness for unobservable inner states, coherence vs. truth independence,
punitive-verdict vs. inquiry-hold `OpenFuture` separation, and inhibitory headroom rescue. -/
theorem anti_mindreading_observable_inquiry_synthesis
    {S Obs : Type} (obs : S → Obs) (Inner : S → Prop)
    {s₁ s₂ : S} (hObs : obs s₁ = obs s₂) (hIn : Inner s₁) (hOut : ¬ Inner s₂)
    (cert : S → Prop) (hClosed : Kernel.Modal.Closed (fun x y => obs x = obs y) cert)
    (fp : Becoming.PacedStock.ThreePhaseParams)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hSafe : fp.dSafe ≤ fp.renewSafe)
    {S' A' C' B' : Type} {P' : Process S' A'} {Q' : Process C' B'} (π : C' → S')
    {targets : (S' → Prop) → Prop} {s₀ : S'} {c₀ : C'}
    (hOpen : OpenFuture P' targets s₀)
    (hRevocable : ∀ c, Reach Q' c₀ c →
      ∃ c_ret, Reach Q' c c_ret ∧
        Reach P' s₀ (π c_ret) ∧
        ∀ u, Reach P' (π c_ret) u → ∃ c_u, Reach Q' c_ret c_u ∧ π c_u = u) :
    (((∀ s, cert s → Inner s) → ¬ cert s₁) ∧
     ((∀ s, Inner s → cert s) → cert s₂) ∧
     ¬ ((∀ s, Inner s → cert s) ∧ (∀ s, cert s → Inner s))) ∧
    ((∃ (speech act : Nat → Bool) (truth : Bool),
        (∀ t, speech t = act t) ∧ ∀ t, speech t ≠ truth) ∧
     (∀ (Target : Bool → Prop), ¬ Target true →
        ¬ (∀ d v, observableCoherenceLaw d v → Target v))) ∧
    (Viability.Kernel verdictEscalationProcess verdictStaticGuard .aligned ∧
     ¬ OpenFuture verdictEscalationProcess alignedTarget .aligned) ∧
    (Invariant inquiryHoldProcess (fun m => m = .aligned ∨ m = .inquiryHold) ∧
     OpenFuture inquiryHoldProcess alignedTarget .aligned) ∧
    ((let resCrit := fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))
      Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit) ∧
      (gatedSteerOrbit fp resCrit fp.lag).res < fp.floor ∧
      ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
          (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit)) ∧
     OpenFuture Q' (liftTargets π targets) c₀) :=
  ⟨mindreading_verdict_refuted_on_agreeing_observables obs Inner hObs hIn hOut cert hClosed,
   observable_consistency_not_entails_truth,
   verdict_escalation_loses_openFuture,
   inquiry_hold_preserves_openFuture,
   inquiry_pause_widens_headroom_over_verdict fp hFloor hLag hHoldLt hSafe π hOpen hRevocable⟩

/-! ## 3. Anti-Schmitt (`反施密特`): Friend–Enemy Collapse, Exception Puncture, & Firewall 2 -/

/-- A process on `DefenseMode` enforces a friend–enemy binary if it forbids entering the
reopening middle (`.deterrenceHold`) from `.peace`, can enter `.permanentWar`, and makes
`.permanentWar` absorbing. -/
def IsFriendEnemyBinary (P : Process DefenseMode Unit) : Prop :=
  (¬ P.step .peace () .deterrenceHold) ∧
  Invariant P (fun m => m = .permanentWar) ∧
  P.step .peace () .permanentWar

theorem grimTriggerWar_isFriendEnemyBinary : IsFriendEnemyBinary grimTriggerWarProcess :=
  ⟨fun h => False.elim h, permanentWar_absorbing, trivial⟩

/-- **Friend–Enemy Binary Closes the Reopening Middle (`friend_enemy_binary_closes_reopening_middle`):**
Every process satisfying `IsFriendEnemyBinary P` loses `OpenFuture P peaceTarget .peace`, whereas
`zhigeReopeningProcess` admits `.deterrenceHold` and preserves `OpenFuture` back to `.peace`. -/
theorem friend_enemy_binary_closes_reopening_middle
    (P : Process DefenseMode Unit) (hBin : IsFriendEnemyBinary P) :
    ¬ OpenFuture P peaceTarget .peace ∧
    (zhigeReopeningProcess.step .peace () .deterrenceHold ∧
     OpenFuture zhigeReopeningProcess peaceTarget .peace) := by
  refine ⟨fun hOpen => ?_, ⟨trivial, zhigeReopening_preserves_openFuture⟩⟩
  obtain ⟨u, hreach, hu⟩ :=
    hOpen .permanentWar (Reach.of_step (a := ()) hBin.2.2) (fun m => m = .peace) rfl
  have hWar : u = .permanentWar := hBin.2.1.reach hreach rfl
  rw [hWar] at hu
  exact DefenseMode.noConfusion hu

/-- **Exception Puncture Breaks Symmetric Viability (`exception_puncture_breaks_symmetric_viability`):**
When an exception bypasses `careFieldGate` and permits an exempt draw exceeding renewal
(`Y + cPred < dBase + dPred`), the shared reserve falls strictly below `floor` in bounded finite
steps (`sharedOrbitUncond`), whereas enforcing symmetric `careFieldGate` keeps every actor in
`Viability.Kernel` forever (`R₀ ≤ R ∧ floor ≤ R`). -/
theorem exception_puncture_breaks_symmetric_viability
    (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool)
    (hFloorPos : 0 < floor) (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (dPred cPred : Nat) (hPredOver : Y + cPred < dBase + dPred)
    (mOut mMed : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < mOut.downstreamSupport) (hNoRet : mOut.feedbackSupport = 0)
    (hMedRet : mMed.downstreamSupport < mMed.feedbackSupport) :
    ((∃ t : Nat,
        t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
        sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
      mOut.wideContinuation < mOut.narrowContinuation) ∧
    ((isVuln = false → c < d → ∀ R : Nat,
        careFieldGate R floor Y dBase vulnCap d c false = false) ∧
     Viability.Kernel
       (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
       (fun R => R₀ ≤ R ∧ floor ≤ R) R₀) := by
  have hWall := unguarded_field_predator_drain_wall floor R₀ Y dBase dPred cPred
    hFloorPos hPredOver mOut hOutlay hNoRet
  have hGate := symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    floor R₀ Y dBase vulnCap d c isVuln hInit hSurplus mMed hMedRet
  exact ⟨hWall, ⟨fun hF hLt R => (hGate.2.2.1 hF hLt R).1, hGate.2.2.2.2.1⟩⟩

/-- Dynamical anti-Schmitt law independent of normative/political parameter `v : Bool`:
binary grim-trigger war closes `OpenFuture` while `止戈` reopening preserves `OpenFuture`. -/
def antiSchmittDynamicsLaw (_d : Unit) (_v : Bool) : Prop :=
  ¬ OpenFuture grimTriggerWarProcess peaceTarget .peace ∧
  OpenFuture zhigeReopeningProcess peaceTarget .peace

/-- **Firewall 2 Correction of May 2026 `AntiSchmitt.lean` (`anti_schmitt_dynamics_not_entails_normative`):**
The dynamical failure of friend–enemy binary escalation and exception-punctured rules does NOT
entail any normative or political target `Target : Bool → Prop` that admits a counter-parameter. -/
theorem anti_schmitt_dynamics_not_entails_normative
    (Target : Bool → Prop) {v₀ : Bool} (hFails : ¬ Target v₀) :
    ¬ (∀ d v, antiSchmittDynamicsLaw d v → Target v) := by
  have hInd : Kernel.Modal.ParamIndep antiSchmittDynamicsLaw :=
    fun _ _ _ holds => holds
  have hHolds : antiSchmittDynamicsLaw () true :=
    ⟨grimTriggerWar_loses_openFuture.2, zhigeReopening_preserves_openFuture⟩
  exact hInd.cannot_entail hHolds hFails

/-! ## 4. Unified Synthesis: Observable Inquiry & Anti-Exception Boundaries -/

/-- **Unified Synthesis (`observable_inquiry_and_anti_schmitt_synthesis`):**
Joins in one proof term:
1. Observable quotient blindness & coherence-vs-truth Firewall 2 (`反诛心`);
2. Punitive-verdict `OpenFuture` collapse vs. reversible inquiry-hold preservation (`失齐先询`);
3. Friend–enemy binary closing of `.deterrenceHold` vs. `止戈` reopening (`反施密特`);
4. Exception-puncture drain wall vs. symmetric `careFieldGate` viability;
5. Firewall 2 on normative/political conclusions. -/
theorem observable_inquiry_and_anti_schmitt_synthesis
    {S Obs : Type} (obs : S → Obs) (Inner : S → Prop)
    {s₁ s₂ : S} (hObs : obs s₁ = obs s₂) (hIn : Inner s₁) (hOut : ¬ Inner s₂)
    (cert : S → Prop) (hClosed : Kernel.Modal.Closed (fun x y => obs x = obs y) cert)
    (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool)
    (hFloorPos : 0 < floor) (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (dPred cPred : Nat) (hPredOver : Y + cPred < dBase + dPred)
    (mOut mMed : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < mOut.downstreamSupport) (hNoRet : mOut.feedbackSupport = 0)
    (hMedRet : mMed.downstreamSupport < mMed.feedbackSupport)
    (Target : Bool → Prop) {v₀ : Bool} (hFails : ¬ Target v₀) :
    (((∀ s, cert s → Inner s) → ¬ cert s₁) ∧
     ((∀ s, Inner s → cert s) → cert s₂) ∧
     ¬ ((∀ s, Inner s → cert s) ∧ (∀ s, cert s → Inner s))) ∧
    (Viability.Kernel verdictEscalationProcess verdictStaticGuard .aligned ∧
     ¬ OpenFuture verdictEscalationProcess alignedTarget .aligned ∧
     OpenFuture inquiryHoldProcess alignedTarget .aligned) ∧
    (¬ OpenFuture grimTriggerWarProcess peaceTarget .peace ∧
     (zhigeReopeningProcess.step .peace () .deterrenceHold ∧
      OpenFuture zhigeReopeningProcess peaceTarget .peace)) ∧
    ((∃ t : Nat,
        t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
        sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
     Viability.Kernel
       (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
       (fun R => R₀ ≤ R ∧ floor ≤ R) R₀) ∧
    ¬ (∀ d v, antiSchmittDynamicsLaw d v → Target v) :=
  ⟨mindreading_verdict_refuted_on_agreeing_observables obs Inner hObs hIn hOut cert hClosed,
   ⟨verdict_escalation_loses_openFuture.1,
    verdict_escalation_loses_openFuture.2,
    inquiry_hold_preserves_openFuture.2⟩,
   friend_enemy_binary_closes_reopening_middle grimTriggerWarProcess grimTriggerWar_isFriendEnemyBinary,
   ⟨(exception_puncture_breaks_symmetric_viability floor R₀ Y dBase vulnCap d c isVuln
      hFloorPos hInit hSurplus dPred cPred hPredOver mOut mMed hOutlay hNoRet hMedRet).1.1,
    (exception_puncture_breaks_symmetric_viability floor R₀ Y dBase vulnCap d c isVuln
      hFloorPos hInit hSurplus dPred cPred hPredOver mOut mMed hOutlay hNoRet hMedRet).2.2⟩,
   anti_schmitt_dynamics_not_entails_normative Target hFails⟩

end OverlappingBoundaries
