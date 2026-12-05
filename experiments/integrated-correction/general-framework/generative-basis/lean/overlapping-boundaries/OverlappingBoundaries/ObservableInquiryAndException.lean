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

4. **Graded Observable Alignment, Observation Sovereignty, & Anti-Moloch / Partisan Dual Collapse (`SB1` Deep Dive):**
   - `observableMatchCount`, `observableMatchCount_le`, `observableMatchCount_eq_iff_pointwise`,
     and `asymptotic_cultivation_monotone_never_perfect`: graded `T–E` trajectory alignment without
     binary pass/fail traps.
   - `ConsentGatedBoundary` & `unconsented_boundary_blocks_inner_verdict_and_preserves_autonomy`:
     unconsented outer auditing cannot classify inner predicates while open interfaces preserve
     internal `Viability.Kernel`.
   - `IsDecisionistAsymmetry`, `IsStateOfException`, and
     `schmitt_three_pillars_break_symmetric_open_order`: unifies all three Schmitt pillars as
     symmetric-rule breakers that enable Moloch externality drain below `floor`.
   - `partisanWarOrbit` & `partisan_total_war_collapses_both_sides`: universalized unlimited
     mutual retaliation drives both sides below `floor` in finite steps.
   - `plural_coexistence_separates_from_uniform_capture`: separates plural `止戈` reopening from
     both friend–enemy lock and uniform absorbing capture.

5. **Unified synthesis:** `observable_inquiry_and_anti_schmitt_synthesis`.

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

/-! ## 5. Graded Observable Alignment, Consent Sovereignty, & Schmitt Three-Pillar / Partisan Dual Collapse -/

/-- Exact `0`-axiom Boolean match indicator (`1` if `a = b`, `0` otherwise). -/
def boolMatchBit : Bool → Bool → Nat
  | true, true => 1
  | false, false => 1
  | true, false => 0
  | false, true => 0

theorem boolMatchBit_le_one (a b : Bool) : boolMatchBit a b ≤ 1 := by
  cases a <;> cases b <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1

theorem boolMatchBit_eq_one_iff (a b : Bool) : boolMatchBit a b = 1 ↔ a = b := by
  cases a <;> cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => Nat.noConfusion h, fun h => Bool.noConfusion h⟩
  · exact ⟨fun h => Nat.noConfusion h, fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Recursive count of matching observable speech–act steps over prefix `[0, n)`. -/
def observableMatchCount (speech act : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => observableMatchCount speech act n + boolMatchBit (speech n) (act n)

/-- **Graded Alignment Bound (`observableMatchCount_le`):**
Observable `T–E` alignment is graded in `[0, n]` rather than a binary pass/fail verdict. -/
theorem observableMatchCount_le (speech act : Nat → Bool) :
    ∀ n : Nat, observableMatchCount speech act n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 =>
      Nat.le_trans
        (Nat.add_le_add (observableMatchCount_le speech act n)
          (boolMatchBit_le_one (speech n) (act n)))
        (Nat.le_refl (n + 1))

/-- **Pointwise Characterization (`observableMatchCount_eq_iff_pointwise`):**
Full finite-window count `n` holds iff speech and action agreed at every step `< n`. -/
theorem observableMatchCount_eq_iff_pointwise (speech act : Nat → Bool) :
    ∀ n : Nat, observableMatchCount speech act n = n ↔ ∀ t : Nat, t < n → speech t = act t
  | 0 => ⟨fun _ _ ht => False.elim (Nat.not_lt_zero _ ht), fun _ => rfl⟩
  | n + 1 => by
      have ih := observableMatchCount_eq_iff_pointwise speech act n
      have hle := observableMatchCount_le speech act n
      constructor
      · intro h t ht
        change observableMatchCount speech act n + boolMatchBit (speech n) (act n) = n + 1 at h
        have hBit : boolMatchBit (speech n) (act n) = 1 := by
          cases hs : speech n <;> cases ha : act n
          · rfl
          · rw [hs, ha] at h
            exact False.elim (Nat.not_succ_le_self n (Nat.le_trans (Nat.le_of_eq h.symm) hle))
          · rw [hs, ha] at h
            exact False.elim (Nat.not_succ_le_self n (Nat.le_trans (Nat.le_of_eq h.symm) hle))
          · rfl
        have hn : observableMatchCount speech act n = n := by
          rw [hBit] at h
          exact Nat.succ.inj h
        have hLast : speech n = act n := (boolMatchBit_eq_one_iff (speech n) (act n)).mp hBit
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
        | inl hlt => exact ih.mp hn t hlt
        | inr heq => rw [heq]; exact hLast
      · intro hAll
        have hn : observableMatchCount speech act n = n :=
          ih.mpr fun t ht => hAll t (Nat.lt_succ_of_lt ht)
        have hLast : boolMatchBit (speech n) (act n) = 1 :=
          (boolMatchBit_eq_one_iff (speech n) (act n)).mpr (hAll n (Nat.lt_succ_self n))
        change observableMatchCount speech act n + boolMatchBit (speech n) (act n) = n + 1
        rw [hn, hLast]

/-- **Asymptotic Cultivation Without Binary Perfection (`asymptotic_cultivation_monotone_never_perfect`):**
A trajectory with one early mismatch (`t = 0`) improves strictly at every subsequent step (`+1`)
while remaining strictly below `n` (`observableMatchCount < n`) for all `n ≥ 1`. -/
theorem asymptotic_cultivation_monotone_never_perfect :
    ∃ speech act : Nat → Bool,
      ∀ n : Nat, 1 ≤ n →
        observableMatchCount speech act n = n - 1 ∧
        observableMatchCount speech act n < n ∧
        observableMatchCount speech act n < observableMatchCount speech act (n + 1) := by
  let speech : Nat → Bool := fun _ => true
  let act : Nat → Bool := fun t => match t with | 0 => false | _ + 1 => true
  refine ⟨speech, act, ?_⟩
  have hCount : ∀ k : Nat, observableMatchCount speech act (k + 1) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        change observableMatchCount speech act (m + 1) + boolMatchBit true true = m + 1
        rw [ih]
        rfl
  intro n hn
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ k =>
      have h1 : observableMatchCount speech act (k + 1) = k := hCount k
      have h2 : observableMatchCount speech act (k + 2) = k + 1 := hCount (k + 1)
      refine ⟨h1, ?_, ?_⟩
      · rw [h1]
        exact Nat.lt_succ_self k
      · rw [h1, h2]
        exact Nat.lt_succ_self k

/-- Observation boundary pairing public observables `obs` and inner predicate `Inner` with
an explicit consent flag. -/
structure ConsentGatedBoundary (S Obs : Type) where
  obs : S → Obs
  inner : S → Prop
  consented : Bool

/-- **Consent Sovereignty & Internal Autonomy (`unconsented_boundary_blocks_inner_verdict_and_preserves_autonomy`):**
1. When unconsented (`b.consented = false`), any certificate closed under outer observations `b.obs`
   fails sound-and-complete classification of `b.inner` on `obs`-agreeing states.
2. Partnering through voluntary outer ports keeps hidden interior sites `ExtHide` inside
   `Viability.Kernel` forever via `NonPossessiveSupport.openInterface_preserves_internal_autonomy`. -/
theorem unconsented_boundary_blocks_inner_verdict_and_preserves_autonomy
    {S Obs : Type} (b : ConsentGatedBoundary S Obs)
    (hNoConsent : b.consented = false)
    {s₁ s₂ : S} (hObs : b.obs s₁ = b.obs s₂) (hIn : b.inner s₁) (hOut : ¬ b.inner s₂)
    (cert : S → Prop) (hClosed : Kernel.Modal.Closed (fun x y => b.obs x = b.obs y) cert)
    {S' Obs' ObsOuter Dist Int ExtKeep ExtHide : Type}
    {C : OpenComposition.OpenComponent S' Obs' Dist Int (Sum ExtKeep ExtHide)}
    {init : S'}
    (c : OpenComposition.InterfaceContract C init)
    (G_hide : ExtHide → (ExtHide → Nat) → Nat)
    (wireObs : ObsOuter → (ExtHide → Nat) → Obs')
    (tolOuter : ObsOuter × Bool → Dist → Prop)
    (warnOuter : ObsOuter → Prop)
    (x_crit_hide warnHide H_safe_hide x₀_hide : ExtHide → Nat)
    (tol_lifts : ∀ o xh al b' d, tolOuter (o, al) d → c.tol (wireObs o xh, b') d)
    (G_hide_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G_hide k))
    (wire_outer_warn : ∀ o xh, warnOuter o → c.warnObs (wireObs o xh))
    (wire_hide_warn : ∀ o xh, (∃ k, xh k < warnHide k) → c.warnObs (wireObs o xh))
    (hide_post_viable : ∀ k, x_crit_hide k ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_hide H_safe_hide x_crit_hide k)
    (hide_post_budget : ∀ k, c.postBudgetExt (Sum.inr k) ≤ H_safe_hide k)
    (hide_warn_margin : ∀ k,
      x_crit_hide k + (c.maxLag + 1) * c.preCapExt (Sum.inr k) ≤ warnHide k)
    (hide_init_margin : ∀ k,
      x_crit_hide k + c.eta init * c.preCapExt (Sum.inr k) ≤ x₀_hide k) :
    b.consented = false ∧
    ¬ ((∀ s, b.inner s → cert s) ∧ (∀ s, cert s → b.inner s)) ∧
    Viability.Kernel
      (OpenComposition.OpenComponent.process (OpenComposition.OpenComponent.hide C G_hide wireObs) tolOuter)
      (fun p => ∀ k : ExtHide, x_crit_hide k ≤ p.2 k)
      (init, x₀_hide) := by
  have hVerdict :=
    (mindreading_verdict_refuted_on_agreeing_observables b.obs b.inner hObs hIn hOut cert hClosed).2.2
  have hAut :=
    (openInterface_preserves_internal_autonomy c G_hide wireObs tolOuter warnOuter
      x_crit_hide warnHide H_safe_hide x₀_hide
      tol_lifts G_hide_rises wire_outer_warn wire_hide_warn hide_post_viable hide_post_budget
      hide_warn_margin hide_init_margin).2
  exact ⟨hNoConsent, hVerdict, hAut⟩

/-- Decisionist sovereign asymmetry: two actors face opposite gate decisions at the same reserve
level `R`, breaking universal rule symmetry. -/
def IsDecisionistAsymmetry {Actor : Type} (gate : Actor → Nat → Bool) : Prop :=
  ∃ a₁ a₂ : Actor, ∃ R : Nat, gate a₁ R = true ∧ gate a₂ R = false

/-- Unilateral state-of-exception drain parameters: a healthy reserve floor together with an exempt
draw exceeding renewal (`Y + cPred < dBase + dPred`). -/
def IsStateOfException (floor Y dBase dPred cPred : Nat) : Prop :=
  0 < floor ∧ Y + cPred < dBase + dPred

/-- **Schmitt Three-Pillar Unification & Anti-Schmitt = Anti-Moloch (`schmitt_three_pillars_break_symmetric_open_order`):**
All three Schmitt pillars break symmetric open coexistence cleanly without baked-in axioms:
1. Friend–enemy binary (`IsFriendEnemyBinary P`) closes `OpenFuture` back to `.peace`.
2. Decisionist asymmetry (`IsDecisionistAsymmetry gate`) refutes universal symmetric gating.
3. State of exception (`IsStateOfException`) enables an unguarded Moloch race-to-the-bottom drain
   strictly below `floor` in bounded finite steps, whereas symmetric `careFieldGate` preserves
   `Viability.Kernel` forever. -/
theorem schmitt_three_pillars_break_symmetric_open_order
    (P : Process DefenseMode Unit) (hBin : IsFriendEnemyBinary P)
    {Actor : Type} (gate : Actor → Nat → Bool) (hDec : IsDecisionistAsymmetry gate)
    (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool)
    (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (dPred cPred : Nat) (hExc : IsStateOfException floor Y dBase dPred cPred)
    (mMed : EvaluativeIndependence.ScopeContinuationModel)
    (hMedRet : mMed.downstreamSupport < mMed.feedbackSupport) :
    (¬ OpenFuture P peaceTarget .peace) ∧
    (¬ (∀ a₁ a₂ : Actor, ∀ R : Nat, gate a₁ R = gate a₂ R)) ∧
    ((∃ t : Nat,
        t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
        sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
     Viability.Kernel
       (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
       (fun R => R₀ ≤ R ∧ floor ≤ R) R₀) := by
  refine ⟨(friend_enemy_binary_closes_reopening_middle P hBin).1, ?_, ?_⟩
  · intro hSym
    rcases hDec with ⟨a₁, a₂, R, ht, hf⟩
    have hEq := hSym a₁ a₂ R
    rw [ht, hf] at hEq
    exact Bool.noConfusion hEq
  · have hDrain := sharedPool_uncond_breaches ⟨floor, R₀, Y, dBase, dPred, cPred⟩ hExc.1 hExc.2
    have hViab := (symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
      floor R₀ Y dBase vulnCap d c isVuln hInit hSurplus mMed hMedRet).2.2.2.2.1
    exact ⟨hDrain, hViab⟩

/-- Symmetric mutual total-war reserve trajectory with shared renewal `Y` and mutual war drain `dWar`. -/
def partisanWarOrbit (rA₀ rB₀ Y dWar : Nat) : Nat → Nat × Nat
  | 0 => (rA₀, rB₀)
  | t + 1 =>
      let prev := partisanWarOrbit rA₀ rB₀ Y dWar t
      (prev.1 + Y - dWar, prev.2 + Y - dWar)

theorem sub_le_sub_right_zero_ax : ∀ (c : Nat) {a b : Nat}, a ≤ b → a - c ≤ b - c
  | 0, _, _, h => h
  | c + 1, 0, b, _ => (Nat.zero_sub (c + 1)).symm ▸ Nat.zero_le (b - (c + 1))
  | _ + 1, _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | c + 1, a + 1, b + 1, h =>
      (Nat.succ_sub_succ a c).symm ▸ (Nat.succ_sub_succ b c).symm ▸
        sub_le_sub_right_zero_ax c (Nat.le_of_succ_le_succ h)

theorem nat_add_sub_le_pred {Y dWar : Nat} (hDrain : Y < dWar) (x : Nat) :
    x + Y - dWar ≤ x - 1 := by
  cases x with
  | zero =>
      rw [Nat.zero_add, Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDrain)]
      exact Nat.zero_le _
  | succ x' =>
      have hLe : x' + 1 + Y ≤ dWar + x' := by
        rw [Nat.add_assoc, Nat.add_comm 1 Y, Nat.add_comm dWar x']
        exact Nat.add_le_add_left hDrain x'
      exact Becoming.Naturals.sub_le_of_le_add hLe

theorem partisanWarOrbit_le (rA₀ rB₀ Y dWar : Nat) (hDrain : Y < dWar) :
    ∀ t : Nat,
      (partisanWarOrbit rA₀ rB₀ Y dWar t).1 ≤ rA₀ - t ∧
      (partisanWarOrbit rA₀ rB₀ Y dWar t).2 ≤ rB₀ - t
  | 0 => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | t + 1 => by
      have ih := partisanWarOrbit_le rA₀ rB₀ Y dWar hDrain t
      change (partisanWarOrbit rA₀ rB₀ Y dWar t).1 + Y - dWar ≤ rA₀ - (t + 1) ∧
        (partisanWarOrbit rA₀ rB₀ Y dWar t).2 + Y - dWar ≤ rB₀ - (t + 1)
      refine ⟨?_, ?_⟩
      · refine Nat.le_trans (nat_add_sub_le_pred hDrain _) ?_
        rw [← Becoming.Naturals.sub_sub]
        exact sub_le_sub_right_zero_ax 1 ih.1
      · refine Nat.le_trans (nat_add_sub_le_pred hDrain _) ?_
        rw [← Becoming.Naturals.sub_sub]
        exact sub_le_sub_right_zero_ax 1 ih.2

/-- **Partisan Total-War Dual Collapse (`partisan_total_war_collapses_both_sides`):**
When symmetric mutual unlimited retaliation exceeds renewal (`Y < dWar`, `0 < floor`), BOTH
combatants fall strictly below `floor` within `rA₀ + rB₀` steps. -/
theorem partisan_total_war_collapses_both_sides
    (floor rA₀ rB₀ Y dWar : Nat) (hFloor : 0 < floor) (hDrain : Y < dWar) :
    ∃ t : Nat, t ≤ rA₀ + rB₀ ∧
      (partisanWarOrbit rA₀ rB₀ Y dWar t).1 < floor ∧
      (partisanWarOrbit rA₀ rB₀ Y dWar t).2 < floor := by
  refine ⟨rA₀ + rB₀, Nat.le_refl _, ?_⟩
  have hLe := partisanWarOrbit_le rA₀ rB₀ Y dWar hDrain (rA₀ + rB₀)
  have hA0 : rA₀ - (rA₀ + rB₀) = 0 := Becoming.sub_eq_zero_of_le (Nat.le_add_right rA₀ rB₀)
  have hB0 : rB₀ - (rA₀ + rB₀) = 0 := Becoming.sub_eq_zero_of_le (Nat.le_add_left rB₀ rA₀)
  have hA : (partisanWarOrbit rA₀ rB₀ Y dWar (rA₀ + rB₀)).1 ≤ 0 := hA0 ▸ hLe.1
  have hB : (partisanWarOrbit rA₀ rB₀ Y dWar (rA₀ + rB₀)).2 ≤ 0 := hB0 ▸ hLe.2
  exact ⟨Nat.lt_of_le_of_lt hA hFloor, Nat.lt_of_le_of_lt hB hFloor⟩

/-- **Plural Coexistence Separates From Both Friend–Enemy Binary & Uniform Absorbing Capture
(`plural_coexistence_separates_from_uniform_capture`):**
`zhigeReopeningProcess` reaches distinct surviving modes (`.peace ≠ .deterrenceHold`) while
preserving `OpenFuture`, whereas any friend–enemy binary closes `OpenFuture` and any uniform
self-absorbing process (`∀ a t, P.step .peace a t → t = .peace`) fails reachability of distinct
targets. -/
theorem plural_coexistence_separates_from_uniform_capture
    (PBin PUni : Process DefenseMode Unit)
    (hBin : IsFriendEnemyBinary PBin)
    (hUni : ∀ t : DefenseMode, PUni.step .peace () t → t = .peace) :
    (zhigeReopeningProcess.step .peace () .deterrenceHold ∧
     DefenseMode.peace ≠ DefenseMode.deterrenceHold ∧
     OpenFuture zhigeReopeningProcess peaceTarget .peace) ∧
    ¬ OpenFuture PBin peaceTarget .peace ∧
    ¬ Reach PUni .peace .deterrenceHold := by
  refine ⟨⟨trivial, fun h => DefenseMode.noConfusion h, zhigeReopening_preserves_openFuture⟩,
    (friend_enemy_binary_closes_reopening_middle PBin hBin).1, ?_⟩
  intro hReach
  have hInv : Invariant PUni (fun m => m = .peace) := by
    intro s a t hStep hs
    subst hs
    cases a
    exact hUni t hStep
  exact DefenseMode.noConfusion (hInv.reach hReach rfl)

end OverlappingBoundaries
