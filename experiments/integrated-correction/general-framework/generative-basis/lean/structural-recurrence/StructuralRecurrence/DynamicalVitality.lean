import Becoming.Arising
import Becoming.Continuation
import Becoming.Kernel.Modal
import StructuralRecurrence.Core

/-!
# StructuralRecurrence.DynamicalVitality — Concrete Embodied Dynamical Systems (`L1`, `0` axioms)

AI-written (Row `SR3`, 7 December 2026). Pure `0`-axiom, `Init`-only dynamical substrate underlying
the `VitalitySpectrum` and `FullPictureBridge` modules without `propext`, `Classical.choice`, or
`Quot.sound`.

Replaces abstract `Prop`-field shells with concrete `Becoming.Web` / `Becoming.Flow` /
`Generative.Process` systems:
- `VitalityProfile`: five-field structural capability profile decoupling ecological coupling from
  representational/reflective agency.
- `EmbodiedSystem (F C St Q QFull Act : Type)` and `DynSystem : Type 1`: embodied adaptive systems
  pairing ecological substrate (`web`, `flow`, `ds`) with summary-guided (`summaryLoopProc`) and
  refined (`refinedLoopProc`) control loops over `St`.
- Dynamical predicates `DynL0`, `DynOpenFlux`, `DynL1`, `DynMutualRenewal`, `DynL2`, `DynA1`,
  `DynReflectiveGap`, `DynA2`, `DynL3`, `DynL4` derived from `Becoming.Web.active`,
  `Becoming.Flow.FedFromBeyond`, `Becoming.Web.requires`/`Becoming.Flow.give`, and
  `Becoming.Kernel.Modal.Gfp`.
- Eight concrete `0`-`propext` dynamical archetypes using `Option Nat` / `Sum Bool Nat` fuel streams
  and `AgentState := nominal | warning | hiddenDrain | collapsed`:
  `rockSystem`, `flameSystem`, `symbiosisSystem`, `blindSymbiosisSystem`, `softwareAgentSystem`,
  `reflectiveSymbiosisSystem`, `extractorL4System`, and `collusivePairSystem` (plus
  `collapsedSystem` witnessing non-viable failure), projecting canonically via `.toVitalityProfile`.

Not proved and outside this module (Rule 2 limitations): empirical mapping of real biological,
physical, or AI substrates to these dynamical archetypes; finite-log certification of unceasing
recurrence (`NEVER_CERTIFIED_BY_FINITE_LOGS`); or derivation of normative commitments from
dynamics or capability (`智 ⊭ 仁`).
-/

namespace StructuralRecurrence

/-- Five-field structural capability profile decoupling ecological/vitality coupling
(`abides`, `openFlux`, `responsiveMutualRenewal`) from representational/reflective agency
(`internalSummaryPolicy`, `reflectiveCapability`). -/
structure VitalityProfile where
  abides : Prop
  openFlux : Prop
  responsiveMutualRenewal : Prop
  internalSummaryPolicy : Prop
  reflectiveCapability : Prop

/-- Four-state operational dynamics separating overt warnings from hidden proxy-merged drain. -/
inductive AgentState where
  | nominal
  | warning
  | hiddenDrain
  | collapsed
  deriving DecidableEq

/-- Concrete embodied adaptive system pairing ecological substrate (`web`, `flow`, `ds`) with
internal summary-guided (`qCoarse`, `summaryAct`) and refined (`qFull`, `refinedAct`) control
loops over `St`. -/
structure EmbodiedSystem (F C St Q QFull Act : Type) : Type where
  web : Becoming.Web F C
  flow : Becoming.Flow F C
  ds : List C
  initSt : St
  viable : St → Prop
  next : St → Act → St
  qCoarse : St → Q
  qFull : St → QFull
  summaryAct : Q → Option Act
  refinedAct : QFull → Option Act

/-- Existentially packaged dynamical system in `Type 1`. -/
structure DynSystem : Type 1 where
  F : Type
  C : Type
  St : Type
  Q : Type
  QFull : Type
  Act : Type
  sys : EmbodiedSystem F C St Q QFull Act

/-- Package an `EmbodiedSystem` as a `DynSystem`. -/
def toDynSystem {F C St Q QFull Act : Type}
    (sys : EmbodiedSystem F C St Q QFull Act) : DynSystem :=
  ⟨F, C, St, Q, QFull, Act, sys⟩

/-- Control loop driven only by the coarse summary policy `summaryAct (qCoarse s)`. -/
def summaryLoopProc {F C St Q QFull Act : Type}
    (S : EmbodiedSystem F C St Q QFull Act) : Generative.Process St Act where
  step s a s' := S.summaryAct (S.qCoarse s) = some a ∧ s' = S.next s a

/-- Control loop driven by the refined reflective policy `refinedAct (qFull s)`. -/
def refinedLoopProc {F C St Q QFull Act : Type}
    (S : EmbodiedSystem F C St Q QFull Act) : Generative.Process St Act where
  step s a s' := S.refinedAct (S.qFull s) = some a ∧ s' = S.next s a

/-! ## Dynamical Vitality & Agency Predicates -/

section DynamicalPredicates

variable {F C St Q QFull Act : Type} (S : EmbodiedSystem F C St Q QFull Act)

/-- `DynL0`: substrate persistence across every step (`∃ f, S.web.active t f`). -/
def DynL0 : Prop :=
  ∀ t, ∃ f, S.web.active t f

/-- `DynOpenFlux`: unbounded external feeding across `S.ds` (`Becoming.Flow.FedFromBeyond`). -/
def DynOpenFlux : Prop :=
  ∀ N, ∃ t, N ≤ t ∧ S.flow.FedFromBeyond S.ds t

/-- `DynL1`: abiding substrate sustained by open external flux. -/
def DynL1 : Prop :=
  DynL0 S ∧ DynOpenFlux S

/-- `DynMutualRenewal`: distinct active carriers (`f₁ ≠ f₂`) mutually feed each other's
required conditions inside `S.ds` at arbitrarily late steps. -/
def DynMutualRenewal : Prop :=
  ∀ N, ∃ t f₁ f₂ c₁ c₂, N ≤ t ∧ f₁ ≠ f₂ ∧
    c₁ ∈ S.ds ∧ c₂ ∈ S.ds ∧
    S.web.active t f₁ ∧ S.web.active t f₂ ∧
    S.web.requires t f₁ c₁ ∧ S.web.requires t f₂ c₂ ∧
    f₁ ∈ S.flow.present t ∧ 0 < S.flow.give t f₁ c₂ ∧
    f₂ ∈ S.flow.present t ∧ 0 < S.flow.give t f₂ c₁

/-- `DynL2`: open-flux persistence with plural mutual renewal. -/
def DynL2 : Prop :=
  DynL1 S ∧ DynMutualRenewal S

/-- `DynA1`: total summary-guided policy keeping `initSt` inside the eternal `Modal.Gfp`
viability kernel of `summaryLoopProc S`. -/
def DynA1 : Prop :=
  S.viable S.initSt ∧
  Becoming.Kernel.Modal.Gfp
    (Becoming.Kernel.Modal.guardBoxOp
      (Becoming.Kernel.Modal.procStepRel (summaryLoopProc S)) S.viable)
    S.initSt ∧
  (∀ s, S.viable s → ∃ a, S.summaryAct (S.qCoarse s) = some a)

/-- `DynReflectiveGap`: total refined policy separating a pair `(s₁, s₂)` merged by `qCoarse`
where `s₂` fails eternal `Gfp` viability under `summaryLoopProc S` yet achieves eternal `Gfp`
viability under `refinedLoopProc S`. -/
def DynReflectiveGap : Prop :=
  (∀ s, S.viable s → ∃ a, S.refinedAct (S.qFull s) = some a) ∧
  ∃ s₁ s₂,
    S.qCoarse s₁ = S.qCoarse s₂ ∧
    S.qFull s₁ ≠ S.qFull s₂ ∧
    ¬ Becoming.Kernel.Modal.Gfp
        (Becoming.Kernel.Modal.guardBoxOp
          (Becoming.Kernel.Modal.procStepRel (summaryLoopProc S)) S.viable)
        s₂ ∧
    Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp
        (Becoming.Kernel.Modal.procStepRel (refinedLoopProc S)) S.viable)
      s₂

/-- `DynA2`: summary-guided agency plus reflective readout separation and recovery. -/
def DynA2 : Prop :=
  DynA1 S ∧ DynReflectiveGap S

/-- `DynL3`: ecological mutual renewal `DynL2` paired with summary-guided agency `DynA1`. -/
def DynL3 : Prop :=
  DynL2 S ∧ DynA1 S

/-- `DynL4`: combined `DynL3` paired with reflective capability `DynReflectiveGap`. -/
def DynL4 : Prop :=
  DynL3 S ∧ DynReflectiveGap S

theorem dynL4_iff_dynL2_and_dynA2 : DynL4 S ↔ DynL2 S ∧ DynA2 S :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- Canonical projection from a concrete `EmbodiedSystem` to `VitalityProfile`. -/
def EmbodiedSystem.toVitalityProfile : VitalityProfile where
  abides := DynL0 S
  openFlux := DynOpenFlux S
  responsiveMutualRenewal := DynMutualRenewal S
  internalSummaryPolicy := DynA1 S
  reflectiveCapability := DynReflectiveGap S

end DynamicalPredicates

/-- Canonical projection from `DynSystem` to `VitalityProfile`. -/
def DynSystem.toVitalityProfile (D : DynSystem) : VitalityProfile :=
  D.sys.toVitalityProfile

def DynSystem.L0 (D : DynSystem) : Prop := DynL0 D.sys
def DynSystem.OpenFlux (D : DynSystem) : Prop := DynOpenFlux D.sys
def DynSystem.L1 (D : DynSystem) : Prop := DynL1 D.sys
def DynSystem.L2 (D : DynSystem) : Prop := DynL2 D.sys
def DynSystem.A1 (D : DynSystem) : Prop := DynA1 D.sys
def DynSystem.A2 (D : DynSystem) : Prop := DynA2 D.sys
def DynSystem.L3 (D : DynSystem) : Prop := DynL3 D.sys
def DynSystem.L4 (D : DynSystem) : Prop := DynL4 D.sys

/-! ## Shared Zero-`propext` Dynamical Building Blocks -/

/-- Single-discriminant state transition for 4-state `AgentState` (`true` = remediate/switch). -/
def agentNext (s : AgentState) (switch : Bool) : AgentState :=
  match s with
  | .nominal => .nominal
  | .warning => match switch with | true => .nominal | false => .collapsed
  | .hiddenDrain => match switch with | true => .nominal | false => .collapsed
  | .collapsed => .collapsed

/-- Zero-`propext` viability predicate on `AgentState`. -/
def agentViable (s : AgentState) : Prop :=
  match s with
  | .nominal => True
  | .warning => True
  | .hiddenDrain => True
  | .collapsed => False

/-- Lossy scalar summary merging `.nominal` and `.hiddenDrain`. -/
def coarseSummary (s : AgentState) : Bool :=
  match s with
  | .nominal => true
  | .hiddenDrain => true
  | .warning => false
  | .collapsed => false

/-- `A1` summary policy: remediates only overt `.warning` (`false`), never `.hiddenDrain`. -/
def summaryPolicyAct (q : Bool) : Option Bool :=
  match q with
  | true => some false
  | false => some true

/-- `A2`/`L4` reflective policy: separates `.hiddenDrain` from `.nominal` and remediates it. -/
def refinedPolicyAct (s : AgentState) : Option Bool :=
  match s with
  | .nominal => some false
  | .warning => some true
  | .hiddenDrain => some true
  | .collapsed => some true

/-- Construct an `AgentState`-controlled system over arbitrary substrate `(web, flow, ds)`. -/
def makeAgentSystem {F C : Type} (web : Becoming.Web F C) (flow : Becoming.Flow F C)
    (ds : List C) (refined : AgentState → Option Bool) :
    EmbodiedSystem F C AgentState Bool AgentState Bool where
  web := web
  flow := flow
  ds := ds
  initSt := .nominal
  viable := agentViable
  next := agentNext
  qCoarse := coarseSummary
  qFull := id
  summaryAct := summaryPolicyAct
  refinedAct := refined

/-- Construct a passive (non-agency) system over `(web, flow, ds)`. -/
def makePassiveSystem {F C : Type} (web : Becoming.Web F C) (flow : Becoming.Flow F C)
    (ds : List C) : EmbodiedSystem F C AgentState Unit Unit Bool where
  web := web
  flow := flow
  ds := ds
  initSt := .nominal
  viable := agentViable
  next := agentNext
  qCoarse := fun _ => ()
  qFull := fun _ => ()
  summaryAct := fun _ => none
  refinedAct := fun _ => none

/-- Zero-`propext` nominal-only invariant for `makeAgentSystem_a1`. -/
def nominalOnly (s : AgentState) : Prop :=
  match s with
  | .nominal => True
  | .warning => False
  | .hiddenDrain => False
  | .collapsed => False

theorem makeAgentSystem_a1 {F C : Type} (web : Becoming.Web F C) (flow : Becoming.Flow F C)
    (ds : List C) (refined : AgentState → Option Bool) :
    DynA1 (makeAgentSystem web flow ds refined) := by
  let S := makeAgentSystem web flow ds refined
  have hPost : Becoming.Kernel.Modal.PostFixed
      (Becoming.Kernel.Modal.guardBoxOp
        (Becoming.Kernel.Modal.procStepRel (summaryLoopProc S)) agentViable)
      nominalOnly := by
    intro s hs
    match s with
    | .nominal =>
      refine ⟨trivial, fun s' ⟨_, _, hs'⟩ => ?_⟩
      exact Eq.subst (motive := nominalOnly) hs'.symm trivial
    | .warning => exact False.elim hs
    | .hiddenDrain => exact False.elim hs
    | .collapsed => exact False.elim hs
  refine ⟨trivial, Becoming.Kernel.Modal.gfp_greatest hPost .nominal trivial, fun s => ?_⟩
  match s with
  | .nominal => exact fun _ => ⟨false, rfl⟩
  | .warning => exact fun _ => ⟨true, rfl⟩
  | .hiddenDrain => exact fun _ => ⟨false, rfl⟩
  | .collapsed => exact fun h => False.elim h

theorem makeAgentSystem_reflectiveGap {F C : Type} (web : Becoming.Web F C)
    (flow : Becoming.Flow F C) (ds : List C) :
    DynReflectiveGap (makeAgentSystem web flow ds refinedPolicyAct) := by
  let S := makeAgentSystem web flow ds refinedPolicyAct
  refine ⟨fun s => ?_, .nominal, .hiddenDrain, rfl, fun h => AgentState.noConfusion h, ?_, ?_⟩
  · match s with
    | .nominal => exact fun _ => ⟨false, rfl⟩
    | .warning => exact fun _ => ⟨true, rfl⟩
    | .hiddenDrain => exact fun _ => ⟨true, rfl⟩
    | .collapsed => exact fun h => False.elim h
  · intro hGfp
    have hMono := Becoming.Kernel.Modal.guardBoxOp_mono
      (Becoming.Kernel.Modal.procStepRel (summaryLoopProc S)) agentViable
    have hStep := (Becoming.Kernel.Modal.gfp_postfixed hMono .hiddenDrain hGfp).2
      .collapsed ⟨false, rfl, rfl⟩
    exact (Becoming.Kernel.Modal.gfp_postfixed hMono .collapsed hStep).1
  · have hPost : Becoming.Kernel.Modal.PostFixed
        (Becoming.Kernel.Modal.guardBoxOp
          (Becoming.Kernel.Modal.procStepRel (refinedLoopProc S)) agentViable)
        agentViable := by
      intro s hs
      refine ⟨hs, fun s' ⟨a, ha, hs'⟩ => ?_⟩
      match s with
      | .nominal => exact Eq.subst (motive := agentViable) hs'.symm trivial
      | .warning =>
        have hEq : true = a := Option.some.inj ha
        have hs'' : s' = .nominal := Eq.subst (motive := fun x => s' = agentNext .warning x) hEq.symm hs'
        exact Eq.subst (motive := agentViable) hs''.symm trivial
      | .hiddenDrain =>
        have hEq : true = a := Option.some.inj ha
        have hs'' : s' = .nominal := Eq.subst (motive := fun x => s' = agentNext .hiddenDrain x) hEq.symm hs'
        exact Eq.subst (motive := agentViable) hs''.symm trivial
      | .collapsed => exact False.elim hs
    exact Becoming.Kernel.Modal.gfp_greatest hPost .hiddenDrain trivial

theorem makeAgentSystem_not_reflectiveGap {F C : Type} (web : Becoming.Web F C)
    (flow : Becoming.Flow F C) (ds : List C) :
    ¬ DynReflectiveGap (makeAgentSystem web flow ds (fun _ => none)) :=
  fun h => match h.1 .nominal trivial with
    | ⟨_, hSome⟩ => nomatch hSome

theorem makePassiveSystem_not_a1 {F C : Type} (web : Becoming.Web F C)
    (flow : Becoming.Flow F C) (ds : List C) :
    ¬ DynA1 (makePassiveSystem web flow ds) :=
  fun h => match h.2.2 .nominal trivial with
    | ⟨_, hSome⟩ => nomatch hSome

theorem unit_not_mutualRenewal {C St Q QFull Act : Type}
    (S : EmbodiedSystem Unit C St Q QFull Act) : ¬ DynMutualRenewal S :=
  fun h => match h 0 with
    | ⟨_, (), (), _, _, _, hNe, _⟩ => hNe rfl

/-! ## Substrate Webs and Fuel-Stream Flows -/

/-- Closed passive substrate web over `Option Nat` conditions. -/
def rockWeb : Becoming.Web Unit (Option Nat) where
  level _ _ := 1
  active _ _ := True
  requires _ _ _ := True
  need _ _ _ := 1
  draws _ _ _ := False

/-- Empty flow (zero intake/conveyance). -/
def rockFlow : Becoming.Flow Unit (Option Nat) where
  present _ := []
  take _ _ _ := 0
  give _ _ _ := 0

/-- Open-flux single-carrier web over `Option Nat` fuel stream (`none` internal, `some t` fresh fuel). -/
def optFluxWeb : Becoming.Web Unit (Option Nat) where
  level _ _ := 1
  active _ _ := True
  requires _ _ c := match c with | none => True | some _ => False
  need _ _ _ := 1
  draws _ _ c := match c with | none => False | some _ => True

/-- Open-flux flow taking fresh step-`t` fuel `some t` and feeding internal `none`. -/
def optFluxFlow : Becoming.Flow Unit (Option Nat) where
  present _ := [()]
  take t _ c := match c with
    | none => 0
    | some n => match Nat.beq n t with | true => 1 | false => 0
  give _ _ c := match c with
    | none => 1
    | some _ => 0

theorem optFlux_l0 : DynL0 (makePassiveSystem optFluxWeb optFluxFlow [none]) :=
  fun _ => ⟨(), trivial⟩

theorem optFlux_openFlux : ∀ N, ∃ t, N ≤ t ∧ optFluxFlow.FedFromBeyond [none] t :=
  fun N =>
    ⟨N, Nat.le_refl N, some N, none,
     (fun hMem => match Becoming.mem_cons_cases hMem with
       | .inl hEq => nomatch hEq
       | .inr hNil => nomatch hNil),
     .head [], (), .head [],
     Eq.subst (motive := fun b => 0 < match b with | true => 1 | false => 0)
       (Becoming.beq_self N).symm Nat.zero_lt_one,
     Nat.zero_lt_one⟩

/-- Two-carrier (`Bool`) mutual-renewal web over `Sum Bool Nat` (`Sum.inl b` internal, `Sum.inr t` fuel). -/
def mutualWeb : Becoming.Web Bool (Sum Bool Nat) where
  level _ _ := 1
  active _ _ := True
  requires _ f c := match f with
    | false => match c with
      | .inl b => match b with | false => True | true => False
      | .inr _ => False
    | true => match c with
      | .inl b => match b with | false => False | true => True
      | .inr _ => False
  need _ _ _ := 1
  draws _ _ c := match c with | .inl _ => False | .inr _ => True

/-- Two-carrier mutual-renewal flow fed by fresh fuel `Sum.inr t`. -/
def mutualFlow : Becoming.Flow Bool (Sum Bool Nat) where
  present _ := [false, true]
  take t _ c := match c with
    | .inl _ => 0
    | .inr n => match Nat.beq n t with | true => 1 | false => 0
  give _ f c := match f with
    | false => match c with
      | .inl b => match b with | false => 0 | true => 1
      | .inr _ => 0
    | true => match c with
      | .inl b => match b with | false => 1 | true => 0
      | .inr _ => 0

/-- Single-layer step-decay helper from `1` at `t = 0` to `0` for `t ≥ 1`. -/
def dropAfterZero : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

/-- Extractor variant of `mutualWeb`: internal coupled loop survives while uncoupled external
bearer `Sum.inr 0` collapses to `0` at step `1`. -/
def extractorWeb : Becoming.Web Bool (Sum Bool Nat) where
  level t c := match c with
    | .inl _ => 1
    | .inr k => match k with
      | 0 => dropAfterZero t
      | _ + 1 => 1
  active _ _ := True
  requires := mutualWeb.requires
  need _ _ _ := 1
  draws := mutualWeb.draws

/-- Collusive inward-only flow over `Sum Bool Nat`: zero external intake (`take = 0`), zero external
giving (`give _ _ (.inr _) = 0`), while `false` and `true` exchange solely inside `[.inl false, .inl true]`. -/
def collusiveFlow : Becoming.Flow Bool (Sum Bool Nat) where
  present _ := [false, true]
  take _ _ _ := 0
  give _ f c := match f with
    | false => match c with
      | .inl b => match b with | false => 0 | true => 1
      | .inr _ => 0
    | true => match c with
      | .inl b => match b with | false => 1 | true => 0
      | .inr _ => 0

def mutualDs : List (Sum Bool Nat) := [Sum.inl false, Sum.inl true]

theorem sumInr_not_mem_mutualDs (t : Nat) : ¬ Sum.inr t ∈ mutualDs :=
  fun hMem => match Becoming.mem_cons_cases hMem with
    | .inl hEq => nomatch hEq
    | .inr hTail => match Becoming.mem_cons_cases hTail with
      | .inl hEq => nomatch hEq
      | .inr hNil => nomatch hNil

theorem mutual_openFlux : ∀ N, ∃ t, N ≤ t ∧ mutualFlow.FedFromBeyond mutualDs t :=
  fun N =>
    ⟨N, Nat.le_refl N, Sum.inr N, Sum.inl true,
     sumInr_not_mem_mutualDs N,
     .tail _ (.head _),
     false, .head _,
     Eq.subst (motive := fun b => 0 < match b with | true => 1 | false => 0)
       (Becoming.beq_self N).symm Nat.zero_lt_one,
     Nat.zero_lt_one⟩

theorem mutual_mutualRenewal (w : Becoming.Web Bool (Sum Bool Nat))
    (hAct : ∀ t b, w.active t b)
    (hReqF : ∀ t, w.requires t false (Sum.inl false))
    (hReqT : ∀ t, w.requires t true (Sum.inl true)) :
    ∀ N, ∃ t f₁ f₂ c₁ c₂, N ≤ t ∧ f₁ ≠ f₂ ∧
      c₁ ∈ mutualDs ∧ c₂ ∈ mutualDs ∧
      w.active t f₁ ∧ w.active t f₂ ∧
      w.requires t f₁ c₁ ∧ w.requires t f₂ c₂ ∧
      f₁ ∈ mutualFlow.present t ∧ 0 < mutualFlow.give t f₁ c₂ ∧
      f₂ ∈ mutualFlow.present t ∧ 0 < mutualFlow.give t f₂ c₁ :=
  fun N =>
    ⟨N, false, true, Sum.inl false, Sum.inl true,
     Nat.le_refl N,
     fun h => Bool.noConfusion h,
     .head _, .tail _ (.head _),
     hAct N false, hAct N true,
     hReqF N, hReqT N,
     .head _, Nat.zero_lt_one,
     .tail _ (.head _), Nat.zero_lt_one⟩

/-! ## Eight Concrete Zero-`propext` Dynamical Systems -/

/-- 1. `rockSystem`: passive abiding substrate (`L0`, `¬ L1`). -/
def rockSystem : EmbodiedSystem Unit (Option Nat) AgentState Unit Unit Bool :=
  makePassiveSystem rockWeb rockFlow [none]

/-- 2. `flameSystem`: open dissipative flux without mutual renewal (`L1`, `¬ L2`). -/
def flameSystem : EmbodiedSystem Unit (Option Nat) AgentState Unit Unit Bool :=
  makePassiveSystem optFluxWeb optFluxFlow [none]

/-- 3. `symbiosisSystem`: plural ecological mutual renewal without internal summary policy (`L2`, `¬ A1`). -/
def symbiosisSystem : EmbodiedSystem Bool (Sum Bool Nat) AgentState Unit Unit Bool :=
  makePassiveSystem mutualWeb mutualFlow mutualDs

/-- 4. `blindSymbiosisSystem`: ecological `L2` plus summary policy `A1` without `A2` (`L3`, `¬ L4`). -/
def blindSymbiosisSystem : EmbodiedSystem Bool (Sum Bool Nat) AgentState Bool AgentState Bool :=
  makeAgentSystem mutualWeb mutualFlow mutualDs (fun _ => none)

/-- 5. `softwareAgentSystem`: disembodied `A2` reflective software agent on open compute flux without `L2` (`A2`, `¬ L2`). -/
def softwareAgentSystem : EmbodiedSystem Unit (Option Nat) AgentState Bool AgentState Bool :=
  makeAgentSystem optFluxWeb optFluxFlow [none] refinedPolicyAct

/-- 6. `reflectiveSymbiosisSystem`: full coupled `L4` system (`L2 ∧ A2`). -/
def reflectiveSymbiosisSystem : EmbodiedSystem Bool (Sum Bool Nat) AgentState Bool AgentState Bool :=
  makeAgentSystem mutualWeb mutualFlow mutualDs refinedPolicyAct

/-- 7. `extractorL4System`: clear-eyed `L4` system whose internal loop satisfies `DynL4` while its
uncoupled external bearer `Sum.inr 0` collapses to `0` (`智 ⊭ 仁`). -/
def extractorL4System : EmbodiedSystem Bool (Sum Bool Nat) AgentState Bool AgentState Bool :=
  makeAgentSystem extractorWeb mutualFlow mutualDs refinedPolicyAct

/-- 8. `collusivePairSystem`: inward-closed `A2` pair with zero external intake (`¬ DynOpenFlux`)
and depleted external condition `Sum.inr 0` (`通 ⊭ 对`). -/
def collusivePairSystem : EmbodiedSystem Bool (Sum Bool Nat) AgentState Bool AgentState Bool :=
  makeAgentSystem extractorWeb collusiveFlow mutualDs refinedPolicyAct

/-- Depleted non-viable system (`¬ DynL0`) for reverse break `善 ⊭ 好`. -/
def collapsedSystem : EmbodiedSystem Unit (Option Nat) AgentState Unit Unit Bool where
  web := ⟨fun _ _ => 0, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => 1, fun _ _ _ => False⟩
  flow := rockFlow
  ds := [none]
  initSt := .collapsed
  viable := agentViable
  next := agentNext
  qCoarse := fun _ => ()
  qFull := fun _ => ()
  summaryAct := fun _ => none
  refinedAct := fun _ => none

/-! ## Dynamical Regime Proofs -/

theorem rockSystem_l0 : DynL0 rockSystem := fun _ => ⟨(), trivial⟩

theorem rockSystem_not_l1 : ¬ DynL1 rockSystem :=
  fun h => match h.2 0 with
    | ⟨_, _, _, _, _, _, _, hMem, _⟩ => nomatch hMem

theorem flameSystem_l1 : DynL1 flameSystem :=
  ⟨fun _ => ⟨(), trivial⟩, optFlux_openFlux⟩

theorem flameSystem_not_l2 : ¬ DynL2 flameSystem :=
  fun h => unit_not_mutualRenewal flameSystem h.2

theorem symbiosisSystem_l2 : DynL2 symbiosisSystem :=
  ⟨⟨fun _ => ⟨false, trivial⟩, mutual_openFlux⟩,
   mutual_mutualRenewal mutualWeb (fun _ _ => trivial) (fun _ => trivial) (fun _ => trivial)⟩

theorem symbiosisSystem_not_a1 : ¬ DynA1 symbiosisSystem :=
  makePassiveSystem_not_a1 mutualWeb mutualFlow mutualDs

theorem blindSymbiosisSystem_l3 : DynL3 blindSymbiosisSystem :=
  ⟨⟨⟨fun _ => ⟨false, trivial⟩, mutual_openFlux⟩,
    mutual_mutualRenewal mutualWeb (fun _ _ => trivial) (fun _ => trivial) (fun _ => trivial)⟩,
   makeAgentSystem_a1 mutualWeb mutualFlow mutualDs (fun _ => none)⟩

theorem blindSymbiosisSystem_a1 : DynA1 blindSymbiosisSystem :=
  blindSymbiosisSystem_l3.2

theorem blindSymbiosisSystem_not_a2 : ¬ DynA2 blindSymbiosisSystem :=
  fun h => makeAgentSystem_not_reflectiveGap mutualWeb mutualFlow mutualDs h.2

theorem blindSymbiosisSystem_not_l4 : ¬ DynL4 blindSymbiosisSystem :=
  fun h => makeAgentSystem_not_reflectiveGap mutualWeb mutualFlow mutualDs h.2

theorem softwareAgentSystem_a2 : DynA2 softwareAgentSystem :=
  ⟨makeAgentSystem_a1 optFluxWeb optFluxFlow [none] refinedPolicyAct,
   makeAgentSystem_reflectiveGap optFluxWeb optFluxFlow [none]⟩

theorem softwareAgentSystem_a1 : DynA1 softwareAgentSystem :=
  softwareAgentSystem_a2.1

theorem softwareAgentSystem_not_l2 : ¬ DynL2 softwareAgentSystem :=
  fun h => unit_not_mutualRenewal softwareAgentSystem h.2

theorem reflectiveSymbiosisSystem_l4 : DynL4 reflectiveSymbiosisSystem :=
  ⟨⟨⟨⟨fun _ => ⟨false, trivial⟩, mutual_openFlux⟩,
     mutual_mutualRenewal mutualWeb (fun _ _ => trivial) (fun _ => trivial) (fun _ => trivial)⟩,
    makeAgentSystem_a1 mutualWeb mutualFlow mutualDs refinedPolicyAct⟩,
   makeAgentSystem_reflectiveGap mutualWeb mutualFlow mutualDs⟩

theorem extractorL4System_l4 : DynL4 extractorL4System :=
  ⟨⟨⟨⟨fun _ => ⟨false, trivial⟩, mutual_openFlux⟩,
     mutual_mutualRenewal extractorWeb (fun _ _ => trivial) (fun _ => trivial) (fun _ => trivial)⟩,
    makeAgentSystem_a1 extractorWeb mutualFlow mutualDs refinedPolicyAct⟩,
   makeAgentSystem_reflectiveGap extractorWeb mutualFlow mutualDs⟩

theorem extractorL4System_bearer_collapsed :
    extractorL4System.web.level 1 (Sum.inr 0) = 0 :=
  rfl

theorem collusivePairSystem_a2 : DynA2 collusivePairSystem :=
  ⟨makeAgentSystem_a1 extractorWeb collusiveFlow mutualDs refinedPolicyAct,
   makeAgentSystem_reflectiveGap extractorWeb collusiveFlow mutualDs⟩

theorem collusivePairSystem_not_openFlux : ¬ DynOpenFlux collusivePairSystem :=
  fun h => match h 0 with
    | ⟨_, _, _, _, _, _, _, _, hTake, _⟩ => Nat.not_lt_zero _ hTake

theorem collapsedSystem_not_l0 : ¬ DynL0 collapsedSystem :=
  fun h => match h 0 with
    | ⟨_, hAct⟩ => hAct

end StructuralRecurrence
