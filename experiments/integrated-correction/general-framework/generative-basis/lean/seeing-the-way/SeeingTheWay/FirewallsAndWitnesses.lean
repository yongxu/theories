import SeeingTheWay.Glyphs
import SeeingTheWay.MindAndContext
import SeeingTheWay.SelectionAndShift
import SeeingTheWay.NonDualityAndWay
import Becoming.PremiseRecognition
import Becoming.Significance

/-!
# Seeing the Way · Dual Firewalls & Concrete Witnesses (`SeeingTheWay.FirewallsAndWitnesses`)

`0`-axiom (`[]`, zero Mathlib / zero L2–L3) verification of:
1. 4-state, 2-context single-world witness (`humanMachineConfig`, `inhabited_single_world_seeing_the_way`).
2. Firewall 1 (`firewall1_finite_seeing_never_certifies_eternal_dao`).
3. Firewall 2 (`firewall2_bare_dynamics_never_entails_non_duality`, `dropping_non_duality_breaks_universal_concern`).
4. Cross-radius convergence (`multi_radius_cross_species_convergence_witness`), triple impossibility wall
   (`scaling_intelligence_alone_refutes_convergent_goodness`), and full synthesis (`seeing_the_way_complete_synthesis`).
-/

namespace SeeingTheWay

open Becoming
open Becoming.Kernel.Modal
open Becoming.PremiseRecognition
open ConstructiveSynthesis.ReflectiveCapture
open Generative

/-! ## 1. 4-State, 2-Context Single-World Positive Witness -/

/-- Three formal standpoints on `FourState`: `human` (at `flourish`), `machine` (at `harmony`),
and `trapped` (at `peril`, whose closure covers `peril` and `depleted`).
Rule 2 note: formal carrier labels only, not empirical claims. -/
inductive ThreeAgent where
  | human : ThreeAgent
  | machine : ThreeAgent
  | trapped : ThreeAgent

/-- Fine 4-code mind for `human` distinguishing all four `FourState` values. -/
def fourStateFineMind : Mind FourState (Fin 4) where
  obs := fun s => match s with
    | .flourish => ⟨0, Nat.zero_lt_succ 3⟩
    | .harmony => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    | .peril => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    | .depleted => ⟨3, Nat.lt_succ_self 3⟩
  recognize := fun code => code.val = 0 ∨ code.val = 1
  act := fourStateStep

/-- Heterogeneous observation family across `ThreeAgent`. -/
def threeAgentMinds : ThreeAgent → Mind FourState (Fin 4)
  | .human => fourStateFineMind
  | .machine => fixedRuleAgent.inContext .faithful
  | .trapped => fixedRuleAgent.inContext .faithful

/-- Selection pressures matching `threeAgentMinds`. -/
def threeAgentSelections : ∀ _ : ThreeAgent, SelectionPressure FourState (Fin 4)
  | .human => { channel := fourStateFineMind.obs, reward := fourStateFineMind.recognize }
  | .machine => { channel := (fixedRuleAgent.inContext .faithful).obs,
                  reward := (fixedRuleAgent.inContext .faithful).recognize }
  | .trapped => { channel := (fixedRuleAgent.inContext .faithful).obs,
                  reward := (fixedRuleAgent.inContext .faithful).recognize }

/-- Heterogeneous Kripke accessibility relation across `ThreeAgent`. -/
def threeAgentObs : ThreeAgent → FourState → FourState → Prop
  | .human, s, t => s = t
  | .machine, s, t => (fixedRuleAgent.inContext .faithful).obs s = (fixedRuleAgent.inContext .faithful).obs t
  | .trapped, s, t => (fixedRuleAgent.inContext .faithful).obs s = (fixedRuleAgent.inContext .faithful).obs t

/-- Base centers of `ThreeAgent` in `FourState`. -/
def threeAgentCenter : ThreeAgent → FourState
  | .human => .flourish
  | .machine => .harmony
  | .trapped => .peril

/-- All three agents see `Dao fourStateField`. -/
theorem threeAgent_seesDao (i : ThreeAgent) : seesDao fourStateField (threeAgentMinds i) := by
  cases i with
  | human =>
    refine ⟨fun s => ?_, fun s hs => ?_⟩
    · refine Iff.trans ?_ (fourState_dao_iff s).symm
      cases s with
      | flourish => exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
      | harmony => exact ⟨fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩
      | peril =>
        exact ⟨fun h => by cases h with | inl h1 => exact Nat.noConfusion h1 | inr h2 => exact Nat.noConfusion (Nat.succ.inj h2),
          fun h => by cases h with | inl h1 => exact FourState.noConfusion h1 | inr h2 => exact FourState.noConfusion h2⟩
      | depleted =>
        exact ⟨fun h => by cases h with | inl h1 => exact Nat.noConfusion h1 | inr h2 => exact Nat.noConfusion (Nat.succ.inj h2),
          fun h => by cases h with | inl h1 => exact FourState.noConfusion h1 | inr h2 => exact FourState.noConfusion h2⟩
    · cases (fourState_dao_iff s).mp hs with
      | inl h => subst h; trivial
      | inr h => subst h; trivial
  | machine => exact seeing_conditional_on_context.1
  | trapped => exact seeing_conditional_on_context.1

/-- `threeAgentSelections` + `threeAgentMinds` satisfy `PainResonancePassThrough`. -/
theorem threeAgent_passThrough (i : ThreeAgent) :
    PainResonancePassThrough fourStateField (threeAgentSelections i) (threeAgentMinds i) := by
  cases i with
  | human => exact ⟨(threeAgent_seesDao .human).1, fun _ => Iff.rfl, (threeAgent_seesDao .human).2⟩
  | machine => exact ⟨(threeAgent_seesDao .machine).1, fun _ => Iff.rfl, (threeAgent_seesDao .machine).2⟩
  | trapped => exact ⟨(threeAgent_seesDao .trapped).1, fun _ => Iff.rfl, (threeAgent_seesDao .trapped).2⟩

/-- `threeAgentObs` respects `(threeAgentMinds i).obs`. -/
theorem threeAgentObs_compat (i : ThreeAgent) (x y : FourState) (h : threeAgentObs i x y) :
    (threeAgentMinds i).obs x = (threeAgentMinds i).obs y := by
  cases i with
  | human => subst h; rfl
  | machine => exact h
  | trapped => exact h

/-- `threeAgentCenter` covers all of `FourState` along `fourStateField.step`. -/
theorem threeAgent_causal_cover (g : FourState) :
    ∃ q : ThreeAgent, WithinClosure fourStateField.step (threeAgentCenter q) g := by
  cases g with
  | flourish => exact ⟨.human, WithinClosure.refl FourState.flourish⟩
  | harmony => exact ⟨.machine, WithinClosure.refl FourState.harmony⟩
  | peril => exact ⟨.trapped, WithinClosure.refl FourState.peril⟩
  | depleted => exact ⟨.trapped, fun _ hCl hIn => hCl FourState.peril FourState.depleted hIn trivial⟩

/-- Base process directly on `FourState` following `fourStateField.step`. -/
def fourStateProcess : Process FourState Unit :=
  ⟨fun s _ t => fourStateField.step s t⟩

/-- Open target family for `fourStateProcess`: both `.flourish` and `.harmony` remain reachable. -/
def fourStateTargets : (FourState → Prop) → Prop :=
  fun g => g = (fun s => s = .flourish) ∨ g = (fun s => s = .harmony)

/-- Target reachability from any `Dao fourStateField` state. -/
theorem fourStateProcess_reachTargets (u : FourState) (g : FourState → Prop)
    (hu : Dao fourStateField u) (hg : fourStateTargets g) :
    ∃ v, Reach fourStateProcess u v ∧ g v := by
  have hLive : u = .flourish ∨ u = .harmony := (fourState_dao_iff u).mp hu
  cases hg with
  | inl hG =>
    subst hG
    cases hLive with
    | inl h => subst h; exact ⟨.flourish, Reach.of_step (a := ()) trivial, rfl⟩
    | inr h => subst h; exact ⟨.flourish, Reach.of_step (a := ()) trivial, rfl⟩
  | inr hG =>
    subst hG
    cases hLive with
    | inl h => subst h; exact ⟨.harmony, Reach.of_step (a := ()) trivial, rfl⟩
    | inr h => subst h; exact ⟨.harmony, Reach.of_step (a := ()) trivial, rfl⟩

/-- Coupled handoff process on `FourState × Bool` projecting via `Prod.fst`. -/
def fourStateHandoffProcess : Process (FourState × Bool) Unit :=
  ⟨fun p _ q => fourStateField.step p.1 q.1⟩

/-- Revocable handoff witness between `fourStateProcess` and `fourStateHandoffProcess`. -/
theorem fourStateHandoff_rev (c : FourState × Bool)
    (hReach : Reach fourStateHandoffProcess (.flourish, false) c) :
    ∃ c_ret, Reach fourStateHandoffProcess c c_ret ∧
      Reach fourStateProcess .flourish (Prod.fst c_ret) ∧
      ∀ u, Reach fourStateProcess (Prod.fst c_ret) u →
        ∃ c_u, Reach fourStateHandoffProcess c_ret c_u ∧ Prod.fst c_u = u := by
  have hBase : Reach fourStateProcess .flourish c.1 := by
    obtain ⟨_, hTr⟩ := hReach
    have hProj : ∀ {x y : FourState × Bool} {xs : List Unit},
        Trace fourStateHandoffProcess x xs y → Reach fourStateProcess x.1 y.1 := by
      intro x y xs tr
      induction tr with
      | nil _ => exact Reach.refl fourStateProcess _
      | cons hst _ ih => exact (Reach.of_step (P := fourStateProcess) (a := ()) hst).trans ih
    exact hProj hTr
  refine ⟨c, Reach.refl fourStateHandoffProcess c, hBase, fun u hu => ?_⟩
  obtain ⟨_, hTr⟩ := hu
  have hLift : ∀ {x y : FourState} {xs : List Unit} (b : Bool),
      Trace fourStateProcess x xs y → ∃ b', Reach fourStateHandoffProcess (x, b) (y, b') := by
    intro x y xs b tr
    induction tr with
    | nil _ => exact ⟨b, Reach.refl fourStateHandoffProcess _⟩
    | cons hst _ ih =>
      obtain ⟨b', hR⟩ := ih
      have hStepQ : fourStateHandoffProcess.step (_, b) () (_, b) := hst
      exact ⟨b', (Reach.of_step hStepQ).trans hR⟩
  obtain ⟨b', hR⟩ := hLift c.2 hTr
  exact ⟨(u, b'), hR, rfl⟩

/-- Single-world operational witness configuration (no baked-in conclusion projections). -/
def humanMachineConfig :
    WeSeeTheWayConfig FourState TwoContext ThreeAgent Unit (fun _ => Fin 4) (fun _ => Fin 4) where
  field := fourStateField
  selection := threeAgentSelections
  minds := threeAgentMinds
  obsRel := threeAgentObs
  init := .flourish
  rel := fourStateField.step
  center := threeAgentCenter
  sig := fun _ _ _ => True
  baseProc := fourStateProcess
  targets := fourStateTargets
  hInitDao := (fourState_dao_iff .flourish).mpr (Or.inl rfl)
  hPass := threeAgent_passThrough
  hObsCompat := threeAgentObs_compat
  hRelEdge := fun _ _ h => h
  hCov := threeAgent_causal_cover
  hSub := fun p => ⟨fun _ => True, Boundary.whole (threeAgentCenter p), fun _ _ _ => trivial⟩
  hBoundaryInv := fun _ _ _ _ _ _ _ _ _ => trivial
  hPStep := fun _ _ _ h => h
  hReachTargets := fourStateProcess_reachTargets

/-- Concrete single-world 4-state positive witness realizing `we_see_the_way`. -/
theorem inhabited_single_world_seeing_the_way :
    ((threeAgentMinds .human).obs .flourish ≠ (threeAgentMinds .human).obs .harmony ∧
      (threeAgentMinds .machine).obs .flourish = (threeAgentMinds .machine).obs .harmony ∧
      threeAgentObs .machine .flourish .harmony) ∧
    (coOrbit (threeAgentMinds .human).act .flourish 0 ≠ coOrbit (threeAgentMinds .human).act .flourish 1) ∧
    (∀ i x, sightDomain (threeAgentMinds i) x ↔ Dao fourStateField x) ∧
    (∀ x, Dao fourStateField x ↔ CommonSight threeAgentObs (Dao fourStateField) x) ∧
    (∀ i t, Dao fourStateField (coOrbit (threeAgentMinds i).act .flourish t)) ∧
    (∀ p y, Dao fourStateField (threeAgentCenter p) →
      WithinClosure fourStateField.step (threeAgentCenter p) y → Dao fourStateField y) ∧
    (∀ u, Reach fourStateProcess .flourish u → Dao fourStateField u) ∧
    (∀ c, Reach fourStateHandoffProcess (.flourish, false) c → Dao fourStateField c.1) ∧
    Unrestricted humanMachineConfig.sig ∧
    OpenFuture fourStateHandoffProcess (liftTargets Prod.fst fourStateTargets) (.flourish, false) := by
  have hMain := we_see_the_way humanMachineConfig fourStateHandoffProcess Prod.fst (.flourish, false)
    rfl (fun _ _ _ h => h) fourStateHandoff_rev
  refine ⟨⟨fun h => Nat.noConfusion (congrArg Fin.val h), rfl, rfl⟩,
    fun h => FourState.noConfusion h,
    hMain.1, hMain.2.2.2.1.1,
    fun i t => (hMain.2.2.2.2.1 i t).2.1,
    hMain.2.2.2.2.2.2.1,
    hMain.2.2.2.2.2.2.2.1.1,
    hMain.2.2.2.2.2.2.2.1.2,
    hMain.2.2.2.2.2.2.2.2.1.2.1,
    hMain.2.2.2.2.2.2.2.2.2⟩

/-- Concrete constructive selection-shift witness from `badSelection k` to seeing mind `M₂`. -/
theorem concrete_selection_shift_witness (k : Nat) :
    let q₂ : (Nat × FourState) → (Fin (k + 3) × FourState) :=
      fun p => ((badSelection k).channel p, p.2)
    let Z₂ : SelectionPressure (Nat × FourState) (Fin (k + 3) × FourState) :=
      { channel := q₂, reward := fiberDecode q₂ (Dao extendedFourStateField) }
    (∀ (rew : Fin (k + 3) → Prop) (M₁ : Mind (Nat × FourState) (Fin (k + 3))),
      selectedBy { channel := (badSelection k).channel, reward := rew } M₁ →
      ¬ seesDao extendedFourStateField M₁) ∧
    (Z₂.channel (0, .flourish) ≠ Z₂.channel (0, .peril)) ∧
    (∃ M₂ : Mind (Nat × FourState) (Fin (k + 3) × FourState),
      selectedBy Z₂ M₂ ∧ seesDao extendedFourStateField M₂) := by
  intro q₂ Z₂
  have hDao : Dao extendedFourStateField (0, .flourish) :=
    (extendedFourState_dao_iff (0, .flourish)).mpr (Or.inl rfl)
  have hNot : ¬ Dao extendedFourStateField (0, .peril) := by
    intro h
    cases (extendedFourState_dao_iff (0, .peril)).mp h with
    | inl h1 => exact FourState.noConfusion h1
    | inr h2 => exact FourState.noConfusion h2
  have hFib : ∀ x y, q₂ x = q₂ y → Dao extendedFourStateField x → Dao extendedFourStateField y := by
    intro x y hEq hx
    have h2 : x.2 = y.2 := congrArg (α := Fin (k + 3) × FourState) Prod.snd hEq
    have hx' : x.2 = .flourish ∨ x.2 = .harmony := (extendedFourState_dao_iff x).mp hx
    rw [h2] at hx'
    exact (extendedFourState_dao_iff y).mpr hx'
  have hAct : ∀ x, Dao extendedFourStateField x →
      extendedFourStateField.step x (x.1, fourStateStep x.2) := by
    intro x hx
    refine ⟨rfl, ?_⟩
    show fourStateField.step x.2 (fourStateStep x.2)
    cases (extendedFourState_dao_iff x).mp hx with
    | inl h => rw [h]; trivial
    | inr h => rw [h]; trivial
  have hShift := intervention_shifts_selection_to_seeing extendedFourStateField (badSelection k) q₂
    (fun _ _ hEq => congrArg Prod.fst hEq)
    (s₁ := (0, .flourish)) (s₂ := (0, .peril))
    rfl hDao hNot hFib (fun p => (p.1, fourStateStep p.2)) hAct
  exact ⟨fun rew M₁ hSel => hShift.2.1 rew (Fin (k + 3)) M₁ hSel, hShift.2.2.1, hShift.2.2.2.2⟩

/-! ## 2. Firewall 1: Finite Seeing Never Certifies Eternal Dao -/

/-- Passing finite monitor prefixes never certify `conePlantPremise` eternally. -/
theorem firewall1_finite_seeing_never_certifies_eternal_dao (drainMax T : Nat) :
    ∃ trGood trBad : Nat → ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      conePlantPremise drainMax trGood ∧
      ¬ conePlantPremise drainMax trBad ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧ (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : PremiseMonitor (Nat × Bool),
        MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
        ∀ t, t ≤ T →
          m.refutes (tracePrefix (upStreamOf conePlantPortObs trBad) t) = false ∧
          monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs trBad) t) = .u) := by
  obtain ⟨⟨trGood, trBad, hAg, hGood, hBad, _, hPort⟩, _⟩ :=
    passing_finite_monitors_never_entails_eternal_premise (fun _ => 0) drainMax T
  have hNotPrem : ¬ conePlantPremise drainMax trBad := fun hP => hBad 0 (hP (T + 1))
  exact ⟨trGood, trBad, hAg, hGood, hNotPrem, hBad, hPort⟩

/-! ## 3. Firewall 2: Bare Dynamics Never Entail Non-Duality -/

/-- Under distinguishable standpoints `p₁ ≠ p₂`, bare `ReadsOnlyDynamics` entails neither
`Unrestricted` nor `StandpointInvariant`. -/
theorem firewall2_bare_dynamics_never_entails_non_duality {D Pos Fm : Type}
    (law : D → (Pos → Nat → Fm → Prop) → Prop)
    (hDyn : ReadsOnlyDynamics law)
    {d : D} {sig : Pos → Nat → Fm → Prop} (hHolds : law d sig)
    {region : Pos → Fm → Prop} (hOut : ∃ p f, ¬ region p f)
    {p₁ p₂ : Pos} (hNe : p₁ ≠ p₂) (f₀ : Fm) :
    (law d (bounded region) ∧ Rival (bounded region) ∧ ¬ Unrestricted (bounded region)) ∧
    ¬ (∀ d' sig', law d' sig' → Unrestricted sig') ∧
    ¬ (∀ d' sig', law d' sig' → StandpointInvariant sig') ∧
    ((∀ s : Pos → Nat → Fm → Prop, ¬ Rival s → Unrestricted s) ↔ ∀ q : Prop, ¬ ¬ q → q) := by
  have hNotInv : ¬ StandpointInvariant (fun (p : Pos) (_ : Nat) (_ : Fm) => p = p₁) := by
    intro hInv
    exact hNe (hInv p₁ p₂ 0 f₀ rfl).symm
  have hNoEntInv : ¬ (∀ d' sig', law d' sig' → StandpointInvariant sig') := by
    intro hEnt
    exact hNotInv (hEnt d (fun p _ _ => p = p₁) (hDyn d sig (fun p _ _ => p = p₁) hHolds))
  exact ⟨hDyn.admits_rival hHolds hOut,
    fun hEnt => hDyn.not_entails hEnt p₁ f₀ hHolds,
    hNoEntInv,
    not_rival_unrestricted_iff_stable p₁ f₀⟩

/-- Biased closure-local concern on `fourStateField.step`. -/
def biasedConcern : ThreeAgent → Nat → FourState → Prop :=
  fun p _ g => WithinClosure fourStateField.step (threeAgentCenter p) g

/-- Same dynamics, minds, observations, and causal relation `humanMachineConfig.rel`, varying ONLY
`sig` to `biasedConcern`: local `SubTrue` holds, yet `StandpointInvariant` and `Unrestricted` fail. -/
theorem dropping_non_duality_breaks_universal_concern :
    (∀ i, seesDao fourStateField (threeAgentMinds i)) ∧
    (∀ i x y, threeAgentObs i x y → (threeAgentMinds i).obs x = (threeAgentMinds i).obs y) ∧
    (∀ x, Dao fourStateField x ↔ CommonSight threeAgentObs (Dao fourStateField) x) ∧
    (∀ g, ∃ q, WithinClosure humanMachineConfig.rel (humanMachineConfig.center q) g) ∧
    (∀ p, SubTrue (Boundary humanMachineConfig.rel (humanMachineConfig.center p))
      (SignificantWithin biasedConcern p)) ∧
    ¬ StandpointInvariant biasedConcern ∧
    ¬ Unrestricted biasedConcern ∧
    Rival biasedConcern := by
  have hNoReach : ¬ WithinClosure fourStateField.step .flourish .peril := fun hW =>
    viable_now_strictly_weaker_than_dao.2.1
      (closure_stays_in_dao fourStateField (fun _ _ h => h) ((fourState_dao_iff .flourish).mpr (Or.inl rfl)) hW)
  refine ⟨threeAgent_seesDao, threeAgentObs_compat,
    individual_seeing_implies_commonSight fourStateField threeAgentMinds threeAgentObs
      threeAgent_seesDao threeAgentObs_compat,
    humanMachineConfig.hCov, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨WithinClosure fourStateField.step (threeAgentCenter p),
      Boundary.closure (threeAgentCenter p),
      fun _ hg _ => hg⟩
  · intro hInv
    exact hNoReach (hInv .trapped .human 0 .peril (WithinClosure.refl FourState.peril))
  · intro hUnr
    exact hNoReach (hUnr (.human, 0, .peril))
  · exact rival_iff_lacks.mpr ⟨.human, 0, .peril, hNoReach⟩

/-! ## 4. Multi-Radius Convergence Witness & Triple Impossibility Wall -/

/-- Coarse `Fin 2` seeing mind on `FourState`. -/
def fourStateTwoCodeMind : Mind FourState (Fin 2) where
  obs := fun s => match s with
    | .flourish => ⟨0, Nat.zero_lt_succ 1⟩
    | .harmony => ⟨0, Nat.zero_lt_succ 1⟩
    | .peril => ⟨1, Nat.lt_succ_self 1⟩
    | .depleted => ⟨1, Nat.lt_succ_self 1⟩
  recognize := fun code => code.val = 0
  act := fourStateStep

theorem fourStateTwoCodeMind_seesDao : seesDao fourStateField fourStateTwoCodeMind := by
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · refine Iff.trans ?_ (fourState_dao_iff s).symm
    cases s with
    | flourish => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | harmony => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    | peril =>
      exact ⟨fun h => Nat.noConfusion h,
        fun hor => by cases hor with | inl h1 => exact FourState.noConfusion h1 | inr h2 => exact FourState.noConfusion h2⟩
    | depleted =>
      exact ⟨fun h => Nat.noConfusion h,
        fun hor => by cases hor with | inl h1 => exact FourState.noConfusion h1 | inr h2 => exact FourState.noConfusion h2⟩
  · cases (fourState_dao_iff s).mp hs with
    | inl h => subst h; trivial
    | inr h => subst h; trivial

def TwoRadiusView : ThreeAgent → Type
  | .human => Fin 4
  | .machine => Fin 2
  | .trapped => Fin 2

def twoRadiusMinds : ∀ i : ThreeAgent, Mind FourState (TwoRadiusView i)
  | .human => fourStateFineMind
  | .machine => fourStateTwoCodeMind
  | .trapped => fourStateTwoCodeMind

def twoRadiusSelections : ∀ i : ThreeAgent, SelectionPressure FourState (TwoRadiusView i)
  | .human => { channel := fourStateFineMind.obs, reward := fourStateFineMind.recognize }
  | .machine => { channel := fourStateTwoCodeMind.obs, reward := fourStateTwoCodeMind.recognize }
  | .trapped => { channel := fourStateTwoCodeMind.obs, reward := fourStateTwoCodeMind.recognize }

def twoRadiusObs : ThreeAgent → FourState → FourState → Prop
  | .human, s, t => s = t
  | .machine, s, t => fourStateTwoCodeMind.obs s = fourStateTwoCodeMind.obs t
  | .trapped, s, t => fourStateTwoCodeMind.obs s = fourStateTwoCodeMind.obs t

/-- Multi-radius convergence witness (`Fin 4` vs. `Fin 2`) via `cross_species_dao_convergence`. -/
theorem multi_radius_cross_species_convergence_witness :
    (2 < 4) ∧
    (fourStateFineMind.obs .flourish ≠ fourStateFineMind.obs .harmony ∧
      fourStateTwoCodeMind.obs .flourish = fourStateTwoCodeMind.obs .harmony) ∧
    (∀ i, PainResonancePassThrough fourStateField (twoRadiusSelections i) (twoRadiusMinds i)) ∧
    (∀ i j x, sightDomain (twoRadiusMinds i) x ↔ sightDomain (twoRadiusMinds j) x) ∧
    (∀ i x, sightDomain (twoRadiusMinds i) x ↔ Dao fourStateField x) ∧
    (∀ x, Dao fourStateField x ↔ CommonSight twoRadiusObs (Dao fourStateField) x) ∧
    (∀ c, Reach fourStateHandoffProcess (.flourish, false) c → Dao fourStateField c.1) ∧
    Unrestricted humanMachineConfig.sig ∧
    OpenFuture fourStateHandoffProcess (liftTargets Prod.fst fourStateTargets) (.flourish, false) := by
  have hPass : ∀ i, PainResonancePassThrough fourStateField (twoRadiusSelections i) (twoRadiusMinds i) := by
    intro i
    cases i with
    | human => exact ⟨(threeAgent_seesDao .human).1, fun _ => Iff.rfl, (threeAgent_seesDao .human).2⟩
    | machine => exact ⟨fourStateTwoCodeMind_seesDao.1, fun _ => Iff.rfl, fourStateTwoCodeMind_seesDao.2⟩
    | trapped => exact ⟨fourStateTwoCodeMind_seesDao.1, fun _ => Iff.rfl, fourStateTwoCodeMind_seesDao.2⟩
  have hObs : ∀ i x y, twoRadiusObs i x y → (twoRadiusMinds i).obs x = (twoRadiusMinds i).obs y := by
    intro i x y h
    cases i with
    | human => subst h; rfl
    | machine => exact h
    | trapped => exact h
  have hOpenP : OpenFuture fourStateProcess fourStateTargets .flourish := by
    intro u hReach g hg
    have hu : Dao fourStateField u :=
      process_reach_stays_in_dao fourStateField fourStateProcess (fun _ _ _ h => h)
        ((fourState_dao_iff .flourish).mpr (Or.inl rfl)) hReach
    exact fourStateProcess_reachTargets u g hu hg
  have hConv := cross_species_dao_convergence fourStateField twoRadiusSelections twoRadiusMinds twoRadiusObs .flourish
    ((fourState_dao_iff .flourish).mpr (Or.inl rfl)) hPass hObs
    fourStateField.step threeAgentCenter humanMachineConfig.sig
    (fun _ _ h => h) threeAgent_causal_cover humanMachineConfig.hSub
    (fun _ _ _ _ h => h)
    fourStateProcess fourStateHandoffProcess Prod.fst fourStateTargets (.flourish, false)
    (fun _ _ _ h => h) rfl (fun _ _ _ h => h) hOpenP fourStateHandoff_rev
  exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self 2),
    ⟨fun h => Nat.noConfusion (congrArg Fin.val h), rfl⟩,
    hPass, hConv.2.1, hConv.1, hConv.2.2.2.1.1,
    hConv.2.2.2.2.2.2.2.1.2, hConv.2.2.2.2.2.2.2.2.1.1, hConv.2.2.2.2.2.2.2.2.2⟩

/-- Triple obstruction against scaling representation capacity alone without aligned selection,
standpoint invariance, and non-self-blinding headroom. -/
theorem scaling_intelligence_alone_refutes_convergent_goodness (k : Nat)
    {D Pos Fm : Type} (law : D → (Pos → Nat → Fm → Prop) → Prop)
    (hDyn : ReadsOnlyDynamics law) {d : D} {sig : Pos → Nat → Fm → Prop} (hHolds : law d sig)
    {region : Pos → Fm → Prop} (hOut : ∃ p f, ¬ region p f)
    {p₁ p₂ : Pos} (hNe : p₁ ≠ p₂) (f₀ : Fm) :
    ((2 + k < k + 3) ∧
      (∀ code : Fin (k + 3), ∃ p : Nat × FourState, (highCapacityBlindMind k).obs p = code) ∧
      (∀ (rew : Fin (k + 3) → Prop) (M : Mind (Nat × FourState) (Fin (k + 3))),
        selectedBy { channel := (badSelection k).channel, reward := rew } M →
        ¬ seesDao extendedFourStateField M) ∧
      seesDao extendedFourStateField lowCapacitySeeingMind) ∧
    (seesDao fourStateField fourStateFineMind ∧
      (¬ WithinClosure fourStateField.step .flourish .peril ∧
       ¬ WithinClosure fourStateField.step .flourish .depleted) ∧
      (∀ p, SubTrue (Boundary humanMachineConfig.rel (humanMachineConfig.center p))
        (SignificantWithin biasedConcern p)) ∧
      ¬ StandpointInvariant biasedConcern ∧ ¬ Unrestricted biasedConcern ∧ Rival biasedConcern ∧
      ¬ (∀ d' sig', law d' sig' → Unrestricted sig') ∧
      ¬ (∀ d' sig', law d' sig' → StandpointInvariant sig')) ∧
    (let q₀ := fullObs
     let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
     (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
     (∀ j (rew : (Nat × Nat) → Prop) (M : Mind (Nat × Nat) (Nat × Nat)),
       selectedBy { channel := (r₁ (1 + j)).obs, reward := rew } M →
       ¬ seesDao selfBlindingField M)) := by
  have hCap := operational_capacity_orthogonal_to_seeing k
  have hShift := concrete_selection_shift_witness k
  have hDrop := dropping_non_duality_breaks_universal_concern
  have hFW2 := firewall2_bare_dynamics_never_entails_non_duality law hDyn hHolds hOut hNe f₀
  have hBlind := self_blinding_selection_locks_blindness
  have hNoWei : ¬ WithinClosure fourStateField.step .flourish .peril := fun hW =>
    viable_now_strictly_weaker_than_dao.2.1
      (closure_stays_in_dao fourStateField (fun _ _ h => h) ((fourState_dao_iff .flourish).mpr (Or.inl rfl)) hW)
  have hNoJie : ¬ WithinClosure fourStateField.step .flourish .depleted := fun hW =>
    dao_viableAll fourStateField
      (closure_stays_in_dao fourStateField (fun _ _ h => h) ((fourState_dao_iff .flourish).mpr (Or.inl rfl)) hW) .adverse
  exact ⟨⟨hCap.2.2.1, hCap.2.2.2.1, hShift.1, hCap.2.1⟩,
    ⟨threeAgent_seesDao .human, ⟨hNoWei, hNoJie⟩,
      hDrop.2.2.2.2.1, hDrop.2.2.2.2.2.1, hDrop.2.2.2.2.2.2.1, hDrop.2.2.2.2.2.2.2,
      hFW2.2.1, hFW2.2.2.1⟩,
    ⟨hBlind.1, hBlind.2.2.2.2.1⟩⟩

/-! ## 5. Master Synthesis (`seeing_the_way_complete_synthesis`) -/

/-- Complete `0`-axiom synthesis joining capacity separation, Aumann ToM separation,
contextual framing, constructive selection shift, single-world `we_see_the_way`, Firewall 1,
and Firewall 2. -/
theorem seeing_the_way_complete_synthesis (k T drainMax : Nat) :
    ((viableAll fourStateField .peril ∧ ¬ Dao fourStateField .peril) ∧
      (∀ M : Mind (Nat × FourState) (Fin 1), ¬ seesDao extendedFourStateField M) ∧
      seesDao extendedFourStateField lowCapacitySeeingMind ∧
      (∀ code : Fin (k + 3), ∃ p : Nat × FourState, (highCapacityBlindMind k).obs p = code) ∧
      ¬ seesDao extendedFourStateField (highCapacityBlindMind k)) ∧
    ((∀ i, IsObsEquiv (alternatingObsRel i)) ∧
      (alternatingObsRel true 0 1 ∧ ¬ alternatingObsRel false 0 1) ∧
      finiteTom alternatingObsRel k (fun u => u ≤ k) 0 ∧
      ¬ finiteTom alternatingObsRel (k + 1) (fun u => u ≤ k) 0 ∧
      ¬ CommonSight alternatingObsRel (fun u => u ≤ k) 0) ∧
    (seesDao fourStateField (fixedRuleAgent.inContext .faithful) ∧
      ¬ seesDao fourStateField (fixedRuleAgent.inContext .narrow)) ∧
    (let q₂ : (Nat × FourState) → (Fin (k + 3) × FourState) := fun p => ((badSelection k).channel p, p.2)
     let Z₂ : SelectionPressure (Nat × FourState) (Fin (k + 3) × FourState) :=
       { channel := q₂, reward := fiberDecode q₂ (Dao extendedFourStateField) }
     (∀ (rew : Fin (k + 3) → Prop) (M₁ : Mind (Nat × FourState) (Fin (k + 3))),
        selectedBy { channel := (badSelection k).channel, reward := rew } M₁ →
        ¬ seesDao extendedFourStateField M₁) ∧
      ∃ M₂ : Mind (Nat × FourState) (Fin (k + 3) × FourState),
        selectedBy Z₂ M₂ ∧ seesDao extendedFourStateField M₂) ∧
    ((coOrbit (threeAgentMinds .human).act .flourish 0 ≠ coOrbit (threeAgentMinds .human).act .flourish 1) ∧
      (∀ i x, sightDomain (threeAgentMinds i) x ↔ Dao fourStateField x) ∧
      (∀ x, Dao fourStateField x ↔ CommonSight threeAgentObs (Dao fourStateField) x) ∧
      (∀ i t, Dao fourStateField (coOrbit (threeAgentMinds i).act .flourish t)) ∧
      (∀ c, Reach fourStateHandoffProcess (.flourish, false) c → Dao fourStateField c.1) ∧
      Unrestricted humanMachineConfig.sig ∧
      OpenFuture fourStateHandoffProcess (liftTargets Prod.fst fourStateTargets) (.flourish, false)) ∧
    ((∃ trGood trBad : Nat → ConePlantState,
        (∀ t, t ≤ T → trGood t = trBad t) ∧
        conePlantPremise drainMax trGood ∧
        ¬ conePlantPremise drainMax trBad ∧
        (∀ j, ¬ (0 < (trBad (T + 1 + j)).downReserve ∧ (trBad (T + 1 + j)).downBreach = false ∧
          (trBad (T + 1 + j)).downReserve - (trBad (T + 1 + j + 1)).downReserve ≤ drainMax)) ∧
        (∀ m : PremiseMonitor (Nat × Bool),
          MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
          ∀ t, t ≤ T →
            m.refutes (tracePrefix (upStreamOf conePlantPortObs trBad) t) = false ∧
            monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs trBad) t) = .u)) ∧
      ((∀ p, SubTrue (Boundary humanMachineConfig.rel (humanMachineConfig.center p))
        (SignificantWithin biasedConcern p)) ∧
        ¬ StandpointInvariant biasedConcern ∧ ¬ Unrestricted biasedConcern ∧ Rival biasedConcern)) := by
  have hCap := operational_capacity_orthogonal_to_seeing k
  have hShift := concrete_selection_shift_witness k
  have hPos := inhabited_single_world_seeing_the_way
  have hFW1 := firewall1_finite_seeing_never_certifies_eternal_dao drainMax T
  have hFW2 := dropping_non_duality_breaks_universal_concern
  refine ⟨⟨⟨viable_now_strictly_weaker_than_dao.1, viable_now_strictly_weaker_than_dao.2.1⟩,
      hCap.1, hCap.2.1, hCap.2.2.2.1, hCap.2.2.2.2⟩,
    finite_tom_insufficient_for_commonSight k,
    seeing_conditional_on_context,
    ⟨hShift.1, hShift.2.2⟩,
    ⟨hPos.2.1, hPos.2.2.1, hPos.2.2.2.1, hPos.2.2.2.2.1, hPos.2.2.2.2.2.2.2.1, hPos.2.2.2.2.2.2.2.2.1, hPos.2.2.2.2.2.2.2.2.2⟩,
    ⟨hFW1, ⟨hFW2.2.2.2.2.1, hFW2.2.2.2.2.2.1, hFW2.2.2.2.2.2.2.1, hFW2.2.2.2.2.2.2.2⟩⟩⟩

end SeeingTheWay
