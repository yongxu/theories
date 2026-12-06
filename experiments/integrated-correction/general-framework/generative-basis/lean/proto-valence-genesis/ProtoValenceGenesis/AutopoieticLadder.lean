import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Blanket

/-!
# Autopoietic Ladder: L0 Stone → L1 Flame → L2 Thermostat → L3 Autopoietic Reflex (`ProtoValenceGenesis.AutopoieticLadder`)

Part 1 of `PV1` (`0` axioms `[]`, `0` `propext`, `0` `Classical.choice`, `0` `sorry`, `0` warnings).
Formalizes the minimal dynamical separation across four persistence regimes over
`Becoming.Viability.Kernel` and `Becoming.Blanket.Blanketed`:

1. **L0 Stone (`PassiveViable`):** Survives eternally under `passiveAct`, lacks active
   autopoietic control (`stone_passive_viable_not_autopoietic`).
2. **L1 Flame (`¬ HasActionBranch`):** Open dissipative process whose transitions ignore actions
   (`∀ s a₁ a₂, stepS s a₁ = stepS s a₂`), hence cannot support active control
   (`flame_dissipative_no_branch_not_autopoietic`).
3. **L2 Thermostat (`DecoupledTarget` on `Becoming.Blanket.Blanketed`):** Holds an external
   setpoint along `b.course` and obeys `Blanketed.agent_through_sensory`, yet keeps `ctrlPowered`
   active even at a broken setpoint state, refuting `MetabolicallyClosed` and `AutopoieticControl`
   (`thermostat_holds_target_yet_decoupled`).
4. **L3 Autopoietic Reflex (`AutopoieticControl`):** Non-passively-viable, has genuine action
   branching, keeps `Becoming.Viability.Kernel` via active feedback, and obeys metabolic closure
   `ctrlPowered ↔ viable` (`autopoietic_reflex_witness_strictly_separates_L0_L1_L2`,
   `autopoietic_control_requires_active_choice_and_self_coupling`).

## Scope & Limitations (Rule 2)

- **Proved here:** Constructive structural separations and concrete discrete witnesses over
  deterministic `MetabolicSystem` transitions, `Becoming.Viability.Kernel`, and
  `Becoming.Blanket.Blanketed`.
- **Not proved & failure walls:** Does not establish empirical correspondence to biological cells
  or physical thermostats outside these discrete transition models, nor does it show that L3
  myopic reflex survives delayed cliffs (addressed in `MultiChannelAndBudget` and
  `AnticipatoryPullback`).
-/

namespace ProtoValenceGenesis.AutopoieticLadder

open Becoming
open Becoming.Kernel.Modal

/-! ## 1. Metabolic Systems and Controlled Processes -/

/-- A discrete metabolic control system with state `S`, sensory type `I`, action type `A`,
sensor map `sense`, viability guard `viable`, passive baseline action `passiveAct`, transition
`stepS`, and controller power condition `ctrlPowered`. -/
structure MetabolicSystem (S I A : Type) where
  sense : S → I
  viable : S → Prop
  passiveAct : A
  stepS : S → A → S
  ctrlPowered : S → Prop

/-- One step under the passive baseline action `sys.passiveAct`. -/
def passiveStep {S I A : Type} (sys : MetabolicSystem S I A) (s : S) : S :=
  sys.stepS s sys.passiveAct

/-- Passive transition process on `S`. -/
def passiveProcess {S I A : Type} (sys : MetabolicSystem S I A) : Generative.Process S Unit :=
  Becoming.detProcess (passiveStep sys)

/-- One step under an observation-driven controller `ctrl : I → A`. -/
def closedLoopStep {S I A : Type} (sys : MetabolicSystem S I A) (ctrl : I → A) (s : S) : S :=
  sys.stepS s (ctrl (sys.sense s))

/-- Controlled transition process on `S`. -/
def controlledProcess {S I A : Type} (sys : MetabolicSystem S I A) (ctrl : I → A) :
    Generative.Process S Unit :=
  Becoming.detProcess (closedLoopStep sys ctrl)

/-! ## 2. The Four-Rung Persistence Predicate Stack (L0–L3) -/

/-- **L0 (`PassiveViable`):** Every state reachable under `passiveProcess sys` from `s₀` stays
viable (`Becoming.Viability.Kernel`). -/
def PassiveViable {S I A : Type} (sys : MetabolicSystem S I A) (s₀ : S) : Prop :=
  Becoming.Viability.Kernel (passiveProcess sys) sys.viable s₀

/-- Local action branching at state `s`: two actions lead to distinct next states. -/
def HasActionBranchAt {S I A : Type} (sys : MetabolicSystem S I A) (s : S) : Prop :=
  ∃ a₁ a₂ : A, sys.stepS s a₁ ≠ sys.stepS s a₂

/-- **L1 Separator (`HasActionBranch`):** At least one state admits distinct next states under
distinct actions. -/
def HasActionBranch {S I A : Type} (sys : MetabolicSystem S I A) : Prop :=
  ∃ s : S, HasActionBranchAt sys s

/-- **Self-Coupling (`MetabolicallyClosed`):** Controller power holds if and only if the system
is viable. -/
def MetabolicallyClosed {S I A : Type} (sys : MetabolicSystem S I A) : Prop :=
  ∀ s : S, sys.ctrlPowered s ↔ sys.viable s

/-- **L2 Separator (`DecoupledTarget`):** Some non-viable state still leaves the controller
powered (allo-powered / decoupled from organismic viability). -/
def DecoupledTarget {S I A : Type} (sys : MetabolicSystem S I A) : Prop :=
  ∃ s : S, sys.ctrlPowered s ∧ ¬ sys.viable s

/-- **L3 (`AutopoieticControl`):** Not passively viable, actively sustains `Viability.Kernel`,
possesses action branching, and is metabolically closed (`ctrlPowered ↔ viable`). -/
structure AutopoieticControl {S I A : Type} (sys : MetabolicSystem S I A)
    (ctrl : I → A) (s₀ : S) : Prop where
  notPassive : ¬ PassiveViable sys s₀
  kernel : Becoming.Viability.Kernel (controlledProcess sys ctrl) sys.viable s₀
  hasBranch : HasActionBranch sys
  closed : MetabolicallyClosed sys

/-- Any decoupled target refutes metabolic closure. -/
theorem decoupled_refutes_closed {S I A : Type} {sys : MetabolicSystem S I A}
    (hDec : DecoupledTarget sys) (hClosed : MetabolicallyClosed sys) : False :=
  match hDec with
  | ⟨s, hPow, hNotViab⟩ => hNotViab ((hClosed s).mp hPow)

/-- Every `Trace` of `passiveProcess` stays inside `controlledProcess` whenever the controller
matches `passiveAct` at every reachable passive state. -/
theorem passive_trace_in_controlled_if_agree {S I A : Type}
    (sys : MetabolicSystem S I A) (ctrl : I → A) (s₀ : S)
    (hAgree : ∀ t : S, Becoming.Reach (passiveProcess sys) s₀ t →
      sys.stepS t (ctrl (sys.sense t)) = sys.stepS t sys.passiveAct) :
    ∀ {u t : S} {w : List Unit},
      Becoming.Reach (passiveProcess sys) s₀ u →
      Becoming.Reach (controlledProcess sys ctrl) s₀ u →
      Generative.Trace (passiveProcess sys) u w t →
      Becoming.Reach (controlledProcess sys ctrl) s₀ t
  | u, _, [], _, hCu, .nil _ => hCu
  | u, t, _ :: ws, hPu, hCu, .cons hStep hRest => by
    have hStepEq : _ = sys.stepS u sys.passiveAct := hStep
    have hStepP : (passiveProcess sys).step u () _ := hStepEq
    have hStepC : (controlledProcess sys ctrl).step u () _ :=
      hStepEq.trans (hAgree u hPu).symm
    exact passive_trace_in_controlled_if_agree sys ctrl s₀ hAgree
      (Becoming.Reach.trans hPu (Becoming.Reach.of_step hStepP))
      (Becoming.Reach.trans hCu (Becoming.Reach.of_step hStepC))
      hRest

/-- Non-passive viability together with an active viability kernel constructively forces
controller-passive divergence on the passive reach (and refutes branchlessness). -/
theorem kernel_non_passive_forces_divergence {S I A : Type}
    {sys : MetabolicSystem S I A} {ctrl : I → A} {s₀ : S}
    (hNotPassive : ¬ PassiveViable sys s₀)
    (hKernel : Becoming.Viability.Kernel (controlledProcess sys ctrl) sys.viable s₀) :
    ¬ (∀ t : S, Becoming.Reach (passiveProcess sys) s₀ t →
      sys.stepS t (ctrl (sys.sense t)) = sys.stepS t sys.passiveAct) := by
  intro hAgree
  apply hNotPassive
  intro t ⟨w, hTr⟩
  have hReachC : Becoming.Reach (controlledProcess sys ctrl) s₀ t :=
    passive_trace_in_controlled_if_agree sys ctrl s₀ hAgree
      (Becoming.Reach.refl _ s₀) (Becoming.Reach.refl _ s₀) hTr
  exact hKernel t hReachC

/-! ## 3. L0 Stone Witness -/

/-- **L0 Stone:** A rock sitting at constant structural integrity `1`, invariant under `passiveAct`,
with no controller power (`ctrlPowered := False`). -/
def stoneSys : MetabolicSystem Nat Unit Unit where
  sense _ := ()
  viable r := 1 ≤ r
  passiveAct := ()
  stepS r _ := r
  ctrlPowered _ := False

/-- Initial state of the L0 stone. -/
def stoneInit : Nat := 1

/-- Stone keeps `1 ≤ r` under `passiveProcess` via a `Viability.Certificate`. -/
theorem stone_passive_viable_not_autopoietic :
    PassiveViable stoneSys stoneInit ∧
    ¬ HasActionBranch stoneSys ∧
    ∀ ctrl, ¬ AutopoieticControl stoneSys ctrl stoneInit := by
  have hCert : Becoming.Viability.Certificate (passiveProcess stoneSys) stoneSys.viable
      (fun r => 1 ≤ r) :=
    { within := fun _ h => h
      closed := fun _ _ t hStep hLe => by
        have hEq : t = _ := hStep
        subst hEq
        exact hLe }
  have hPass : PassiveViable stoneSys stoneInit :=
    hCert.kernel (Nat.le_refl 1)
  have hNoBranch : ¬ HasActionBranch stoneSys := by
    intro ⟨_, a₁, a₂, hNeq⟩
    exact hNeq rfl
  have hNotAuto : ∀ ctrl, ¬ AutopoieticControl stoneSys ctrl stoneInit := by
    intro ctrl hAuto
    exact hAuto.notPassive hPass
  exact ⟨hPass, hNoBranch, hNotAuto⟩

/-! ## 4. L1 Flame Witness -/

/-- **L1 Flame:** An open dissipative process whose single action type `Unit` offers no branch:
every step drains reserve by `1` regardless of action. -/
def flameSys : MetabolicSystem Nat Nat Unit where
  sense r := r
  viable r := 1 ≤ r
  passiveAct := ()
  stepS r _ := r - 1
  ctrlPowered r := 1 ≤ r

/-- Initial fuel of the L1 flame witness. -/
def flameInit : Nat := 2

/-- Flame lacks any action branch, fails passive viability in two steps, and cannot be
autopoietic under any controller or initial state. -/
theorem flame_dissipative_no_branch_not_autopoietic :
    ¬ HasActionBranch flameSys ∧
    ¬ PassiveViable flameSys flameInit ∧
    ∀ ctrl s₀, ¬ AutopoieticControl flameSys ctrl s₀ := by
  have hNoBranch : ¬ HasActionBranch flameSys := by
    intro ⟨_, a₁, a₂, hNeq⟩
    cases a₁
    cases a₂
    exact hNeq rfl
  have hNotPass : ¬ PassiveViable flameSys flameInit := by
    intro hPass
    have hReach : Becoming.Reach (passiveProcess flameSys) flameInit 0 :=
      ⟨[(), ()], .cons (m := 1) rfl (.cons (m := 0) rfl (.nil 0))⟩
    exact Nat.not_succ_le_zero 0 (hPass 0 hReach)
  have hNotAuto : ∀ ctrl s₀, ¬ AutopoieticControl flameSys ctrl s₀ := by
    intro ctrl s₀ hAuto
    exact hNoBranch hAuto.hasBranch
  exact ⟨hNoBranch, hNotPass, hNotAuto⟩

/-! ## 5. L2 Thermostat Witness (on `Becoming.Blanket.Blanketed`) -/

/-- Blanket coupling of a thermostat: `internal : Bool` is external wall-power status,
`sensory : Nat` reads room temperature `external`, `active : Bool` is heater command (`true`
regulates toward `20`, `false` lets room cool), and `external : Nat` is room temperature. -/
def thermBlanket : Becoming.Blanket.Blanketed Bool Nat Bool Nat where
  nextInternal i _ _ := i
  nextSensory _ _ e := e
  nextActive _ s _ := Nat.ble s 20
  nextExternal _ a e :=
    if a then (if Nat.blt e 20 then e + 1 else if Nat.blt 20 e then e - 1 else 20)
    else e - 1

/-- Setpoint-holding blanket initial parts: wall-powered (`true`), sensed `20`, active `true`,
external room temperature `20`. -/
def thermBlanketInit : Becoming.Blanket.Parts Bool Nat Bool Nat :=
  ⟨true, 20, true, 20⟩

/-- `thermBlanketInit` is a fixed point of `thermBlanket.step`. -/
theorem thermBlanket_step_init : thermBlanket.step thermBlanketInit = thermBlanketInit :=
  rfl

/-- Every step along `thermBlanket.course thermBlanketInit` remains at `thermBlanketInit`. -/
theorem thermBlanket_course_eq :
    ∀ n : Nat, thermBlanket.course thermBlanketInit n = thermBlanketInit
  | 0 => rfl
  | n + 1 =>
    (congrArg thermBlanket.step (thermBlanket_course_eq n)).trans thermBlanket_step_init

/-- Every step along `thermBlanket.course thermBlanketInit` holds `(sensory = 20, external = 20, internal = true)`. -/
theorem thermBlanket_course_holds (n : Nat) :
    (thermBlanket.course thermBlanketInit n).sensory = 20 ∧
    (thermBlanket.course thermBlanketInit n).external = 20 ∧
    (thermBlanket.course thermBlanketInit n).internal = true := by
  have hEq := thermBlanket_course_eq n
  have hS : (thermBlanket.course thermBlanketInit n).sensory = 20 :=
    congrArg Becoming.Blanket.Parts.sensory hEq
  have hE : (thermBlanket.course thermBlanketInit n).external = 20 :=
    congrArg Becoming.Blanket.Parts.external hEq
  have hI : (thermBlanket.course thermBlanketInit n).internal = true :=
    congrArg Becoming.Blanket.Parts.internal hEq
  exact ⟨hS, hE, hI⟩

/-- `MetabolicSystem` induced by `thermBlanket` where `viable` requires the setpoint `external = 20`
while `ctrlPowered` tracks wall-power `internal = true`. -/
def thermostatSys : MetabolicSystem (Becoming.Blanket.Parts Bool Nat Bool Nat) Nat Bool where
  sense p := p.sensory
  viable p := p.external = 20
  passiveAct := false
  stepS p a := thermBlanket.step ⟨p.internal, p.sensory, a, p.external⟩
  ctrlPowered p := p.internal = true

/-- Broken-setpoint state (`external = 0`) where wall power (`internal = true`) stays on. -/
def thermBrokenState : Becoming.Blanket.Parts Bool Nat Bool Nat :=
  ⟨true, 0, false, 0⟩

/-- **Thermostat Holds Target Yet Decoupled (`thermostat_holds_target_yet_decoupled`):**
Directly on `Becoming.Blanket.Blanketed`, `thermBlanket` holds the target sensed value `20` along
`thermBlanket.course thermBlanketInit` and propagates internal/active states strictly through
`Blanketed.agent_through_sensory`, yet `thermostatSys` satisfies `DecoupledTarget` (controller stays
powered at `thermBrokenState` where setpoint breaks) and therefore refutes `AutopoieticControl`
for every controller and initial state. -/
theorem thermostat_holds_target_yet_decoupled :
    (∀ n, (thermBlanket.course thermBlanketInit n).sensory = 20) ∧
    (∀ (x y : Becoming.Blanket.Parts Bool Nat Bool Nat) (n : Nat),
      x.internal = y.internal → x.active = y.active →
      (∀ k, k < n → (thermBlanket.course x k).sensory = (thermBlanket.course y k).sensory) →
      (thermBlanket.course x n).internal = (thermBlanket.course y n).internal ∧
      (thermBlanket.course x n).active = (thermBlanket.course y n).active) ∧
    DecoupledTarget thermostatSys ∧
    ∀ ctrl s₀, ¬ AutopoieticControl thermostatSys ctrl s₀ := by
  have hCourse : ∀ n, (thermBlanket.course thermBlanketInit n).sensory = 20 :=
    fun n => (thermBlanket_course_holds n).1
  have hSensory : ∀ (x y : Becoming.Blanket.Parts Bool Nat Bool Nat) (n : Nat),
      x.internal = y.internal → x.active = y.active →
      (∀ k, k < n → (thermBlanket.course x k).sensory = (thermBlanket.course y k).sensory) →
      (thermBlanket.course x n).internal = (thermBlanket.course y n).internal ∧
      (thermBlanket.course x n).active = (thermBlanket.course y n).active :=
    fun x y n hI hA hS => thermBlanket.agent_through_sensory hI hA n hS
  have hDec : DecoupledTarget thermostatSys :=
    ⟨thermBrokenState, rfl, fun hEq => Nat.noConfusion hEq⟩
  have hNotAuto : ∀ ctrl s₀, ¬ AutopoieticControl thermostatSys ctrl s₀ := by
    intro ctrl s₀ hAuto
    exact decoupled_refutes_closed hDec hAuto.closed
  exact ⟨hCourse, hSensory, hDec, hNotAuto⟩

/-! ## 6. L3 Autopoietic Reflex Witness & Strict Ladder Separation -/

/-- **L3 Autopoietic Reflex:** Reserve `r : Nat`, viable iff `1 ≤ r`, senses low reserve
`r < 2`, passive action drains `1` per step, active action (`true`) repairs `+1` only when
alive (`1 ≤ r`), and `ctrlPowered r ↔ 1 ≤ r` enforces metabolic closure. -/
def reflexSys : MetabolicSystem Nat Bool Bool where
  sense r := Nat.blt r 2
  viable r := 1 ≤ r
  passiveAct := false
  stepS r a := if Nat.ble 1 r then (if a then r + 1 else r - 1) else 0
  ctrlPowered r := 1 ≤ r

/-- Reflex controller: act actively (`true`) whenever reserve is sensed below `2`. -/
def reflexCtrl (low : Bool) : Bool := low

/-- Starting reserve of the L3 reflex witness. -/
def reflexInit : Nat := 2

/-- Closed-loop step of `reflexSys` under `reflexCtrl` preserves `{r | 1 ≤ r}`. -/
theorem reflex_step_preserves_viable :
    ∀ r : Nat, 1 ≤ r → 1 ≤ closedLoopStep reflexSys reflexCtrl r
  | 0, hr => absurd hr (Nat.not_succ_le_zero 0)
  | 1, _ => Nat.le_trans (Nat.le_succ 1) (Nat.le_refl 2)
  | k + 2, _ => Nat.succ_le_succ (Nat.zero_le k)

/-- **L3 Witness Strictly Separates L0, L1, L2 (`autopoietic_reflex_witness_strictly_separates_L0_L1_L2`):**
`reflexSys` under `reflexCtrl` from `reflexInit` satisfies `AutopoieticControl` (including
`Viability.Kernel`), while failing `PassiveViable` (L0), possessing `HasActionBranch` (L1), and
refuting `DecoupledTarget` (L2). -/
theorem autopoietic_reflex_witness_strictly_separates_L0_L1_L2 :
    AutopoieticControl reflexSys reflexCtrl reflexInit ∧
    ¬ PassiveViable reflexSys reflexInit ∧
    HasActionBranch reflexSys ∧
    ¬ DecoupledTarget reflexSys := by
  have hNotPass : ¬ PassiveViable reflexSys reflexInit := by
    intro hPass
    have hStep1 : (passiveProcess reflexSys).step 2 () 1 := rfl
    have hStep2 : (passiveProcess reflexSys).step 1 () 0 := rfl
    have hReach0 : Becoming.Reach (passiveProcess reflexSys) reflexInit 0 :=
      ⟨[(), ()], .cons hStep1 (.cons hStep2 (.nil 0))⟩
    exact Nat.not_succ_le_zero 0 (hPass 0 hReach0)
  have hCert : Becoming.Viability.Certificate (controlledProcess reflexSys reflexCtrl)
      reflexSys.viable (fun r => 1 ≤ r) :=
    { within := fun _ h => h
      closed := fun s _ t hStep hs => by
        have hEq : t = closedLoopStep reflexSys reflexCtrl s := hStep
        exact hEq ▸ reflex_step_preserves_viable s hs }
  have hKernel : Becoming.Viability.Kernel (controlledProcess reflexSys reflexCtrl)
      reflexSys.viable reflexInit :=
    hCert.kernel (Nat.le_trans (Nat.le_succ 1) (Nat.le_refl 2))
  have hBranch : HasActionBranch reflexSys :=
    ⟨2, true, false, fun hEq =>
      have h31 : (3 : Nat) = 1 := hEq
      Nat.noConfusion (Nat.succ.inj h31)⟩
  have hClosed : MetabolicallyClosed reflexSys := fun _ => Iff.rfl
  have hAuto : AutopoieticControl reflexSys reflexCtrl reflexInit :=
    { notPassive := hNotPass
      kernel := hKernel
      hasBranch := hBranch
      closed := hClosed }
  have hNotDec : ¬ DecoupledTarget reflexSys := fun hDec => decoupled_refutes_closed hDec hClosed
  exact ⟨hAuto, hNotPass, hBranch, hNotDec⟩

/-- **Structural Necessity (`autopoietic_control_requires_active_choice_and_self_coupling`):**
Every `AutopoieticControl sys ctrl s₀` constructively forces:
1. controller-passive action divergence along the passive reach (no passive-identical policy can
   sustain viability),
2. absence of decoupled target power (`¬ DecoupledTarget sys`), and
3. perpetual controller power along every reachable state of `controlledProcess sys ctrl`. -/
theorem autopoietic_control_requires_active_choice_and_self_coupling
    {S I A : Type} {sys : MetabolicSystem S I A} {ctrl : I → A} {s₀ : S}
    (hAuto : AutopoieticControl sys ctrl s₀) :
    ¬ (∀ t : S, Becoming.Reach (passiveProcess sys) s₀ t →
        sys.stepS t (ctrl (sys.sense t)) = sys.stepS t sys.passiveAct) ∧
    ¬ DecoupledTarget sys ∧
    ∀ t : S, Becoming.Reach (controlledProcess sys ctrl) s₀ t → sys.ctrlPowered t := by
  have hDiv := kernel_non_passive_forces_divergence hAuto.notPassive hAuto.kernel
  have hNotDec : ¬ DecoupledTarget sys := fun hDec => decoupled_refutes_closed hDec hAuto.closed
  have hPow : ∀ t : S, Becoming.Reach (controlledProcess sys ctrl) s₀ t → sys.ctrlPowered t :=
    fun t hReach => (hAuto.closed t).mpr (hAuto.kernel t hReach)
  exact ⟨hDiv, hNotDec, hPow⟩

end ProtoValenceGenesis.AutopoieticLadder
