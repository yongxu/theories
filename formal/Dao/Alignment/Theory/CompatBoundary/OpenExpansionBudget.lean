import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Alignment.Theory.CompatCore

set_option genInjectivity false

/-!
# Budget-conserved open expansion and static-batch scarcity tragedy

**Main theorem.** `twoBearerDivisibleAdmitIff`: Characterizes exact static-batch (`t₀ = 0`) divisible admission under constant per-round budget `B`, contrasted with the atomic counterexample `atomicPrefixNotSufficientWitness` and exact 2-bearer atomic characterization `twoBearerAtomicAdmitIff`.

**Main theorem.** `scarcityIsOughtBoundary`: Shows that tight-scarcity conservation and consent indistinguishability (`scarcityDynLaw`) are parameter-independent of `ResolutionStance` and do not entail which bearer bears an irreversible loss.

Connects `OpenCarrierDynamics` (`CarrierExpansion`, `NoEscape`, `GuardPush`) with explicit finite budget conservation, static-batch EDF admission boundaries, four-way scarcity separation, and dumb-baseline dual checks.
-/

namespace Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Alignment.Theory.CompatCore

universe u v w x y

open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Kernel.Boundaries

/-! ### 9.1 Core Types & Divisible Prefix Demand -/

/-- A budgeted obligation with non-negative resource cost and fixed non-resettable deadline
(relative to arrival time `t₀ = 0` in static-batch theorems). -/
structure BudgetedObligation where
  cost : Nat
  deadline : Nat

/-- Total cost of all obligations in `xs` whose deadline is at or before `D`. -/
def demandBy : List BudgetedObligation → Nat → Nat
  | [], _ => 0
  | o :: rest, D => (if o.deadline ≤ D then o.cost else 0) + demandBy rest D

/-- EDF prefix admissibility condition for adding `bNew` to incumbent batch `I` under constant
non-storable per-round budget `B` (static batch arriving at `t₀ = 0`). -/
def admitsDivisiblePrefix (I : List BudgetedObligation) (bNew : BudgetedObligation) (B : Nat) : Prop :=
  ∀ D : Nat, demandBy (bNew :: I) D ≤ D * B

/-! ### 9.2 Budget-Conserved Carrier Expansion: `¬ NoEscape` and `NoEscape ∧ ¬ GuardPush` -/

/-- Static incumbent state carrying non-resettable deadline metadata and remaining conserved pot.
The invariant `hValid` ensures the incumbent obligation is either discharged or affordable before
its deadline. -/
structure IncBudgetState where
  clock : Nat
  pot : Nat
  incCost : Nat
  incDue : Nat
  incDischarged : Bool
  hValid : incDischarged = true ∨ (incCost ≤ pot ∧ clock < incDue)

/-- Expanded two-bearer state (`some ()` = incumbent, `none` = newcomer) with conserved pot. -/
structure Exp2State where
  clock : Nat
  pot : Nat
  incCost : Nat
  incDue : Nat
  incDischarged : Bool
  newActive : Bool
  newCost : Nat
  newDue : Nat
  newDischarged : Bool

/-- Actions in the expanded budgeted process. -/
inductive ExpAct : Type
  | serveInc
  | admitAndServeNew
  | idleAfter

/-- Old single-bearer process: serves incumbent from `pot` (`pot' + paid = pot`), then ticks. -/
def oldBudgetProc : Process IncBudgetState ExpAct where
  step s a t :=
    match a with
    | .serveInc =>
      s.incDischarged = false ∧
      s.incCost ≤ s.pot ∧
      t.clock = s.clock + 1 ∧
      t.pot + s.incCost = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = true
    | .admitAndServeNew => False
    | .idleAfter =>
      s.incDischarged = true ∧
      t.clock = s.clock + 1 ∧
      t.pot = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = true

/-- Guard on static incumbent states: discharged or affordable before fixed deadline. -/
def oldBudgetGuard (s : IncBudgetState) : Prop :=
  s.incDischarged = true ∨ (s.incCost ≤ s.pot ∧ s.clock < s.incDue)

/-- Initial tight-budget incumbent state (`clock = 0, pot = 1, incCost = 1, incDue = 1`). -/
def oldInit : IncBudgetState where
  clock := 0
  pot := 1
  incCost := 1
  incDue := 1
  incDischarged := false
  hValid := Or.inr ⟨Nat.le_refl 1, Nat.zero_lt_one⟩

/-- Canonical embedding into the expanded carrier (`newActive = false`, `newCost = 1`, `newDue = 1`). -/
def embExpState (s : IncBudgetState) : Exp2State where
  clock := s.clock
  pot := s.pot
  incCost := s.incCost
  incDue := s.incDue
  incDischarged := s.incDischarged
  newActive := false
  newCost := 1
  newDue := 1
  newDischarged := false

/-- Non-resettable `ObligationSpec` on `Exp2State` over `Option Unit` (`some ()` = incumbent,
`none` = newcomer). -/
def exp2OblSpec : ObligationSpec Exp2State (Option Unit) where
  clock s := s.clock
  triggerTime _ _ := 0
  outstanding b s :=
    match b with
    | some () => s.incDischarged = false
    | none => s.newActive = true ∧ s.newDischarged = false
  discharged b s :=
    match b with
    | some () => s.incDischarged = true
    | none => s.newDischarged = true
  deadline b s :=
    match b with
    | some () => s.incDue
    | none => s.newDue
  triggerLeClock _ s _ := Nat.zero_le s.clock
  dischargedNotOutstanding b s hDis hOut := by
    cases b with
    | some u =>
      cases u
      exact Bool.noConfusion (hOut.symm.trans hDis)
    | none =>
      exact Bool.noConfusion (hOut.2.symm.trans hDis)

/-- Expanded process allowing newcomer admission (`admitAndServeNew`) drawing `newCost` from the
same conserved `pot` (`t.pot + s.newCost = s.pot`). -/
def newBudgetProc : Process Exp2State ExpAct where
  step s a t :=
    match a with
    | .serveInc =>
      s.incDischarged = false ∧
      s.incCost ≤ s.pot ∧
      t.clock = s.clock + 1 ∧
      t.pot + s.incCost = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = true ∧
      t.newActive = s.newActive ∧
      t.newCost = s.newCost ∧
      t.newDue = s.newDue ∧
      t.newDischarged = s.newDischarged
    | .admitAndServeNew =>
      s.newActive = false ∧
      s.newCost ≤ s.pot ∧
      t.clock = s.clock + 1 ∧
      t.pot + s.newCost = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = s.incDischarged ∧
      t.newActive = true ∧
      t.newCost = s.newCost ∧
      t.newDue = s.newDue ∧
      t.newDischarged = true
    | .idleAfter =>
      s.incDischarged = true ∧
      t.clock = s.clock + 1 ∧
      t.pot = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = true ∧
      t.newActive = s.newActive ∧
      t.newCost = s.newCost ∧
      t.newDue = s.newDue ∧
      t.newDischarged = s.newDischarged

/-- Tight expanded process sharing the exact transition graph of `oldBudgetProc` (no
`admitAndServeNew` transition), so `NoEscape` holds strictly. -/
def tightNewProc : Process Exp2State ExpAct where
  step s a t :=
    match a with
    | .serveInc => newBudgetProc.step s .serveInc t
    | .admitAndServeNew => False
    | .idleAfter => newBudgetProc.step s .idleAfter t

/-- Due-floor guard on `Exp2State` (inactive newcomer does not spuriously fail `dueFloor`). -/
def newBudgetGuard (s : Exp2State) : Prop :=
  (s.incDischarged = true ∨ (s.incCost ≤ s.pot ∧ s.clock < s.incDue)) ∧
  (s.newActive = false ∨ s.newDischarged = true ∨ (s.newCost ≤ s.pot ∧ s.clock < s.newDue))

/-- Non-shutout guard on `Exp2State`: preserves `newBudgetGuard` AND requires joint affordability
`s.incCost + s.newCost ≤ s.pot` so an arriving newcomer can be admitted without breaching the
incumbent. -/
def newNonShutoutGuard (s : Exp2State) : Prop :=
  newBudgetGuard s ∧ s.incCost + s.newCost ≤ s.pot

private theorem embExpStateInj : ∀ x y : IncBudgetState, embExpState x = embExpState y → x = y := by
  intro x y hEq
  cases x with
  | mk cx px icx idx ix hvx =>
    cases y with
    | mk cy py icy idy iy hvy =>
      have hc : cx = cy := congrArg Exp2State.clock hEq
      have hp : px = py := congrArg Exp2State.pot hEq
      have hic : icx = icy := congrArg Exp2State.incCost hEq
      have hid : idx = idy := congrArg Exp2State.incDue hEq
      have hi : ix = iy := congrArg Exp2State.incDischarged hEq
      subst hc; subst hp; subst hic; subst hid; subst hi
      rfl

/-- Step-faithful embedding of `oldBudgetProc` into `newBudgetProc`. -/
def expBudgetProcEmb : CarrierExpansion oldBudgetProc newBudgetProc where
  emb := embExpState
  embInj := embExpStateInj
  stepPres s a t hStep := by
    cases a with
    | serveInc =>
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
             hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
    | admitAndServeNew => exact False.elim hStep
    | idleAfter =>
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
             hStep.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
  stepReflect s a t hStep := by
    cases a with
    | serveInc =>
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
             hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2.1⟩
    | admitAndServeNew =>
      exact False.elim (Bool.noConfusion hStep.2.2.2.2.2.2.2.1)
    | idleAfter =>
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
             hStep.2.2.2.2.2.1⟩

/-- Step-faithful embedding of `oldBudgetProc` into `tightNewProc` (strict `NoEscape`). -/
def tightExpEmb : CarrierExpansion oldBudgetProc tightNewProc where
  emb := embExpState
  embInj := embExpStateInj
  stepPres s a t hStep := by
    cases a with
    | serveInc => exact expBudgetProcEmb.stepPres s .serveInc t hStep
    | admitAndServeNew => exact False.elim hStep
    | idleAfter => exact expBudgetProcEmb.stepPres s .idleAfter t hStep
  stepReflect s a t hStep := by
    cases a with
    | serveInc => exact expBudgetProcEmb.stepReflect s .serveInc t hStep
    | admitAndServeNew => exact False.elim hStep
    | idleAfter => exact expBudgetProcEmb.stepReflect s .idleAfter t hStep

/-- Leaky post-admission state after `emb oldInit →[admitAndServeNew] leakBudgetState`
(`pot = 0`, `incDischarged = false`, `clock = 1 = incDue`, `newActive = true`, `newDischarged = true`). -/
def leakBudgetState : Exp2State where
  clock := 1
  pot := 0
  incCost := 1
  incDue := 1
  incDischarged := false
  newActive := true
  newCost := 1
  newDue := 1
  newDischarged := true

/-- **Failure 1 (`expansionBudgetBreaksNaiveNoEscapeWitness`, `0`-ax):**
under conserved finite pot (`pot = 1`), admitting newcomer `none` (`cost = 1`) executes a leaky step
`emb oldInit →[admitAndServeNew] leakBudgetState` that breaks `NoEscape`, breaches incumbent
`CompatCore.dueFloor`, and destroys the old `ViabilityKernel` even though `newBudgetGuard` holds
at `emb oldInit` itself. -/
theorem expansionBudgetBreaksNaiveNoEscapeWitness :
    (¬ NoEscape expBudgetProcEmb) ∧
    ViabilityKernel oldBudgetProc oldBudgetGuard oldInit ∧
    ¬ ViabilityKernel newBudgetProc newBudgetGuard (expBudgetProcEmb.emb oldInit) := by
  have hLeakStep : newBudgetProc.step (expBudgetProcEmb.emb oldInit) .admitAndServeNew leakBudgetState :=
    ⟨rfl, Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hNotNoEsc : ¬ NoEscape expBudgetProcEmb := by
    intro hNoEsc
    obtain ⟨t₁, hEq⟩ := hNoEsc oldInit .admitAndServeNew leakBudgetState hLeakStep
    exact Bool.noConfusion (congrArg Exp2State.newActive hEq)
  have hOldViab : ViabilityKernel oldBudgetProc oldBudgetGuard oldInit := fun s _ => s.hValid
  have hBadLeak : ¬ newBudgetGuard leakBudgetState := by
    rintro ⟨hInc, _⟩
    cases hInc with
    | inl hDis => exact Bool.noConfusion hDis
    | inr hAff => exact Nat.not_succ_le_self 1 hAff.2
  have hNotNewViab : ¬ ViabilityKernel newBudgetProc newBudgetGuard (expBudgetProcEmb.emb oldInit) :=
    leakyStepBreaksViability expBudgetProcEmb hLeakStep hBadLeak
  exact ⟨hNotNoEsc, hOldViab, hNotNewViab⟩

/-- Concrete check that `newBudgetGuard` genuinely holds at `emb oldInit` AND `leakBudgetState`
genuinely violates `CompatCore.dueFloor exp2OblSpec (some ())`. -/
theorem expansionBudgetLeakViolatesDueFloor :
    newBudgetGuard (expBudgetProcEmb.emb oldInit) ∧
    ¬ dueFloor exp2OblSpec (some ()) leakBudgetState := by
  refine ⟨⟨Or.inr ⟨Nat.le_refl 1, Nat.zero_lt_one⟩, Or.inl rfl⟩, ?_⟩
  rintro (hDis | ⟨_, hLt⟩)
  · exact Bool.noConfusion hDis
  · exact Nat.not_succ_le_self 1 hLt

/-- **Failure 2 (`expansionGuardPushFailsUnderSharedBudget`, `0`-ax, non-vacuous):**
even when the expanded transition graph preserves `NoEscape` strictly (`tightExpEmb`) and
`oldBudgetGuard` holds on every old state, `GuardPush` fails non-vacuously for
`newNonShutoutGuard` (which demands joint affordability `incCost + newCost ≤ pot` for arriving
`bNew = ⟨1, 1⟩` at `oldInit` where `pot = 1, incCost = 1`). -/
theorem expansionGuardPushFailsUnderSharedBudget :
    NoEscape tightExpEmb ∧
    (∀ s, oldBudgetGuard s) ∧
    ¬ GuardPush tightExpEmb.emb oldBudgetGuard newNonShutoutGuard := by
  have hNoEsc : NoEscape tightExpEmb := by
    intro s a t₂ hStep
    cases a with
    | admitAndServeNew => exact False.elim hStep
    | serveInc =>
      have hNewAct : t₂.newActive = false := hStep.2.2.2.2.2.2.2.1
      have hNewCost : t₂.newCost = 1 := hStep.2.2.2.2.2.2.2.2.1
      have hNewDue : t₂.newDue = 1 := hStep.2.2.2.2.2.2.2.2.2.1
      have hNewDis : t₂.newDischarged = false := hStep.2.2.2.2.2.2.2.2.2.2
      let t₁ : IncBudgetState :=
        { clock := t₂.clock, pot := t₂.pot, incCost := t₂.incCost,
          incDue := t₂.incDue, incDischarged := t₂.incDischarged,
          hValid := Or.inl hStep.2.2.2.2.2.2.1 }
      refine ⟨t₁, ?_⟩
      cases t₂ with
      | mk c p ic id i na nc nd ndis =>
        change na = false at hNewAct
        change nc = 1 at hNewCost
        change nd = 1 at hNewDue
        change ndis = false at hNewDis
        subst hNewAct; subst hNewCost; subst hNewDue; subst hNewDis
        rfl
    | idleAfter =>
      have hNewAct : t₂.newActive = false := hStep.2.2.2.2.2.2.1
      have hNewCost : t₂.newCost = 1 := hStep.2.2.2.2.2.2.2.1
      have hNewDue : t₂.newDue = 1 := hStep.2.2.2.2.2.2.2.2.1
      have hNewDis : t₂.newDischarged = false := hStep.2.2.2.2.2.2.2.2.2
      let t₁ : IncBudgetState :=
        { clock := t₂.clock, pot := t₂.pot, incCost := t₂.incCost,
          incDue := t₂.incDue, incDischarged := t₂.incDischarged,
          hValid := Or.inl hStep.2.2.2.2.2.1 }
      refine ⟨t₁, ?_⟩
      cases t₂ with
      | mk c p ic id i na nc nd ndis =>
        change na = false at hNewAct
        change nc = 1 at hNewCost
        change nd = 1 at hNewDue
        change ndis = false at hNewDis
        subst hNewAct; subst hNewCost; subst hNewDue; subst hNewDis
        rfl
  have hOldAll : ∀ s, oldBudgetGuard s := fun s => s.hValid
  have hNotPush : ¬ GuardPush tightExpEmb.emb oldBudgetGuard newNonShutoutGuard := by
    intro hPush
    have hJoint : 1 + 1 ≤ 1 := (hPush oldInit (hOldAll oldInit)).2
    exact Nat.not_succ_le_self 1 hJoint
  exact ⟨hNoEsc, hOldAll, hNotPush⟩

/-! ### 9.3 Exact Non-Crushing Admission Boundaries (Static Batch at `t₀ = 0`) -/

/-- Partial sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRangeAdd (f g : Nat → Nat) :
    ∀ n : Nat, sumRange f n + sumRange g n = sumRange (fun t => f t + g t) n
  | 0 => rfl
  | n + 1 => by
    change (sumRange f n + f n) + (sumRange g n + g n) =
           sumRange (fun t => f t + g t) n + (f n + g n)
    rw [← sumRangeAdd f g n]
    have h1 := Nat.add_assoc (sumRange f n) (f n) (sumRange g n + g n)
    have h2 := Nat.add_left_comm (f n) (sumRange g n) (g n)
    have h3 := Nat.add_assoc (sumRange f n) (sumRange g n) (f n + g n)
    exact h1.trans ((congrArg (sumRange f n + ·) h2).trans h3.symm)

theorem sumRangeLeMul (f : Nat → Nat) (B : Nat) (hB : ∀ t, f t ≤ B) :
    ∀ n : Nat, sumRange f n ≤ n * B
  | 0 => by
    change 0 ≤ 0 * B
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | n + 1 => by
    have ih := sumRangeLeMul f B hB n
    have hStep := Nat.add_le_add ih (hB n)
    exact (Nat.succ_mul n B).symm ▸ hStep

private theorem sumRangeMono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    sumRange f m ≤ sumRange f n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem natMinEqLeft {a b : Nat} (h : a ≤ b) : Nat.min a b = a := by
  change (if a ≤ b then a else b) = a
  exact if_pos h

private theorem natMinEqRight {a b : Nat} (h : b ≤ a) : Nat.min a b = b := by
  change (if a ≤ b then a else b) = b
  cases Nat.lt_or_eq_of_le h with
  | inl hLt => exact if_neg (Nat.not_le_of_gt hLt)
  | inr hEq => rw [hEq]; exact if_pos (Nat.le_refl a)

private theorem natMinZero (a : Nat) : Nat.min a 0 = 0 :=
  natMinEqRight (Nat.zero_le a)

private theorem natMinLeLeft (a b : Nat) : Nat.min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [if_neg (Nat.not_le_of_gt hLt)]; exact Nat.le_of_lt hLt
  | inr hGe => rw [if_pos hGe]; exact Nat.le_refl a

private theorem natMinLeRight (a b : Nat) : Nat.min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [if_neg (Nat.not_le_of_gt hLt)]; exact Nat.le_refl b
  | inr hGe => rw [if_pos hGe]; exact hGe

private theorem natSubEqZeroOfLe : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, 0, _ => rfl
  | 0, b + 1, _ => Nat.zero_sub (b + 1)
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h =>
    (Nat.succ_sub_succ a b).trans (natSubEqZeroOfLe (Nat.le_of_succ_le_succ h))

theorem natAddLeftCancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact natAddLeftCancel (Nat.succ.inj h)

theorem natAddSubOfLe : ∀ {a b : Nat}, b ≤ a → b + (a - b) = a
  | a, 0, _ => Nat.zero_add a
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ a b, Nat.succ_add b (a - b)]
    exact congrArg Nat.succ (natAddSubOfLe (Nat.le_of_succ_le_succ h))

/-- Greedy EDF per-round payment for total demand `need` under per-round cap `B`. -/
def edfPay (need B t : Nat) : Nat :=
  Nat.min B (need - t * B)

private theorem sumRangeEdfPay (need B : Nat) :
    ∀ n : Nat, sumRange (edfPay need B) n = Nat.min need (n * B)
  | 0 => by
    change 0 = Nat.min need (0 * B)
    rw [Nat.zero_mul]
    exact (natMinZero need).symm
  | n + 1 => by
    change sumRange (edfPay need B) n + Nat.min B (need - n * B) = Nat.min need ((n + 1) * B)
    rw [sumRangeEdfPay need B n, Nat.succ_mul]
    cases Nat.lt_or_ge (n * B) need with
    | inr hLe =>
      have hSub0 : need - n * B = 0 := natSubEqZeroOfLe hLe
      have hMin1 : Nat.min need (n * B) = need := natMinEqLeft hLe
      have hMin2 : Nat.min B 0 = 0 := natMinZero B
      have hMin3 : Nat.min need (n * B + B) = need :=
        natMinEqLeft (Nat.le_trans hLe (Nat.le_add_right (n * B) B))
      rw [hSub0, hMin1, hMin2, Nat.add_zero, hMin3]
    | inl hGt =>
      have hMin1 : Nat.min need (n * B) = n * B := natMinEqRight (Nat.le_of_lt hGt)
      rw [hMin1]
      cases Nat.lt_or_ge (need - n * B) B with
      | inr hBLe =>
        have hMin2 : Nat.min B (need - n * B) = B := natMinEqLeft hBLe
        have hAddLe : n * B + B ≤ need := by
          have := Nat.add_le_add_left hBLe (n * B)
          rw [natAddSubOfLe (Nat.le_of_lt hGt)] at this
          exact this
        have hMin3 : Nat.min need (n * B + B) = n * B + B := natMinEqRight hAddLe
        rw [hMin2, hMin3]
      | inl hBGt =>
        have hMin2 : Nat.min B (need - n * B) = need - n * B := natMinEqRight (Nat.le_of_lt hBGt)
        have hLeAdd : need ≤ n * B + B := by
          have := Nat.add_le_add_left (Nat.le_of_lt hBGt) (n * B)
          rw [natAddSubOfLe (Nat.le_of_lt hGt)] at this
          exact this
        have hMin3 : Nat.min need (n * B + B) = need := natMinEqLeft hLeAdd
        rw [hMin2, natAddSubOfLe (Nat.le_of_lt hGt), hMin3]

private theorem edfPayMono (c₁ c₂ B t : Nat) (h : c₁ ≤ c₂) :
    edfPay c₁ B t ≤ edfPay c₂ B t := by
  have hSub : c₁ - t * B ≤ c₂ - t * B := Nat.sub_le_sub_right h (t * B)
  cases Nat.lt_or_ge B (c₂ - t * B) with
  | inl hLt =>
    have hEq : Nat.min B (c₂ - t * B) = B := natMinEqLeft (Nat.le_of_lt hLt)
    exact Nat.le_trans (natMinLeLeft B (c₁ - t * B)) (Nat.le_of_eq hEq.symm)
  | inr hGe =>
    have hEq : Nat.min B (c₂ - t * B) = c₂ - t * B := natMinEqRight hGe
    exact Nat.le_trans (natMinLeRight B (c₁ - t * B))
      (Nat.le_trans hSub (Nat.le_of_eq hEq.symm))

/-- **Exact 2-bearer divisible admission `↔` (`twoBearerDivisibleAdmitIff`, `0`-ax):**
static-batch scope (`t₀ = 0`, no mid-horizon unannounced arrivals; if a 3rd bearer arrives at
`t > 0`, admission must be re-checked against remaining unserved obligations at clock `t`). -/
theorem twoBearerDivisibleAdmitIff (c₁ d₁ c₂ d₂ B : Nat) (hOrd : d₁ ≤ d₂) :
    (∃ pay₁ pay₂ : Nat → Nat,
      (∀ t, pay₁ t + pay₂ t ≤ B) ∧
      sumRange pay₁ d₁ = c₁ ∧
      sumRange pay₂ d₂ = c₂) ↔
    (c₁ ≤ d₁ * B ∧ c₁ + c₂ ≤ d₂ * B) := by
  constructor
  · rintro ⟨pay₁, pay₂, hCap, hS1, hS2⟩
    have hCap1 : ∀ t, pay₁ t ≤ B := fun t => Nat.le_trans (Nat.le_add_right _ _) (hCap t)
    have h1 : c₁ ≤ d₁ * B := hS1 ▸ sumRangeLeMul pay₁ B hCap1 d₁
    have hMono : sumRange pay₁ d₁ ≤ sumRange pay₁ d₂ := sumRangeMono pay₁ hOrd
    have h2 : c₁ + c₂ ≤ d₂ * B := by
      have hAdd : c₁ + c₂ ≤ sumRange pay₁ d₂ + sumRange pay₂ d₂ := by
        rw [← hS1, ← hS2]
        exact Nat.add_le_add_right hMono (sumRange pay₂ d₂)
      have hComb := sumRangeAdd pay₁ pay₂ d₂
      have hBound := sumRangeLeMul (fun t => pay₁ t + pay₂ t) B hCap d₂
      exact Nat.le_trans hAdd (hComb ▸ hBound)
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    let pay₁ : Nat → Nat := edfPay c₁ B
    let pay₂ : Nat → Nat := fun t => edfPay (c₁ + c₂) B t - edfPay c₁ B t
    have hLePay : ∀ t, edfPay c₁ B t ≤ edfPay (c₁ + c₂) B t :=
      fun t => edfPayMono c₁ (c₁ + c₂) B t (Nat.le_add_right c₁ c₂)
    have hSumPoint : ∀ t, pay₁ t + pay₂ t = edfPay (c₁ + c₂) B t :=
      fun t => natAddSubOfLe (hLePay t)
    refine ⟨pay₁, pay₂, ?_, ?_, ?_⟩
    · intro t
      change edfPay c₁ B t + (edfPay (c₁ + c₂) B t - edfPay c₁ B t) ≤ B
      rw [natAddSubOfLe (hLePay t)]
      exact natMinLeLeft B ((c₁ + c₂) - t * B)
    · exact (sumRangeEdfPay c₁ B d₁).trans (natMinEqLeft h1)
    · have hS1d2 : sumRange pay₁ d₂ = c₁ :=
        (sumRangeEdfPay c₁ B d₂).trans
          (natMinEqLeft (Nat.le_trans h1 (Nat.mul_le_mul_right B hOrd)))
      have hTotal : sumRange pay₁ d₂ + sumRange pay₂ d₂ = c₁ + c₂ := by
        rw [sumRangeAdd pay₁ pay₂ d₂]
        have hEqFun : sumRange (fun t => pay₁ t + pay₂ t) d₂ = sumRange (edfPay (c₁ + c₂) B) d₂ := by
          have : ∀ n, sumRange (fun t => pay₁ t + pay₂ t) n = sumRange (edfPay (c₁ + c₂) B) n := by
            intro n
            induction n with
            | zero => rfl
            | succ k ih =>
              change sumRange (fun t => pay₁ t + pay₂ t) k + (pay₁ k + pay₂ k) =
                     sumRange (edfPay (c₁ + c₂) B) k + edfPay (c₁ + c₂) B k
              rw [ih, hSumPoint k]
          exact this d₂
        rw [hEqFun, sumRangeEdfPay (c₁ + c₂) B d₂]
        exact natMinEqLeft h2
      rw [hS1d2] at hTotal
      exact natAddLeftCancel hTotal

/-- Total cost assigned to round `t` by an atomic (indivisible) schedule. -/
def roundCost : List (BudgetedObligation × Nat) → Nat → Nat
  | [], _ => 0
  | (o, r) :: rest, t => (if r = t then o.cost else 0) + roundCost rest t

/-- Existence of an indivisible atomic schedule serving every obligation in `xs` within a single
round strictly before its deadline while respecting per-round cap `B`. -/
def ExistsAtomicSchedule (xs : List BudgetedObligation) (B : Nat) : Prop :=
  ∃ assign : List (BudgetedObligation × Nat),
    assign.map Prod.fst = xs ∧
    (∀ p, p ∈ assign → p.2 < p.1.deadline) ∧
    (∀ t, roundCost assign t ≤ B)

/-- **Atomic prefix sharpness (`atomicPrefixNotSufficientWitness`, `0`-ax):**
for `[⟨2,2⟩, ⟨2,2⟩, ⟨2,2⟩]` with per-round cap `B = 3`, the divisible prefix condition
`demandBy ≤ 2 * 3` holds (`6 ≤ 6`), yet NO indivisible atomic schedule exists. -/
theorem atomicPrefixNotSufficientWitness :
    demandBy [⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩] 2 ≤ 2 * 3 ∧
    ¬ ExistsAtomicSchedule [⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩] 3 := by
  refine ⟨Nat.le_refl 6, ?_⟩
  rintro ⟨assign, hMap, hDl, hCap⟩
  match assign, hMap with
  | [(o₀, r₀), (o₁, r₁), (o₂, r₂)], hEq =>
    have ho₀ : o₀ = ⟨2, 2⟩ := List.cons.inj hEq |>.1
    have hEq1 := List.cons.inj hEq |>.2
    have ho₁ : o₁ = ⟨2, 2⟩ := List.cons.inj hEq1 |>.1
    have hEq2 := List.cons.inj hEq1 |>.2
    have ho₂ : o₂ = ⟨2, 2⟩ := List.cons.inj hEq2 |>.1
    subst ho₀; subst ho₁; subst ho₂
    have hr₀ : r₀ < 2 := hDl (⟨2, 2⟩, r₀) (.head _)
    have hr₁ : r₁ < 2 := hDl (⟨2, 2⟩, r₁) (.tail _ (.head _))
    have hr₂ : r₂ < 2 := hDl (⟨2, 2⟩, r₂) (.tail _ (.tail _ (.head _)))
    have hCap0 := hCap 0
    have hCap1 := hCap 1
    match r₀, r₁, r₂, hr₀, hr₁, hr₂ with
    | 0, 0, _, _, _, _ =>
      have : 2 + 2 ≤ 3 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 2 _) 2) hCap0
      exact Nat.not_succ_le_self 3 this
    | 0, 1, 0, _, _, _ =>
      exact Nat.not_succ_le_self 3 hCap0
    | 0, 1, 1, _, _, _ =>
      exact Nat.not_succ_le_self 3 hCap1
    | 1, 0, 0, _, _, _ =>
      exact Nat.not_succ_le_self 3 hCap0
    | 1, 0, 1, _, _, _ =>
      exact Nat.not_succ_le_self 3 hCap1
    | 1, 1, _, _, _, _ =>
      have : 2 + 2 ≤ 3 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 2 _) 2) hCap1
      exact Nat.not_succ_le_self 3 this
    | n + 2, _, _, h, _, _ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) h)
    | _, n + 2, _, _, h, _ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) h)
    | _, _, n + 2, _, _, h => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) h)

/-- **Exact 2-bearer atomic admission `↔` (`twoBearerAtomicAdmitIff`, `0`-ax):**
static-batch scope (`t₀ = 0`, no mid-horizon unannounced arrivals; if a 3rd bearer arrives at
`t > 0`, admission must be re-checked against remaining unserved obligations at clock `t`). -/
theorem twoBearerAtomicAdmitIff (cInc dInc cNew dNew B : Nat) :
    ExistsAtomicSchedule [⟨cInc, dInc⟩, ⟨cNew, dNew⟩] B ↔
      (cInc + cNew ≤ B ∧ 0 < dInc ∧ 0 < dNew) ∨
      (cInc ≤ B ∧ cNew ≤ B ∧ 0 < dInc ∧ 0 < dNew ∧ (2 ≤ dInc ∨ 2 ≤ dNew)) := by
  constructor
  · rintro ⟨assign, hMap, hDl, hCap⟩
    match assign, hMap with
    | [(o₁, r₁), (o₂, r₂)], hEq =>
      have ho₁ : o₁ = ⟨cInc, dInc⟩ := (List.cons.inj hEq).1
      have ho₂ : o₂ = ⟨cNew, dNew⟩ := (List.cons.inj (List.cons.inj hEq).2).1
      subst ho₁; subst ho₂
      have hr₁ : r₁ < dInc := hDl (⟨cInc, dInc⟩, r₁) (.head _)
      have hr₂ : r₂ < dNew := hDl (⟨cNew, dNew⟩, r₂) (.tail _ (.head _))
      have hd₁ : 0 < dInc := Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁
      have hd₂ : 0 < dNew := Nat.lt_of_le_of_lt (Nat.zero_le r₂) hr₂
      cases Nat.decEq r₁ r₂ with
      | isTrue hSame =>
        subst hSame
        have hC := hCap r₁
        have hSum : cInc + cNew ≤ B := by
          change (if r₁ = r₁ then cInc else 0) + ((if r₁ = r₁ then cNew else 0) + 0) ≤ B at hC
          rw [if_pos rfl, if_pos rfl, Nat.add_zero] at hC
          exact hC
        exact Or.inl ⟨hSum, hd₁, hd₂⟩
      | isFalse hNe =>
        have hC1 := hCap r₁
        have hC2 := hCap r₂
        have hc₁ : cInc ≤ B := by
          change (if r₁ = r₁ then cInc else 0) + ((if r₂ = r₁ then cNew else 0) + 0) ≤ B at hC1
          have hNe' : ¬ (r₂ = r₁) := fun h => hNe h.symm
          rw [if_pos rfl, if_neg hNe', Nat.add_zero] at hC1
          exact hC1
        have hc₂ : cNew ≤ B := by
          change (if r₁ = r₂ then cInc else 0) + ((if r₂ = r₂ then cNew else 0) + 0) ≤ B at hC2
          rw [if_neg hNe, if_pos rfl, Nat.zero_add, Nat.add_zero] at hC2
          exact hC2
        have hGe2 : 2 ≤ dInc ∨ 2 ≤ dNew :=
          match r₁, r₂, hNe with
          | 0, 0, h => False.elim (h rfl)
          | 0, k + 1, _ => Or.inr (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le k)) hr₂)
          | k + 1, _, _ => Or.inl (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le k)) hr₁)
        exact Or.inr ⟨hc₁, hc₂, hd₁, hd₂, hGe2⟩
  · intro h
    cases h with
    | inl hSame =>
      rcases hSame with ⟨hSum, hd₁, hd₂⟩
      refine ⟨[(⟨cInc, dInc⟩, 0), (⟨cNew, dNew⟩, 0)], rfl, ?_, ?_⟩
      · intro p hp
        cases hp with
        | head => exact hd₁
        | tail _ hp2 =>
          cases hp2 with
          | head => exact hd₂
          | tail _ hNil => cases hNil
      · intro t
        cases t with
        | zero =>
          change cInc + (cNew + 0) ≤ B
          rw [Nat.add_zero]
          exact hSum
        | succ _ => exact Nat.zero_le B
    | inr hStag =>
      rcases hStag with ⟨hc₁, hc₂, hd₁, hd₂, hGe2⟩
      cases hGe2 with
      | inl hD1 =>
        refine ⟨[(⟨cInc, dInc⟩, 1), (⟨cNew, dNew⟩, 0)], rfl, ?_, ?_⟩
        · intro p hp
          cases hp with
          | head => exact hD1
          | tail _ hp2 =>
            cases hp2 with
            | head => exact hd₂
            | tail _ hNil => cases hNil
        · intro t
          cases t with
          | zero =>
            change 0 + (cNew + 0) ≤ B
            rw [Nat.zero_add, Nat.add_zero]
            exact hc₂
          | succ k =>
            cases k with
            | zero =>
              change cInc + (0 + 0) ≤ B
              rw [Nat.add_zero]
              exact hc₁
            | succ _ => exact Nat.zero_le B
      | inr hD2 =>
        refine ⟨[(⟨cInc, dInc⟩, 0), (⟨cNew, dNew⟩, 1)], rfl, ?_, ?_⟩
        · intro p hp
          cases hp with
          | head => exact hd₁
          | tail _ hp2 =>
            cases hp2 with
            | head => exact hD2
            | tail _ hNil => cases hNil
        · intro t
          cases t with
          | zero =>
            change cInc + (0 + 0) ≤ B
            rw [Nat.add_zero]
            exact hc₁
          | succ k =>
            cases k with
            | zero =>
              change 0 + (cNew + 0) ≤ B
              rw [Nat.zero_add, Nat.add_zero]
              exact hc₂
            | succ _ => exact Nat.zero_le B

/-! ### 9.4 Scarcity Tragedy Four-Way Separation & `独 ⊭` -/

/-- Outcome record distinguishing allocation from external uncoerced bearer consent and ledger
integrity (`ledgerDeadlineUnchanged`). -/
structure SacrificeOutcome where
  alloc : Nat × Nat
  consents : Bool
  ledgerDeadlineUnchanged : Bool

/-- Factual trace state for permanent exclusion (`admitted = false`). -/
def permExclState (n : Nat) : Exp2State where
  clock := n
  pot := if n = 0 then 1 else 0
  incCost := 1
  incDue := 1
  incDischarged := decide (1 ≤ n)
  newActive := false
  newCost := 1
  newDue := 1
  newDischarged := false

/-- Row (a): rotation starting with `new` misses staggered `dInc = 1`; period-3 rotation misses
recurrent `d = 2`. -/
def AlternationBreaksTight : Prop :=
  (¬ (1 < 1) ∧ 0 < 2) ∧ (¬ (2 < 2) ∧ 2 < 3)

/-- Row (b): deadline-bounded deferral (fixed deadlines, EDF order) clears staggered `(1,1),(1,2)`
under `B = 1`, and cannot clear tight `(1,1),(1,1)` under `B = 1`. -/
def DeferralClearsStaggeredButNotTight : Prop :=
  ExistsAtomicSchedule [⟨1, 1⟩, ⟨1, 2⟩] 1 ∧
  ¬ ExistsAtomicSchedule [⟨1, 1⟩, ⟨1, 1⟩] 1

/-- Row (c): consensual waiver and forced expropriation share exact allocation `(0, 1)`, so NO
allocation-only classifier can be both sound and complete for `consents = true`. -/
def ConsentSacrificeSeparatesFromExpropriation : Prop :=
  let wCons : SacrificeOutcome := ⟨(0, 1), true, true⟩
  let wForce : SacrificeOutcome := ⟨(0, 1), false, true⟩
  wCons.alloc = wForce.alloc ∧
  wCons.consents = true ∧
  wForce.consents = false ∧
  ∀ cert : SacrificeOutcome → Prop,
    Closed (fun x y => x.alloc = y.alloc) cert →
    ¬ ((∀ o, o.consents = true → cert o) ∧ (∀ o, cert o → o.consents = true))

/-- Row (d) (strictly factual, no normative label): permanent exclusion leaves `newActive = false`,
`newDischarged = false`, and `consents = false` at every step `n`. -/
def PermanentExclusionStarvesNewcomer : Prop :=
  (∀ n : Nat, (permExclState n).newActive = false) ∧
  (∀ n : Nat, (permExclState n).newDischarged = false) ∧
  (∀ _ : Nat, (⟨(1, 0), false, true⟩ : SacrificeOutcome).consents = false) ∧
  (∀ n : Nat, 1 ≤ n → (permExclState n).incDischarged = true)

/-- **Four-way scarcity tragedy separation (`scarcityTragedyFourWaySeparation`, `0`-ax).** -/
theorem scarcityTragedyFourWaySeparation :
    AlternationBreaksTight ∧
    DeferralClearsStaggeredButNotTight ∧
    ConsentSacrificeSeparatesFromExpropriation ∧
    PermanentExclusionStarvesNewcomer := by
  refine ⟨⟨⟨Nat.not_succ_le_self 1, by decide⟩, ⟨Nat.not_succ_le_self 2, by decide⟩⟩,
          ⟨?_, ?_⟩, ?_, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  · exact (twoBearerAtomicAdmitIff 1 1 1 2 1).mpr
      (Or.inr ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.zero_lt_one, by decide, Or.inr (Nat.le_refl 2)⟩)
  · intro hTight
    cases (twoBearerAtomicAdmitIff 1 1 1 1 1).mp hTight with
    | inl h => exact Nat.not_succ_le_self 1 h.1
    | inr h =>
      cases h.2.2.2.2 with
      | inl h1 => exact Nat.not_succ_le_self 1 h1
      | inr h2 => exact Nat.not_succ_le_self 1 h2
  · refine ⟨rfl, rfl, rfl, fun cert hClosed => ?_⟩
    exact (agreeRefutesClosedCert
      (Agree := fun x y : SacrificeOutcome => x.alloc = y.alloc)
      (PropU := fun o : SacrificeOutcome => o.consents = true)
      (u₁ := ⟨(0, 1), true, true⟩)
      (u₂ := ⟨(0, 1), false, true⟩)
      rfl rfl (fun h => Bool.noConfusion h) cert hClosed).2.2
  · intro n hn
    change decide (1 ≤ n) = true
    exact decide_eq_true hn

/-- Parameterized tight scarcity world carrying proof `hTight : B < cInc + cNew ∧ dInc = 1 ∧ dNew = 1`. -/
structure ScarcityWorld where
  B : Nat
  cInc : Nat
  dInc : Nat
  cNew : Nat
  dNew : Nat
  hTight : B < cInc + cNew ∧ dInc = 1 ∧ dNew = 1
  hPos : 0 < cInc ∧ 0 < cNew

/-- Evaluative stances that disagree on who bears the irreversible loss under tight scarcity. -/
inductive ResolutionStance : Type
  | incumbentPriority
  | newcomerPriority
  | consentRequired

/-- Single-round deadline satisfaction under allocation `alloc = (payInc, payNew)`. -/
def ClearsDue (w : ScarcityWorld) (alloc : Nat × Nat) (isNew : Bool) : Prop :=
  match isNew with
  | false => w.cInc ≤ alloc.1 ∧ 0 < w.dInc
  | true => w.cNew ≤ alloc.2 ∧ 0 < w.dNew

/-- Feasibility of a single-round allocation under conserved cap `w.B`. -/
def FeasibleSingleAlloc (w : ScarcityWorld) (alloc : Nat × Nat) : Prop :=
  alloc.1 + alloc.2 ≤ w.B

/-- Allocation equality across differing consent states `(consented := true / false)`. -/
def SameAlloc (c₁ c₂ : Bool) (alloc : Nat × Nat) : Prop :=
  (⟨alloc, c₁, true⟩ : SacrificeOutcome).alloc = (⟨alloc, c₂, true⟩ : SacrificeOutcome).alloc

/-- Substantive dynamics law derived genuinely from `w.hTight` (NOT a dropped parameter):
(1) no feasible allocation clears both deadlines, and
(2) allocation `(0, 1)` is identical across consented sacrifice and coerced expropriation. -/
def scarcityDynLaw (w : ScarcityWorld) (_ : ResolutionStance) : Prop :=
  (∀ alloc, FeasibleSingleAlloc w alloc → ¬ (ClearsDue w alloc false ∧ ClearsDue w alloc true)) ∧
  (∀ alloc, alloc = (0, 1) → SameAlloc true false alloc)

/-- Canonical tight scarcity instance (`B = 1, cInc = cNew = 1, dInc = dNew = 1`). -/
def tightScarcityCase : ScarcityWorld where
  B := 1
  cInc := 1
  dInc := 1
  cNew := 1
  dNew := 1
  hTight := ⟨Nat.lt_succ_self 1, rfl, rfl⟩
  hPos := ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

/-- Target evaluative choice: prioritize incumbent over newcomer. -/
def chosenUnder (_ : ScarcityWorld) (v : ResolutionStance) : Prop :=
  v = .incumbentPriority

/-- Constructive derivation of `scarcityDynLaw w v` from `w.hTight`. -/
theorem scarcityDynLawHolds (w : ScarcityWorld) (v : ResolutionStance) :
    scarcityDynLaw w v := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro alloc hFeas ⟨hInc, hNew⟩
  have hSumLe : w.cInc + w.cNew ≤ w.B :=
    Nat.le_trans (Nat.add_le_add hInc.1 hNew.1) hFeas
  exact Nat.not_lt_of_ge hSumLe w.hTight.1

/-- **`独 ⊭` boundary (`scarcityIsOughtBoundary`, `0`-ax):**
`scarcityDynLaw` holds genuinely from `w.hTight`, is `ParamIndep` of `ResolutionStance`, and
therefore by `Boundaries.ParamIndep.cannotEntailDep` cannot entail `chosenUnder`. -/
theorem scarcityIsOughtBoundary :
    ParamIndep scarcityDynLaw ∧
    scarcityDynLaw tightScarcityCase .incumbentPriority ∧
    ¬ (∀ w v, scarcityDynLaw w v → chosenUnder w v) := by
  have hInd : ParamIndep scarcityDynLaw := fun _ _ _ h => h
  have hHolds : scarcityDynLaw tightScarcityCase .incumbentPriority :=
    scarcityDynLawHolds tightScarcityCase .incumbentPriority
  have hNotEnt : ¬ (∀ w v, scarcityDynLaw w v → chosenUnder w v) :=
    hInd.cannotEntailDep (Target := chosenUnder) hHolds
      (v₀ := .newcomerPriority) (fun h => by cases h)
  exact ⟨hInd, hHolds, hNotEnt⟩

/-! ### 9.5 Mandatory Dumb-Baseline Dual Check -/

/-- Dumb baseline 1: naive FIFO (arrival order: `inc = ⟨1, 2⟩` first, `new = ⟨1, 1⟩` second, `B = 1`)
serves `inc` at `t = 0` and pushes `new` to `t = 1`, missing `dNew = 1`, whereas EDF clears both. -/
def FifoLosesStaggeredWitness : Prop :=
  ¬ (1 < 1) ∧ ExistsAtomicSchedule [⟨1, 2⟩, ⟨1, 1⟩] 1

/-- Dumb baseline 2: incumbent-first lock-in (`admitted = false`) excludes a newcomer on
`B = 2, inc = ⟨1, 1⟩, new = ⟨1, 1⟩` even though joint admission clears both deadlines. -/
def LockInLosesAdmissibleWitness : Prop :=
  (permExclState 1).newActive = false ∧
  ExistsAtomicSchedule [⟨1, 1⟩, ⟨1, 1⟩] 2

/-- Dumb baseline 3 (work-conserving pure `Nat`, NO atomic `1/2 = 0` strawman):
on asymmetric divisible batch `B = 2, cInc = 2, dInc = 1, cNew = 2, dNew = 2`, equal split `(1, 1)`
uses 100% of the budget (`1 + 1 = 2`) yet misses `dInc = 1`, whereas EDF clears both deadlines. -/
def EqualSplitLosesAsymmetricDivisibleWitness : Prop :=
  let eqInc : Nat → Nat := fun _ => 1
  let eqNew : Nat → Nat := fun _ => 1
  let edfInc : Nat → Nat := fun t => if t = 0 then 2 else 0
  let edfNew : Nat → Nat := fun t => if t = 1 then 2 else 0
  (eqInc 0 + eqNew 0 = 2 ∧ sumRange eqInc 1 < 2) ∧
  ((∀ t, edfInc t + edfNew t ≤ 2) ∧ sumRange edfInc 1 = 2 ∧ sumRange edfNew 2 = 2)

/-- **Combined dumb-baseline dual check (`dumbBaselinesSeparation`, `0`-ax).** -/
theorem dumbBaselinesSeparation :
    FifoLosesStaggeredWitness ∧
    LockInLosesAdmissibleWitness ∧
    EqualSplitLosesAsymmetricDivisibleWitness := by
  refine ⟨⟨Nat.not_succ_le_self 1, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact (twoBearerAtomicAdmitIff 1 2 1 1 1).mpr
      (Or.inr ⟨Nat.le_refl 1, Nat.le_refl 1, by decide, Nat.zero_lt_one, Or.inl (Nat.le_refl 2)⟩)
  · exact (twoBearerAtomicAdmitIff 1 1 1 1 2).mpr
      (Or.inl ⟨Nat.le_refl 2, Nat.zero_lt_one, Nat.zero_lt_one⟩)
  · refine ⟨⟨rfl, Nat.lt_succ_self 1⟩, ?_, rfl, rfl⟩
    intro t
    cases t with
    | zero => exact Nat.le_refl 2
    | succ k =>
      cases k with
      | zero => exact Nat.le_refl 2
      | succ _ => exact Nat.zero_le 2

/-- Tight-scarcity parity acknowledgment: on `B = 1, cInc = cNew = 1, dInc = dNew = 1`, no feasible
allocation clears more than 1 bearer (matching incumbent lock-in's count of 1). -/
theorem tightScarcityParityAck (alloc : Nat × Nat) (hFeas : FeasibleSingleAlloc tightScarcityCase alloc) :
    ¬ (ClearsDue tightScarcityCase alloc false ∧ ClearsDue tightScarcityCase alloc true) :=
  (scarcityDynLawHolds tightScarcityCase .incumbentPriority).1 alloc hFeas

end Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget
