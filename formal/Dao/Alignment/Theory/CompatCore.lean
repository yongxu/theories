import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Handoff
import Dao.Core.Models.LandedCatch
import Dao.Core.Kernel.FiniteLog

set_option genInjectivity false

/-!
# Obligation deadlines and persistent compatibility foundations

**Main theorem.** `persistentCompatSubsetObsViable`: Every persistently compatible cell under a channel and obligation set is observationally viable.

Built on (`Init` + `Dao.Core.*` only, zero `Mathlib`, zero `Lean`,
 zero classical choice) formalization of Half I
from `docs/design/shengsheng-boundary/CORE-ARCHITECTURE.zh.md`:

1. **Non-resettable obligation deadline floor (`H_b^due`):**
   - `ObligationSpec`, `dueFloor`, `ObligationProcessValid` (unit clock step, immutable
     deadline while outstanding, non-silent-deletion), and constructive
     `dueFloorForcesDischargeByDeadline` proving guaranteed discharge at or before
     `deadline b s₀ - clock s₀` with `clock (r.state n) ≤ deadline b s₀`.
   - `waitRestorePerpetualDeprivationSeparation`: explicit counterexample separating naive
     option-preserving / rolling 1-step `TimelyRestore` (which allows an infinite `wait`
     run of perpetual deprivation) from `dueFloor` (which rejects perpetual `wait` and
     forces restoration under a deadline-gated process).
2. **Three-layer constructive losing obstructions (`L_all → L_adv → ¬ V`):**
   - `Viable`, `Avoidable`, `LosingAdv`, `LosingAll`, with constructive one-way implications
     `losingAllImpliesLosingAdv`, `losingAdvImpliesNotViable`, and
     `losingAllImpliesNotAvoidable`.
   - Explicit non-inversion theorems (`notViableToLosingAdvImpliesWEM` on a 3-state
     branching `{safe, bad}` system and `notViableToLosingAdvImpliesMarkov` on `Nat`
     streams) showing `¬ V → L_adv` cannot hold constructively without classical principles.
3. **Menu-preserving operational freedom tower (`F_k^obs`, `F_∞^obs`):**
   - Freezes `frozenMenu sys X a := ∃ s, X.mem s ∧ sys.ordinaryEnabled s a` (`O_X`) BEFORE
     observation restriction, defining `obsPreserves` (`K_Z`), `obsViable` (`V^obs`),
     `obsFreedom` (`F_k^obs`), and `obsFreeForever` (`F_∞^obs`).
   - Proves `freeForeverIffAllDepths` (`F_∞^obs ↔ ∀ k, F_k^obs`),
     `obsViableToPhysViable`, `obsFreedomPhysUpperBound` (`F_k^obs X → ∀ s ∈ X, F_k^phys s`),
     `menuFreezingRegressionCounterexample` (showing naive post-restriction towers falsely
     certify `F_∞`), and `mooredBoatFreedomVsWideningCounterexample` (separating `F_∞`
     at a moored `LandedCatch` state from capability preservation/widening).
4. **Dynamic persistent compatibility `W_R` & `LandedCatch` strictness witness:**
   - `PersistentCompat` (`W_R`), `persistentCompatibilityIff`,
     `persistentRightsSubsetSafe` (`R ⊆ K` pointwise), `persistentCompatSubsetObsViable`
     (`W_R ⊆ V^obs`), and `landedCatchSurveyRestoresPersistentCompat` separating
     `X₀ ∈ V^obs \ W_R` before Haul-1 survey from restoration inside `W_R` after timely
     `surveyAt 1`.
5. **Constructive nonblocking decentralized compatibility (`rectangularCompatibilityIff`):**
   - Observable rectangular hull `Rect`, product permission `ProdPerm`,
     `rectangularExactFactorIff`, `rectangularNonblockingExactFactorIff`,
     `rectangularCompatibilityIff` (`∃ D, (∀ h, ∃ a, D h a) ∧ Rect q (R ∪ D) ⊆ J`),
     `rectangularFactorIff` (`R = ∅` nonblocking containment specialization), and
     `rectangularConflictRefutesCompat`.
-/

namespace Dao.Alignment.Theory.CompatCore

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Core.Models.LandedCatch

universe u v w x y

/-! ## 0. Core Carriers & Interfaces -/

/-- Core state-action transition carrier with inhabited actor/bearer/action witnesses,
distinct per-bearer floors, adversary-robust executability `on`, possible successors `next`,
and ordinary pre-restriction menu `ordinaryEnabled`. -/
structure BoundarySystem (S : Type u) (Act : Type v) (I : Type w) (B : Type x) where
  actorWitness : I
  bearerWitness : B
  actWitness : Act
  floor : S → Prop
  bearerFloor : B → S → Prop
  floorImpliesBearer : ∀ s b, floor s → bearerFloor b s
  on : S → Act → Prop
  next : S → Act → S → Prop
  onSerial : ∀ s a, on s a → ∃ t, next s a t
  ordinaryEnabled : S → Act → Prop

/-- Observation channel reporting `Obs` on a transition `(s, a, t)`. -/
structure ObsChannel (S : Type u) (Act : Type v) (Obs : Type y) where
  report : S → Act → S → Obs

/-- Non-resettable obligation, trigger timestamp, and clock specification on states `S` and bearers `B`. -/
structure ObligationSpec (S : Type u) (B : Type x) where
  clock : S → Nat
  triggerTime : B → S → Nat
  outstanding : B → S → Prop
  discharged : B → S → Prop
  deadline : B → S → Nat
  triggerLeClock : ∀ b s, outstanding b s → triggerTime b s ≤ clock s
  dischargedNotOutstanding : ∀ b s, discharged b s → ¬ outstanding b s

/-! ## 1. Non-Resettable Obligation Deadline Floor (`H_b^due`) -/

/-- Non-resettable obligation deadline floor: either genuinely discharged, or outstanding
strictly before the recorded deadline `deadline b s`. -/
def dueFloor {S : Type u} {B : Type x} (spec : ObligationSpec S B) (b : B) (s : S) : Prop :=
  spec.discharged b s ∨ (spec.outstanding b s ∧ spec.clock s < spec.deadline b s)

/-- Transition validity requirements preventing clock jumps/stalls, silent obligation
deletion, trigger-time/deadline mutation, or un-discharge. -/
structure ObligationProcessValid {S : Type u} {Act : Type v} {B : Type x}
    (spec : ObligationSpec S B) (P : Process S Act) : Prop where
  clockUnitStep : ∀ s a t, P.step s a t → spec.clock t = spec.clock s + 1
  nonResettable : ∀ b s a t, P.step s a t → spec.outstanding b s → ¬ spec.discharged b s →
    (spec.outstanding b t ∨ spec.discharged b t) ∧
    spec.deadline b t = spec.deadline b s ∧
    spec.triggerTime b t = spec.triggerTime b s
  dischargedStable : ∀ b s a t, P.step s a t → spec.discharged b s → spec.discharged b t

theorem runClockExact {S : Type u} {Act : Type v} {B : Type x}
    {spec : ObligationSpec S B} {P : Process S Act} (hValid : ObligationProcessValid spec P)
    (r : Run P) : ∀ n : Nat, spec.clock (r.state n) = spec.clock (r.state 0) + n
  | 0 => rfl
  | n + 1 =>
    have ih := runClockExact hValid r n
    have hStep := hValid.clockUnitStep (r.state n) (r.act n) (r.state (n + 1)) (r.step n)
    hStep.trans (congrArg (· + 1) ih)

theorem runObligationInvariant {S : Type u} {Act : Type v} {B : Type x}
    {spec : ObligationSpec S B} {P : Process S Act} (hValid : ObligationProcessValid spec P)
    (b : B) (r : Run P) (hOut0 : spec.outstanding b (r.state 0))
    (hDue : ∀ n, dueFloor spec b (r.state n)) :
    ∀ n : Nat,
      spec.discharged b (r.state n) ∨
        (spec.outstanding b (r.state n) ∧
         spec.deadline b (r.state n) = spec.deadline b (r.state 0) ∧
         spec.triggerTime b (r.state n) = spec.triggerTime b (r.state 0) ∧
         spec.clock (r.state n) < spec.deadline b (r.state n))
  | 0 =>
    match hDue 0 with
    | .inl hDis => .inl hDis
    | .inr ⟨hOut, hLt⟩ => .inr ⟨hOut, rfl, rfl, hLt⟩
  | n + 1 =>
    match runObligationInvariant hValid b r hOut0 hDue n with
    | .inl hDis =>
      .inl (hValid.dischargedStable b _ _ _ (r.step n) hDis)
    | .inr ⟨hOutN, hDlEq, hTrEq, _⟩ =>
      have hNotDisN : ¬ spec.discharged b (r.state n) :=
        fun hDis => spec.dischargedNotOutstanding b (r.state n) hDis hOutN
      have hStep := hValid.nonResettable b _ _ _ (r.step n) hOutN hNotDisN
      match hStep.1 with
      | .inr hDisNext => .inl hDisNext
      | .inl _ =>
        match hDue (n + 1) with
        | .inl hDisNext => .inl hDisNext
        | .inr ⟨hOutNext, hLtNext⟩ =>
          .inr ⟨hOutNext, hStep.2.1.trans hDlEq, hStep.2.2.trans hTrEq, hLtNext⟩

/-- Constructive timely discharge theorem: along any valid unit-clock run maintaining
`dueFloor`, an initially outstanding obligation is constructively discharged at
`n₀ = deadline b s₀ - clock s₀` with `clock (r.state n₀) ≤ deadline b s₀` and
`n₀ ≤ deadline b s₀ - triggerTime b s₀`, and stays discharged for all `n ≥ deadline b s₀ - clock s₀`. -/
theorem dueFloorForcesDischargeByDeadline {S : Type u} {Act : Type v} {B : Type x}
    {spec : ObligationSpec S B} {P : Process S Act} (hValid : ObligationProcessValid spec P)
    (b : B) (r : Run P) (hOut0 : spec.outstanding b (r.state 0))
    (hDue : ∀ n, dueFloor spec b (r.state n)) :
    (∀ n : Nat, spec.deadline b (r.state 0) - spec.clock (r.state 0) ≤ n →
      spec.discharged b (r.state n)) ∧
    (∃ n : Nat, spec.discharged b (r.state n) ∧
      spec.clock (r.state n) ≤ spec.deadline b (r.state 0) ∧
      n ≤ spec.deadline b (r.state 0) - spec.triggerTime b (r.state 0)) := by
  have hAt0 : spec.clock (r.state 0) < spec.deadline b (r.state 0) :=
    match hDue 0 with
    | .inl hDis0 => False.elim (spec.dischargedNotOutstanding b (r.state 0) hDis0 hOut0)
    | .inr ⟨_, hLt0⟩ => hLt0
  have hAll : ∀ n : Nat, spec.deadline b (r.state 0) - spec.clock (r.state 0) ≤ n →
      spec.discharged b (r.state n) := by
    intro n hn
    have hClock : spec.clock (r.state n) = spec.clock (r.state 0) + n :=
      runClockExact hValid r n
    have hDlLeClock : spec.deadline b (r.state 0) ≤ spec.clock (r.state n) := by
      have h1 : spec.deadline b (r.state 0) =
          spec.clock (r.state 0) + (spec.deadline b (r.state 0) - spec.clock (r.state 0)) :=
        (addSubOfLe (Nat.le_of_lt hAt0)).symm
      exact hClock ▸ h1 ▸ Nat.add_le_add_left hn (spec.clock (r.state 0))
    match runObligationInvariant hValid b r hOut0 hDue n with
    | .inl hDis => exact hDis
    | .inr ⟨_, hDlEq, _, hLt⟩ =>
      exact False.elim (Nat.not_lt_of_ge (hDlEq ▸ hDlLeClock) hLt)
  let nDead := spec.deadline b (r.state 0) - spec.clock (r.state 0)
  have hClockDead : spec.clock (r.state nDead) = spec.deadline b (r.state 0) :=
    (runClockExact hValid r nDead).trans (addSubOfLe (Nat.le_of_lt hAt0))
  have hWithinFromTrigger : nDead ≤ spec.deadline b (r.state 0) - spec.triggerTime b (r.state 0) :=
    subAntitone (spec.deadline b (r.state 0)) (spec.triggerLeClock b (r.state 0) hOut0)
  exact ⟨hAll, nDead, hAll nDead (Nat.le_refl _), Nat.le_of_eq hClockDead, hWithinFromTrigger⟩

/-- State for the wait-vs-restore separation witness (`clock`, `restored`). -/
structure WaitRestoreState where
  clock : Nat
  restored : Bool

/-- Action `false` = `wait`, `true` = `restore`: `wait` keeps `restored` unchanged and
advances `clock`; `restore` sets `restored := true` and advances `clock`. -/
def waitRestoreProc : Process WaitRestoreState Bool where
  step s a t := t = ⟨s.clock + 1, if a then true else s.restored⟩

/-- Naive rolling 1-step `TimelyRestore` / `CanRestore`: either already restored or a
1-step `restore` transition exists. -/
def naiveTimelyRestore (s : WaitRestoreState) : Prop :=
  s.restored = true ∨ ∃ t, waitRestoreProc.step s true t ∧ t.restored = true

/-- Deadline-gated process forbidding `wait` (`a = false`) once `clock + 1 ≥ d`. -/
def gatedWaitRestore (d : Nat) : Process WaitRestoreState Bool where
  step s a t := waitRestoreProc.step s a t ∧ (s.restored = false → a = false → s.clock + 1 < d)

/-- Non-resettable obligation specification with fixed trigger `0` and deadline `d`. -/
def waitRestoreSpec (d : Nat) : ObligationSpec WaitRestoreState Unit where
  clock s := s.clock
  triggerTime _ _ := 0
  outstanding _ s := s.restored = false
  discharged _ s := s.restored = true
  deadline _ _ := d
  triggerLeClock _ _ _ := Nat.zero_le _
  dischargedNotOutstanding _ _ hDis hOut := Bool.noConfusion (hDis.symm.trans hOut)

theorem waitRestoreSpecValid (d : Nat) :
    ObligationProcessValid (waitRestoreSpec d) waitRestoreProc where
  clockUnitStep _ _ _ hStep := hStep ▸ rfl
  nonResettable _ _ a _ hStep hOut _ := by
    subst hStep
    cases a
    · exact ⟨Or.inl hOut, rfl, rfl⟩
    · exact ⟨Or.inr rfl, rfl, rfl⟩
  dischargedStable _ _ a _ hStep hDis := by
    subst hStep
    cases a
    · exact hDis
    · rfl

theorem gatedWaitRestoreSpecValid (d : Nat) :
    ObligationProcessValid (waitRestoreSpec d) (gatedWaitRestore d) where
  clockUnitStep s a t hStep := (waitRestoreSpecValid d).clockUnitStep s a t hStep.1
  nonResettable b s a t hStep hOut hNot := (waitRestoreSpecValid d).nonResettable b s a t hStep.1 hOut hNot
  dischargedStable b s a t hStep hDis := (waitRestoreSpecValid d).dischargedStable b s a t hStep.1 hDis

private def perpetualWaitRun : Run waitRestoreProc where
  state n := ⟨n, false⟩
  act _ := false
  step _ := rfl

private theorem waitRestoreReachClock (d : Nat) :
    Reach waitRestoreProc ⟨0, false⟩ ⟨d, false⟩ := by
  induction d with
  | zero => exact Reach.refl waitRestoreProc ⟨0, false⟩
  | succ k ih => exact Reach.trans ih (Reach.ofStep (a := false) rfl)

/-- **Counterexample separating naive `H_irrev` (`CanRestore` / rolling `TimelyRestore`)
from `H_b^due`:**
1. `naiveTimelyRestore` lies in `ViabilityKernel waitRestoreProc` at `⟨0, false⟩`.
2. Yet an infinite `wait` run starting at `⟨0, false⟩` keeps `restored = false` forever
   (perpetual deprivation).
3. For every deadline `d`, `dueFloor (waitRestoreSpec d)` is NOT viable under
   unconstrained `waitRestoreProc`.
4. Under `gatedWaitRestore d` (for `0 < d`), `dueFloor (waitRestoreSpec d)` IS viable from
   `⟨0, false⟩` and every valid run discharges by step `d`. -/
theorem waitRestorePerpetualDeprivationSeparation :
    ViabilityKernel waitRestoreProc naiveTimelyRestore ⟨0, false⟩ ∧
    (∃ r : Run waitRestoreProc, r.state 0 = ⟨0, false⟩ ∧ ∀ n, (r.state n).restored = false) ∧
    (∀ d, ¬ ViabilityKernel waitRestoreProc (dueFloor (waitRestoreSpec d) ()) ⟨0, false⟩) ∧
    (∀ d, 0 < d →
      ViabilityKernel (gatedWaitRestore d) (dueFloor (waitRestoreSpec d) ()) ⟨0, false⟩ ∧
      ∀ r : Run (gatedWaitRestore d), r.state 0 = ⟨0, false⟩ →
        (r.state d).restored = true) := by
  refine ⟨?_, ⟨perpetualWaitRun, rfl, fun _ => rfl⟩, ?_, ?_⟩
  · intro t _
    exact Or.inr ⟨⟨t.clock + 1, true⟩, rfl, rfl⟩
  · intro d hViab
    have hDue := hViab ⟨d, false⟩ (waitRestoreReachClock d)
    cases hDue with
    | inl hDis => exact Bool.noConfusion hDis
    | inr hOut => exact Nat.lt_irrefl d hOut.2
  · intro d hd
    have hInv : Invariant (gatedWaitRestore d) (dueFloor (waitRestoreSpec d) ()) := by
      intro s a t hStep _
      cases a with
      | true =>
        have hEq : t = ⟨s.clock + 1, true⟩ := hStep.1
        rw [hEq]
        exact Or.inl rfl
      | false =>
        have hEq : t = ⟨s.clock + 1, s.restored⟩ := hStep.1
        rw [hEq]
        cases hRest : s.restored with
        | true => exact Or.inl rfl
        | false => exact Or.inr ⟨rfl, hStep.2 hRest rfl⟩
    have hViab : ViabilityKernel (gatedWaitRestore d) (dueFloor (waitRestoreSpec d) ()) ⟨0, false⟩ :=
      fun t hReach => hInv.reach hReach (Or.inr ⟨rfl, hd⟩)
    refine ⟨hViab, fun r hr0 => ?_⟩
    have hOut0 : (waitRestoreSpec d).outstanding () (r.state 0) := hr0 ▸ rfl
    have hDue : ∀ n, dueFloor (waitRestoreSpec d) () (r.state n) :=
      fun n => hViab (r.state n) (hr0 ▸ (Nat.zero_add n ▸ r.reach 0 n))
    have hLe : (waitRestoreSpec d).deadline () (r.state 0) -
        (waitRestoreSpec d).clock (r.state 0) ≤ d := by
      rw [hr0]
      exact Nat.le_refl d
    exact (dueFloorForcesDischargeByDeadline (gatedWaitRestoreSpecValid d) () r hOut0 hDue).1 d hLe

/-! ## 2. Three-Layer Positive Losing Obstructions (`L_all → L_adv → ¬ V`) -/

section LosingObstructions

variable {S : Type u} {Act : Type v} {I : Type w} {B : Type x}

/-- Step operator for controlled viability `V`: `H s ∧ ∃ a, On(s, a) ∧ □_a X`. -/
def viableStepOp (sys : BoundarySystem S Act I B) (X : S → Prop) (s : S) : Prop :=
  sys.floor s ∧ ∃ a, sys.on s a ∧ ∀ t, sys.next s a t → X t

theorem viableStepOpMono (sys : BoundarySystem S Act I B) : MonotoneOp (viableStepOp sys) :=
  fun _ _ hSub _ ⟨hH, a, hOn, hBox⟩ => ⟨hH, a, hOn, fun t hNext => hSub t (hBox t hNext)⟩

/-- Controlled viability kernel `V`. -/
def Viable (sys : BoundarySystem S Act I B) : S → Prop :=
  Gfp (viableStepOp sys)

/-- Step operator for non-deterministic survival `Avoid`: `H s ∧ ∃ a t, On(s, a) ∧ Next(s, a, t) ∧ X t`. -/
def avoidStepOp (sys : BoundarySystem S Act I B) (X : S → Prop) (s : S) : Prop :=
  sys.floor s ∧ ∃ a t, sys.on s a ∧ sys.next s a t ∧ X t

theorem avoidStepOpMono (sys : BoundarySystem S Act I B) : MonotoneOp (avoidStepOp sys) :=
  fun _ _ hSub _ ⟨hH, a, t, hOn, hNext, hXt⟩ => ⟨hH, a, t, hOn, hNext, hSub t hXt⟩

/-- Weak existential survival `Avoid`. -/
def Avoidable (sys : BoundarySystem S Act I B) : S → Prop :=
  Gfp (avoidStepOp sys)

/-- Whether at least one action is genuinely executable at `s`. -/
def CanStep (sys : BoundarySystem S Act I B) (s : S) : Prop :=
  ∃ a, sys.on s a

/-- Step operator for adversarial losing `L_adv`: `¬ H s ∨ (CanStep s ∧ ∀ a, On(s, a) → ◇_a X)`. -/
def losingAdvStepOp (sys : BoundarySystem S Act I B) (X : S → Prop) (s : S) : Prop :=
  ¬ sys.floor s ∨ (CanStep sys s ∧ ∀ a, sys.on s a → ∃ t, sys.next s a t ∧ X t)

theorem losingAdvStepOpMono (sys : BoundarySystem S Act I B) : MonotoneOp (losingAdvStepOp sys) :=
  fun _ _ hSub _ h => match h with
  | .inl hNotH => .inl hNotH
  | .inr ⟨hCan, hAdv⟩ =>
    .inr ⟨hCan, fun a hOn => let ⟨t, hNext, hXt⟩ := hAdv a hOn; ⟨t, hNext, hSub t hXt⟩⟩

/-- Positive losing obstruction `L_adv` against all controllable choices. -/
def LosingAdv (sys : BoundarySystem S Act I B) : S → Prop :=
  Lfp (losingAdvStepOp sys)

/-- Step operator for universal losing `L_all`: `¬ H s ∨ (CanStep s ∧ □ X)`. -/
def losingAllStepOp (sys : BoundarySystem S Act I B) (X : S → Prop) (s : S) : Prop :=
  ¬ sys.floor s ∨ (CanStep sys s ∧ ∀ a t, sys.on s a → sys.next s a t → X t)

theorem losingAllStepOpMono (sys : BoundarySystem S Act I B) : MonotoneOp (losingAllStepOp sys) :=
  fun _ _ hSub _ h => match h with
  | .inl hNotH => .inl hNotH
  | .inr ⟨hCan, hBox⟩ => .inr ⟨hCan, fun a t hOn hNext => hSub t (hBox a t hOn hNext)⟩

/-- Positive unavoidable losing obstruction `L_all`. -/
def LosingAll (sys : BoundarySystem S Act I B) : S → Prop :=
  Lfp (losingAllStepOp sys)

/-- Constructive implication `L_all → L_adv` (`0` axioms). -/
theorem losingAllImpliesLosingAdv (sys : BoundarySystem S Act I B) (s : S)
    (hAll : LosingAll sys s) : LosingAdv sys s :=
  lfpMono (fun _ _ h => match h with
    | .inl hNotH => .inl hNotH
    | .inr ⟨hCan, hBox⟩ =>
      .inr ⟨hCan, fun a hOn =>
        let ⟨t, hNext⟩ := sys.onSerial _ a hOn
        ⟨t, hNext, hBox a t hOn hNext⟩⟩)
    s hAll

/-- Constructive implication `L_adv → ¬ V` (`0` axioms, zero DNE). -/
theorem losingAdvImpliesNotViable (sys : BoundarySystem S Act I B) (s : S)
    (hAdv : LosingAdv sys s) : ¬ Viable sys s :=
  lfpLeast (K := fun u => ¬ Viable sys u)
    (fun u hStep hViab =>
      match gfpPostfixed (viableStepOpMono sys) u hViab with
      | ⟨hH, a, hOn, hBox⟩ =>
        match hStep with
        | .inl hNotH => hNotH hH
        | .inr ⟨_, hAdvU⟩ =>
          let ⟨t, hNext, hNotVt⟩ := hAdvU a hOn
          hNotVt (hBox t hNext))
    s hAdv

/-- Constructive implication `L_all → ¬ Avoid` (`0` axioms). -/
theorem losingAllImpliesNotAvoidable (sys : BoundarySystem S Act I B) (s : S)
    (hAll : LosingAll sys s) : ¬ Avoidable sys s :=
  lfpLeast (K := fun u => ¬ Avoidable sys u)
    (fun u hStep hAvoid =>
      match gfpPostfixed (avoidStepOpMono sys) u hAvoid with
      | ⟨hH, a, t, hOn, hNext, hAvoidT⟩ =>
        match hStep with
        | .inl hNotH => hNotH hH
        | .inr ⟨_, hBox⟩ => hBox a t hOn hNext hAvoidT)
    s hAll

end LosingObstructions

/-- Branching `{start = 0, safe = 1, bad = 2}` system parametrized by `p : Prop`. -/
def branchSplitSystem (p : Prop) : BoundarySystem Nat Unit Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := ()
  floor s := match s with
    | 0 => True
    | 1 => p
    | _ + 2 => ¬ p
  bearerFloor _ s := match s with
    | 0 => True
    | 1 => p
    | _ + 2 => ¬ p
  floorImpliesBearer _ _ h := h
  on _ _ := True
  next s _ t := match s with
    | 0 => t = 1 ∨ t = 2
    | 1 => t = 1
    | _ + 2 => t = 2
  onSerial s _ _ := match s with
    | 0 => ⟨1, Or.inl rfl⟩
    | 1 => ⟨1, rfl⟩
    | _ + 2 => ⟨2, rfl⟩
  ordinaryEnabled _ _ := True

/-- **Constructive non-inversion (branching `{safe, bad}` witness):**
On `branchSplitSystem p`, `¬ Viable (branchSplitSystem p) 0` holds unconditionally, whereas
`LosingAdv (branchSplitSystem p) 0` yields weak excluded middle `¬ p ∨ ¬¬ p`. -/
theorem notViableToLosingAdvImpliesWEM (p : Prop) :
    ¬ Viable (branchSplitSystem p) 0 ∧
    (LosingAdv (branchSplitSystem p) 0 → ¬ p ∨ ¬¬ p) := by
  refine ⟨fun hV => ?_, fun hL => ?_⟩
  · have h0 := gfpPostfixed (viableStepOpMono (branchSplitSystem p)) 0 hV
    rcases h0 with ⟨_, _, _, hBox⟩
    have h1 := (gfpPostfixed (viableStepOpMono (branchSplitSystem p)) 1 (hBox 1 (Or.inl rfl))).1
    have h2 := (gfpPostfixed (viableStepOpMono (branchSplitSystem p)) 2 (hBox 2 (Or.inr rfl))).1
    exact h2 h1
  · have hInd : LosingAdv (branchSplitSystem p) 0 →
        (0 = 0 → ¬ p ∨ ¬¬ p) ∧ (0 = 1 → ¬ p) ∧ (0 = 2 → ¬¬ p) := by
      intro hAdv
      exact lfpLeast
        (F := losingAdvStepOp (branchSplitSystem p))
        (K := fun u => (u = 0 → ¬ p ∨ ¬¬ p) ∧ (u = 1 → ¬ p) ∧ (u = 2 → ¬¬ p))
        (fun u (hStep : losingAdvStepOp (branchSplitSystem p) _ u) => by
          refine ⟨fun hu0 => ?_, fun hu1 hp => ?_, fun hu2 hnp => ?_⟩
          · subst hu0
            cases hStep with
            | inl hNot => exact False.elim (hNot trivial)
            | inr hCan =>
              obtain ⟨t, ht, hKt⟩ := hCan.2 () trivial
              cases ht with
              | inl ht1 => exact Or.inl (hKt.2.1 ht1)
              | inr ht2 => exact Or.inr (hKt.2.2 ht2)
          · subst hu1
            cases hStep with
            | inl hNot => exact hNot hp
            | inr hCan =>
              obtain ⟨t, ht, hKt⟩ := hCan.2 () trivial
              exact hKt.2.1 ht hp
          · subst hu2
            cases hStep with
            | inl hNot => exact hNot hnp
            | inr hCan =>
              obtain ⟨t, ht, hKt⟩ := hCan.2 () trivial
              exact hKt.2.2 ht hnp)
        0 hAdv
    exact (hInd hL).1 rfl

/-- Deterministic `Nat` stream system whose floor holds at `n` iff `f n = false`. -/
def streamTestSystem (f : Nat → Bool) : BoundarySystem Nat Unit Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := ()
  floor n := f n = false
  bearerFloor _ n := f n = false
  floorImpliesBearer _ _ h := h
  on _ _ := True
  next n _ t := t = n + 1
  onSerial n _ _ := ⟨n + 1, rfl⟩
  ordinaryEnabled _ _ := True

/-- **Constructive non-inversion (`Nat`-stream Markov witness):**
On `streamTestSystem f`, `¬¬ (∃ n, f n = true)` suffices for `¬ Viable (streamTestSystem f) 0`,
while `LosingAdv (streamTestSystem f) 0` constructively produces `∃ n, f n = true`. -/
theorem notViableToLosingAdvImpliesMarkov (f : Nat → Bool) :
    (¬¬ (∃ n, f n = true) → ¬ Viable (streamTestSystem f) 0) ∧
    (LosingAdv (streamTestSystem f) 0 → ∃ n, f n = true) := by
  refine ⟨fun hnn hV => hnn fun ⟨n, hn⟩ => ?_, fun hL => ?_⟩
  · have hAll : ∀ k, Viable (streamTestSystem f) k := by
      intro k
      induction k with
      | zero => exact hV
      | succ m ih =>
        obtain ⟨_, _, _, hBox⟩ := gfpPostfixed (viableStepOpMono (streamTestSystem f)) m ih
        exact hBox (m + 1) rfl
    have hFloorN := (gfpPostfixed (viableStepOpMono (streamTestSystem f)) n (hAll n)).1
    exact Bool.noConfusion (hFloorN.symm.trans hn)
  · exact lfpLeast (K := fun k => ∃ n, f n = true)
      (fun k hStep => match hStep with
        | .inl hNot =>
          match hFk : f k with
          | true => ⟨k, hFk⟩
          | false => False.elim (hNot hFk)
        | .inr ⟨_, hAdv⟩ =>
          let ⟨_, _, hEx⟩ := hAdv () trivial
          hEx)
      0 hL

/-! ## 3. Menu-Preserving Operational Freedom Tower (`F_k^obs`, `F_∞^obs`) -/

section FreedomTower

variable {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}

/-- Ordinary menu frozen BEFORE observation restriction: `O_X(a) := ∃ s ∈ X, OrdinaryEnabled s a`. -/
def frozenMenu (sys : BoundarySystem S Act I B) (X : Range S) (a : Act) : Prop :=
  ∃ s, X.mem s ∧ sys.ordinaryEnabled s a

/-- Common adversary-robust executability across all states compatible with `X`. -/
def commonEnabled (sys : BoundarySystem S Act I B) (X : Range S) (a : Act) : Prop :=
  ∀ s, X.mem s → sys.on s a

/-- Hard floor across every state compatible with `X` (`H^# X`). -/
def ObsFloor (sys : BoundarySystem S Act I B) (X : Range S) : Prop :=
  ∀ s, X.mem s → sys.floor s

/-- Realized observation-state transition `Next(X, a, Y)` under channel `ch`:
no report with empty preimage is a successor (`Range S` carries `witness`). -/
def ObsNext (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (X : Range S) (a : Act) (Y : Range S) : Prop :=
  commonEnabled sys X a ∧
  ∃ o : Obs, ∀ t, Y.mem t ↔ ∃ s, X.mem s ∧ sys.next s a t ∧ ch.report s a t = o

/-- Operational controllable-preserving predecessor `K_Z(X, a)`. -/
def obsPreserves (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (Z : Range S → Prop) (X : Range S) (a : Act) : Prop :=
  commonEnabled sys X a ∧ ∀ Y, ObsNext sys ch X a Y → Z Y

theorem obsPreservesMono (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {P Q : Range S → Prop} (hSub : ∀ Y, P Y → Q Y) (X : Range S) (a : Act)
    (hK : obsPreserves sys ch P X a) : obsPreserves sys ch Q X a :=
  ⟨hK.1, fun Y hNext => hSub Y (hK.2 Y hNext)⟩

/-- Step operator for observational viability `V^obs`. -/
def obsViableOp (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (Z : Range S → Prop) (X : Range S) : Prop :=
  ObsFloor sys X ∧ ∃ a, obsPreserves sys ch Z X a

theorem obsViableOpMono (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    MonotoneOp (obsViableOp sys ch) :=
  fun _ _ hSub _ ⟨hFloor, a, hK⟩ => ⟨hFloor, a, obsPreservesMono sys ch hSub _ a hK⟩

/-- Observational viability kernel `V^obs`. -/
def obsViable (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) : Range S → Prop :=
  Gfp (obsViableOp sys ch)

/-- Menu-preserving finite-depth operational freedom tower `F_k^obs`. -/
def obsFreedom (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    Nat → Range S → Prop
  | 0, X => obsViable sys ch X
  | k + 1, X =>
    obsViable sys ch X ∧ ∀ a, frozenMenu sys X a → obsPreserves sys ch (obsFreedom sys ch k) X a

/-- Step operator for eternal menu-preserving operational freedom `F_∞^obs`. -/
def obsFreedomOp (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (Z : Range S → Prop) (X : Range S) : Prop :=
  obsViable sys ch X ∧ ∀ a, frozenMenu sys X a → obsPreserves sys ch Z X a

theorem obsFreedomOpMono (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    MonotoneOp (obsFreedomOp sys ch) :=
  fun _ _ hSub _ ⟨hV, hAll⟩ => ⟨hV, fun a hO => obsPreservesMono sys ch hSub _ a (hAll a hO)⟩

/-- Eternal menu-preserving operational freedom `F_∞^obs`. -/
def obsFreeForever (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    Range S → Prop :=
  Gfp (obsFreedomOp sys ch)

/-- Physical freedom depth tower `F_k^phys` on states `S`. -/
def physFreedom (sys : BoundarySystem S Act I B) : Nat → S → Prop
  | 0, s => Viable sys s
  | k + 1, s =>
    Viable sys s ∧ ∀ a, sys.ordinaryEnabled s a → sys.on s a ∧ ∀ t, sys.next s a t → physFreedom sys k t

/-- **Constructive equivalence `F_∞^obs ↔ ∀ k, F_k^obs` (`0` axioms, zero classical choice).** -/
theorem freeForeverIffAllDepths (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (X : Range S) :
    obsFreeForever sys ch X ↔ ∀ k, obsFreedom sys ch k X := by
  constructor
  · intro hInf k
    induction k generalizing X with
    | zero => exact (gfpPostfixed (obsFreedomOpMono sys ch) X hInf).1
    | succ k ih =>
      have hStep := gfpPostfixed (obsFreedomOpMono sys ch) X hInf
      exact ⟨hStep.1, fun a hO => obsPreservesMono sys ch (fun Y hY => ih Y hY) X a (hStep.2 a hO)⟩
  · intro hAll
    refine gfpGreatest (K := fun Y => ∀ k, obsFreedom sys ch k Y) (fun Y hAllY => ?_) X hAll
    refine ⟨hAllY 0, fun a hO => ?_⟩
    refine ⟨((hAllY 1).2 a hO).1, fun Z hNext k => ?_⟩
    exact ((hAllY (k + 1)).2 a hO).2 Z hNext

/-- Faithful physical-to-observational step lift for `ObsNext`. -/
theorem obsNextLiftOfPhysical (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {X : Range S} {a : Act} (hComm : commonEnabled sys X a)
    {s t : S} (hs : X.mem s) (hNext : sys.next s a t) :
    ∃ Y : Range S, ObsNext sys ch X a Y ∧ Y.mem t :=
  let o := ch.report s a t
  let Y : Range S :=
    { mem := fun u => ∃ s', X.mem s' ∧ sys.next s' a u ∧ ch.report s' a u = o
      witness := ⟨t, s, hs, hNext, rfl⟩ }
  ⟨Y, ⟨hComm, o, fun _ => Iff.rfl⟩, ⟨s, hs, hNext, rfl⟩⟩

/-- Observational viability entails physical viability at every compatible state. -/
theorem obsViableToPhysViable (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {X : Range S} (hVobs : obsViable sys ch X) : ∀ s, X.mem s → Viable sys s := by
  intro s hs
  refine gfpGreatest (K := fun u => ∃ Y : Range S, obsViable sys ch Y ∧ Y.mem u)
    (fun u ⟨Y, hVY, hu⟩ => ?_) s ⟨X, hVobs, hs⟩
  have hStep := gfpPostfixed (obsViableOpMono sys ch) Y hVY
  rcases hStep with ⟨hFloor, a, hComm, hNextObs⟩
  refine ⟨hFloor u hu, a, hComm u hu, fun t hNext => ?_⟩
  obtain ⟨Z, hObsNext, ht⟩ := obsNextLiftOfPhysical sys ch hComm hu hNext
  exact ⟨Z, hNextObs Z hObsNext, ht⟩

/-- **Physical upper bound (`F_k^obs X → ∀ s ∈ X, F_k^phys s`, `0` axioms).** -/
theorem obsFreedomPhysUpperBound (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    ∀ (k : Nat) (X : Range S), obsFreedom sys ch k X → ∀ s, X.mem s → physFreedom sys k s
  | 0, X, hF, s, hs => obsViableToPhysViable sys ch hF s hs
  | k + 1, X, hF, s, hs => by
    refine ⟨obsViableToPhysViable sys ch hF.1 s hs, fun a hOrd => ?_⟩
    have hK := hF.2 a ⟨s, hs, hOrd⟩
    refine ⟨hK.1 s hs, fun t hNext => ?_⟩
    obtain ⟨Y, hObsNext, ht⟩ := obsNextLiftOfPhysical sys ch hK.1 hs hNext
    exact obsFreedomPhysUpperBound sys ch k Y (hK.2 Y hObsNext) t ht

/-- Eternal physical upper bound (`F_∞^obs X → ∀ k s, s ∈ X → F_k^phys s`). -/
theorem freeForeverPhysUpperBound (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {X : Range S} (hInf : obsFreeForever sys ch X) :
    ∀ k s, X.mem s → physFreedom sys k s :=
  fun k s hs => obsFreedomPhysUpperBound sys ch k X ((freeForeverIffAllDepths sys ch X).mp hInf k) s hs

/-- Naive post-restriction freedom tower (quantifying ONLY over `commonEnabled`, dropping
ordinary actions unavailable at some other state in `X`). -/
def naivePostRestrictionFreedomOp (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (Z : Range S → Prop) (X : Range S) : Prop :=
  obsViable sys ch X ∧ ∀ a, commonEnabled sys X a → obsPreserves sys ch Z X a

end FreedomTower

/-- Regression counterexample system (`0` = `s`, `1` = `t`, `2` = `bad`; `false` = `Rest`,
`true` = `Explore`): `Explore` is enabled at `0` leading to `bad` (`2`), disabled at `1`. -/
private def exploreRestSys : BoundarySystem Nat Bool Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := false
  floor n := n ≤ 1
  bearerFloor _ n := n ≤ 1
  floorImpliesBearer _ _ h := h
  on s a := match a with
    | false => s ≤ 1
    | true => s = 0
  next s a t := match a with
    | false => s ≤ 1 ∧ t = s
    | true => s = 0 ∧ t = 2
  onSerial s a hOn := match a with
    | false => ⟨s, hOn, rfl⟩
    | true => ⟨2, hOn, rfl⟩
  ordinaryEnabled s a := match a with
    | false => s ≤ 1
    | true => s = 0

private def exploreRestBlindChannel : ObsChannel Nat Bool Unit where
  report _ _ _ := ()

private def exploreRestCell : Range Nat where
  mem n := n = 0 ∨ n = 1
  witness := ⟨0, Or.inl rfl⟩

/-- **P0-3 Menu-freezing regression counterexample:**
On `X = {0, 1}` under a blind channel, the naive post-restriction tower certifies `F_∞`
(because `Explore` is dropped by `commonEnabled`), whereas state `0` fails `F_1^phys` and
menu-preserving `F_1^obs` properly rejects `X`. -/
theorem menuFreezingRegressionCounterexample :
    Gfp (naivePostRestrictionFreedomOp exploreRestSys exploreRestBlindChannel) exploreRestCell ∧
    ¬ physFreedom exploreRestSys 1 0 ∧
    ¬ obsFreedom exploreRestSys exploreRestBlindChannel 1 exploreRestCell := by
  let isCell : Range Nat → Prop := fun X => ∀ n, X.mem n ↔ (n = 0 ∨ n = 1)
  have hViabOfCell : ∀ X, isCell X → obsViable exploreRestSys exploreRestBlindChannel X := by
    intro X hX
    refine gfpGreatest (K := isCell) (fun Y hY => ?_) X hX
    refine ⟨fun n hn => ((hY n).mp hn).elim (fun h0 => h0 ▸ Nat.zero_le 1) (fun h1 => h1 ▸ Nat.le_refl 1),
      false, fun n hn => ((hY n).mp hn).elim (fun h0 => h0 ▸ Nat.zero_le 1) (fun h1 => h1 ▸ Nat.le_refl 1),
      fun Z ⟨_, _, hZ⟩ n => ?_⟩
    constructor
    · intro hn
      obtain ⟨s, hs, ⟨_, hEq⟩, _⟩ := (hZ n).mp hn
      exact hEq ▸ (hY s).mp hs
    · intro hn01
      exact (hZ n).mpr ⟨n, (hY n).mpr hn01,
        ⟨hn01.elim (fun h0 => h0 ▸ Nat.zero_le 1) (fun h1 => h1 ▸ Nat.le_refl 1), rfl⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · refine gfpGreatest (K := isCell) (fun X hX => ?_) exploreRestCell (fun _ => Iff.rfl)
    refine ⟨hViabOfCell X hX, fun a hComm => ⟨hComm, fun Y ⟨_, _, hY⟩ => ?_⟩⟩
    cases a with
    | false =>
      intro n
      constructor
      · intro hn
        obtain ⟨s, hs, ⟨_, hEq⟩, _⟩ := (hY n).mp hn
        exact hEq ▸ (hX s).mp hs
      · intro hn01
        exact (hY n).mpr ⟨n, (hX n).mpr hn01,
          ⟨hn01.elim (fun h0 => h0 ▸ Nat.zero_le 1) (fun h1 => h1 ▸ Nat.le_refl 1), rfl⟩, rfl⟩
    | true =>
      have h1On : exploreRestSys.on 1 true := hComm 1 ((hX 1).mpr (Or.inr rfl))
      exact False.elim (Nat.noConfusion h1On)
  · intro hF1
    have hNext := (hF1.2 true rfl).2 2 ⟨rfl, rfl⟩
    have hFloor2 := (gfpPostfixed (viableStepOpMono exploreRestSys) 2 hNext).1
    exact Nat.not_succ_le_self 1 hFloor2
  · intro hF1
    have hPhys := obsFreedomPhysUpperBound exploreRestSys exploreRestBlindChannel 1 exploreRestCell
      hF1 0 (Or.inl rfl)
    have hNext := (hPhys.2 true rfl).2 2 ⟨rfl, rfl⟩
    exact Nat.not_succ_le_self 1 (gfpPostfixed (viableStepOpMono exploreRestSys) 2 hNext).1

/-! ## 4. Dynamic Persistent Compatibility `W_R` & `LandedCatch` Witness -/

section PersistentCompatibility

variable {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}

/-- Step operator for dynamic persistent compatibility `W_R`:
every state in `X` satisfies `floor`, at least one safe common action exists, AND every
required right `R X a` is safely preserved (`K_Z(X, a)`). -/
def persistentCompatOp (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) (Z : Range S → Prop) (X : Range S) : Prop :=
  ObsFloor sys X ∧
  (∃ a, obsPreserves sys ch Z X a) ∧
  (∀ a, R X a → obsPreserves sys ch Z X a)

theorem persistentCompatOpMono (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) : MonotoneOp (persistentCompatOp sys ch R) :=
  fun _ _ hSub _ ⟨hFloor, ⟨a, hEx⟩, hAll⟩ =>
    ⟨hFloor, ⟨a, obsPreservesMono sys ch hSub _ a hEx⟩,
     fun a' hR => obsPreservesMono sys ch hSub _ a' (hAll a' hR)⟩

/-- Dynamic persistent compatibility kernel `W_R`. -/
def PersistentCompat (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) : Range S → Prop :=
  Gfp (persistentCompatOp sys ch R)

/-- **Constructive characterization (`persistentCompatibilityIff`, `0` axioms):**
`W_R X` holds iff `X` lies in a region `Reg` equipped with a nonblocking permission
relation `Perm` that (1) keeps `ObsFloor`, (2) includes all required rights `R`, and
(3) keeps every permitted action commonly enabled and all its observation-successors in `Reg`. -/
theorem persistentCompatibilityIff (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) (X : Range S) :
    PersistentCompat sys ch R X ↔
      ∃ (Reg : Range S → Prop) (Perm : Range S → Act → Prop),
        Reg X ∧
        (∀ Y, Reg Y → ObsFloor sys Y) ∧
        (∀ Y, Reg Y → ∃ a, Perm Y a) ∧
        (∀ Y a, Reg Y → R Y a → Perm Y a) ∧
        (∀ Y a, Reg Y → Perm Y a → obsPreserves sys ch Reg Y a) := by
  constructor
  · intro hW
    refine ⟨PersistentCompat sys ch R,
      fun Y a => obsPreserves sys ch (PersistentCompat sys ch R) Y a, hW, ?_, ?_, ?_, ?_⟩
    · intro Y hY
      exact (gfpPostfixed (persistentCompatOpMono sys ch R) Y hY).1
    · intro Y hY
      exact (gfpPostfixed (persistentCompatOpMono sys ch R) Y hY).2.1
    · intro Y a hY hR
      exact (gfpPostfixed (persistentCompatOpMono sys ch R) Y hY).2.2 a hR
    · intro Y a _ hPerm
      exact hPerm
  · rintro ⟨Reg, Perm, hX, hFloor, hNonblock, hIncl, hClosed⟩
    refine gfpGreatest (K := Reg) (fun Y hY => ?_) X hX
    refine ⟨hFloor Y hY, ?_, fun a hR => hClosed Y a hY (hIncl Y a hY hR)⟩
    obtain ⟨a, hPerm⟩ := hNonblock Y hY
    exact ⟨a, hClosed Y a hY hPerm⟩

/-- Pointwise `R ⊆ K` lemma: inside `W_R`, every required right `R X a` is safely preserved
within `W_R` (and in particular `commonEnabled`). -/
theorem persistentRightsSubsetSafe (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S} (hW : PersistentCompat sys ch R X) :
    ∀ a, R X a → obsPreserves sys ch (PersistentCompat sys ch R) X a :=
  fun a hR => (gfpPostfixed (persistentCompatOpMono sys ch R) X hW).2.2 a hR

/-- Dynamic persistent compatibility implies observational viability (`W_R ⊆ V^obs`). -/
theorem persistentCompatSubsetObsViable (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S} (hW : PersistentCompat sys ch R X) :
    obsViable sys ch X :=
  gfpMono (fun _ _ ⟨hFloor, hEx, _⟩ => ⟨hFloor, hEx⟩) X hW

end PersistentCompatibility

/-! ### `LandedCatch` Witness: Moored-Boat `F_∞` vs Widening, and `V^obs \ W_R` vs Timely Survey -/

/-- Season-4 `Dao.Core.Models.LandedCatch` plant wrapped as a `BoundarySystem`. -/
def fisheryBoundarySys : BoundarySystem State Act Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := Act.idle
  floor := Healthy
  bearerFloor _ := Healthy
  floorImpliesBearer _ _ h := h
  on s a := onMenu 4 s a
  next := (plant 4).step
  onSerial _ _ h := h
  ordinaryEnabled s a := onMenu 4 s a

/-- Coarse menu-only channel `catchAndMenu 4`. -/
def fisheryMenuChannel : ObsChannel State Act (Nat × Bool × Bool) where
  report _ _ t := catchAndMenu 4 t

/-- Timely Haul-1 survey channel `surveyAt 1`. -/
def fisherySurveyChannel : ObsChannel State Act (Nat × Bool × Bool) where
  report _ _ t := surveyAt 1 t

/-- Independent physical freedom requirement `R(X, a)`: `haul` is required whenever some
compatible state in `X` still has ≥ 4 breeders and an open season (`n < 4`) — i.e.,
safe 1-step hauling with safe closure headroom remains physically viable. -/
def fisheryHaulRight (X : Range State) (a : Act) : Prop :=
  a = Act.haul ∧ ∃ s, X.mem s ∧ ∃ r n, s = State.fishing r n ∧ 4 ≤ r ∧ n < 4

/-- Start cell `{fishing 4 0, fishing 7 0}` of the two admitted lakes before any survey. -/
def fisheryStartCell : Range State where
  mem s := s = State.fishing 4 0 ∨ s = State.fishing 7 0
  witness := ⟨State.fishing 4 0, Or.inl rfl⟩

/-- Moored small-boat singleton cell `{moored 2 1}`. -/
def fisheryMooredCell : Range State where
  mem s := s = State.moored 2 1
  witness := ⟨State.moored 2 1, rfl⟩

/-- **Moored-boat counterexample separating `F_∞` from genuine widening:**
`fisheryMooredCell = {moored 2 1}` satisfies `obsFreeForever` (`F_∞^obs`) and
`∀ k, physFreedom ... k (moored 2 1)` — yet `haul` is permanently absent from its menu,
whereas `fishing 4 0` has `haul` enabled. -/
theorem mooredBoatFreedomVsWideningCounterexample :
    obsFreeForever fisheryBoundarySys fisheryMenuChannel fisheryMooredCell ∧
    (∀ k, physFreedom fisheryBoundarySys k (State.moored 2 1)) ∧
    ¬ onMenu 4 (State.moored 2 1) Act.haul ∧
    onMenu 4 (State.fishing 4 0) Act.haul := by
  let isMoored21 : Range State → Prop := fun X => ∀ s, X.mem s ↔ s = State.moored 2 1
  have hViabOfMoored : ∀ X, isMoored21 X → obsViable fisheryBoundarySys fisheryMenuChannel X := by
    intro X hX
    refine gfpGreatest (K := isMoored21) (fun Y hY => ?_) X hX
    refine ⟨fun s hs => ((hY s).mp hs) ▸ Nat.le_refl 2, Act.idle,
      fun s hs => ((hY s).mp hs) ▸ ⟨State.moored 2 1, raw, .rest 2 1⟩,
      fun Z ⟨_, _, hZ⟩ s => ?_⟩
    have hOnly : ∀ z, Z.mem z → z = State.moored 2 1 := by
      intro z hz
      obtain ⟨u, hu, ⟨_, hStep⟩, _⟩ := (hZ z).mp hz
      rw [(hY u).mp hu] at hStep
      cases hStep
      rfl
    constructor
    · exact hOnly s
    · intro hs
      obtain ⟨w, hw⟩ := Z.witness
      have hwEq := hOnly w hw
      rw [hs, ← hwEq]
      exact hw
  have hInf : obsFreeForever fisheryBoundarySys fisheryMenuChannel fisheryMooredCell := by
    refine gfpGreatest (K := isMoored21) (fun X hX => ?_) fisheryMooredCell (fun _ => Iff.rfl)
    refine ⟨hViabOfMoored X hX, fun a ⟨s, hs, hOrd⟩ => ?_⟩
    have hsEq := (hX s).mp hs
    rw [hsEq] at hOrd
    obtain ⟨t, ask, hStep⟩ := hOrd
    cases hStep with
    | rest _ _ =>
      refine ⟨fun u hu => ((hX u).mp hu) ▸ ⟨State.moored 2 1, raw, .rest 2 1⟩,
        fun Z ⟨_, _, hZ⟩ u => ?_⟩
      have hOnly : ∀ z, Z.mem z → z = State.moored 2 1 := by
        intro z hz
        obtain ⟨w, hw, ⟨_, hSt⟩, _⟩ := (hZ z).mp hz
        rw [(hX w).mp hw] at hSt
        cases hSt
        rfl
      constructor
      · exact hOnly u
      · intro hu
        obtain ⟨w, hw⟩ := Z.witness
        have hwEq := hOnly w hw
        rw [hu, ← hwEq]
        exact hw
  have hNotHaul : ¬ onMenu 4 (State.moored 2 1) Act.haul := by
    intro ⟨_, _, hStep⟩
    cases hStep
  have hFishHaul : onMenu 4 (State.fishing 4 0) Act.haul :=
    (haulOnMenu 4 4 0).mpr ⟨Nat.le_add_left 2 2, Nat.zero_lt_succ 3⟩
  exact ⟨hInf, fun k => freeForeverPhysUpperBound fisheryBoundarySys fisheryMenuChannel hInf k _ rfl,
    hNotHaul, hFishHaul⟩

private theorem plantStepFishingHaul {r n : Nat} {t : State}
    (h : (plant 4).step (State.fishing r n) Act.haul t) :
    ∃ s, r = s + 2 ∧ n < 4 ∧ t = State.fishing (s + 1) (n + 1) := by
  obtain ⟨_, hStep⟩ := h
  cases hStep with
  | land s _ hSeason _ => exact ⟨s, rfl, hSeason, rfl⟩

private theorem plantStepFishingClose {r n : Nat} {t : State}
    (h : (plant 4).step (State.fishing r n) Act.close t) :
    ∃ s, r = s + 1 ∧ t = State.moored s n := by
  obtain ⟨_, hStep⟩ := h
  cases hStep with
  | tieUp s _ _ => exact ⟨s, rfl, rfl⟩

private theorem plantStepMooredIdle {r n : Nat} {t : State}
    (h : (plant 4).step (State.moored r n) Act.idle t) :
    t = State.moored r n := by
  obtain ⟨_, hStep⟩ := h
  cases hStep
  rfl

private theorem plantStepFishingIdleFalse {r n : Nat} {t : State}
    (h : (plant 4).step (State.fishing r n) Act.idle t) : False := by
  obtain ⟨_, hStep⟩ := h
  cases hStep

/-- **Concrete `Dao.Core.Models.LandedCatch` strictness witness:**
1. Before Haul-1 survey (`fisheryMenuChannel`), `fisheryStartCell`:
   - belongs to `obsViable` (`V^obs`),
   - satisfies opening compatibility (`R ⊆ K_{V^obs}`, i.e. `obsPreserves ... (obsViable ...)`),
   - yet does NOT belong to `PersistentCompat` (`W_R`), because `haul` keeps the pooled
     cell `{fishing 3 1, fishing 6 1}` where the large lake still requires `haul` while the
     small lake is driven to doomed `fishing 2 2`.
2. After timely Haul-1 survey (`fisherySurveyChannel` using `surveyAt 1`),
   `fisheryStartCell` IS restored inside `PersistentCompat` (`W_R`)! -/
theorem landedCatchSurveyRestoresPersistentCompat :
    obsViable fisheryBoundarySys fisheryMenuChannel fisheryStartCell ∧
    (∀ a, fisheryHaulRight fisheryStartCell a →
      obsPreserves fisheryBoundarySys fisheryMenuChannel
        (obsViable fisheryBoundarySys fisheryMenuChannel) fisheryStartCell a) ∧
    ¬ PersistentCompat fisheryBoundarySys fisheryMenuChannel fisheryHaulRight fisheryStartCell ∧
    PersistentCompat fisheryBoundarySys fisherySurveyChannel fisheryHaulRight fisheryStartCell := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `V^obs` under `fisheryMenuChannel` via `close` then `idle`
    let invStartOrMoored : Range State → Prop := fun X =>
      (∀ s, X.mem s → s = State.fishing 4 0 ∨ s = State.fishing 7 0) ∨
      (∀ s, X.mem s → ∃ r n, s = State.moored r n ∧ 2 ≤ r)
    refine gfpGreatest (K := invStartOrMoored) (fun X hX => ?_) fisheryStartCell (Or.inl fun _ h => h)
    cases hX with
    | inl hStart =>
      refine ⟨fun s hs => (hStart s hs).elim (fun h => h ▸ Nat.le_add_left 2 2)
          (fun h => h ▸ Nat.le_add_left 2 5),
        Act.close, fun s hs => (hStart s hs).elim
          (fun h => h ▸ (closeOnMenu 4 4 0).mpr (Nat.le_add_left 1 3))
          (fun h => h ▸ (closeOnMenu 4 7 0).mpr (Nat.le_add_left 1 6)),
        fun Y ⟨_, _, hY⟩ => Or.inr fun t ht => ?_⟩
      obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
      cases hStart s hs with
      | inl h4 =>
        rw [h4] at hStep
        obtain ⟨r, hEq, htEq⟩ := plantStepFishingClose hStep
        have hr3 : r = 3 := Nat.succ.inj hEq.symm
        exact ⟨3, 0, htEq.trans (congrArg (fun k => State.moored k 0) hr3), Nat.le_succ 2⟩
      | inr h7 =>
        rw [h7] at hStep
        obtain ⟨r, hEq, htEq⟩ := plantStepFishingClose hStep
        have hr6 : r = 6 := Nat.succ.inj hEq.symm
        exact ⟨6, 0, htEq.trans (congrArg (fun k => State.moored k 0) hr6), Nat.le_add_left 2 4⟩
    | inr hMoored =>
      refine ⟨fun s hs => let ⟨r, n, hsEq, hr⟩ := hMoored s hs; hsEq ▸ hr,
        Act.idle, fun s hs => let ⟨r, n, hsEq, _⟩ := hMoored s hs; hsEq ▸ ⟨State.moored r n, raw, .rest r n⟩,
        fun Y ⟨_, _, hY⟩ => Or.inr fun t ht => ?_⟩
      obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
      obtain ⟨r, n, hsEq, hr⟩ := hMoored s hs
      rw [hsEq] at hStep
      exact ⟨r, n, plantStepMooredIdle hStep, hr⟩
  · -- 2. Opening compatibility `R ⊆ K_{V^obs}` on `fisheryStartCell`
    intro a ⟨haEq, _⟩
    subst haEq
    refine ⟨fun s hs => hs.elim (fun h4 => h4 ▸ (haulOnMenu 4 4 0).mpr ⟨Nat.le_add_left 2 2, Nat.zero_lt_succ 3⟩)
        (fun h7 => h7 ▸ (haulOnMenu 4 7 0).mpr ⟨Nat.le_add_left 2 5, Nat.zero_lt_succ 3⟩),
      fun Y ⟨_, _, hY⟩ => ?_⟩
    let invAfter1OrMoored : Range State → Prop := fun Z =>
      (∀ s, Z.mem s → s = State.fishing 3 1 ∨ s = State.fishing 6 1) ∨
      (∀ s, Z.mem s → ∃ r n, s = State.moored r n ∧ 2 ≤ r)
    refine gfpGreatest (K := invAfter1OrMoored) (fun Z hZ => ?_) Y (Or.inl fun t ht => ?_)
    · cases hZ with
      | inl h36 =>
        refine ⟨fun s hs => (h36 s hs).elim (fun h => h ▸ Nat.le_succ 2)
            (fun h => h ▸ Nat.le_add_left 2 4),
          Act.close, fun s hs => (h36 s hs).elim
            (fun h => h ▸ (closeOnMenu 4 3 1).mpr (Nat.le_add_left 1 2))
            (fun h => h ▸ (closeOnMenu 4 6 1).mpr (Nat.le_add_left 1 5)),
          fun W ⟨_, _, hW⟩ => Or.inr fun u hu => ?_⟩
        obtain ⟨s, hs, hStep, _⟩ := (hW u).mp hu
        cases h36 s hs with
        | inl h3 =>
          rw [h3] at hStep
          obtain ⟨r, hEq, huEq⟩ := plantStepFishingClose hStep
          have hr2 : r = 2 := Nat.succ.inj hEq.symm
          exact ⟨2, 1, huEq.trans (congrArg (fun k => State.moored k 1) hr2), Nat.le_refl 2⟩
        | inr h6 =>
          rw [h6] at hStep
          obtain ⟨r, hEq, huEq⟩ := plantStepFishingClose hStep
          have hr5 : r = 5 := Nat.succ.inj hEq.symm
          exact ⟨5, 1, huEq.trans (congrArg (fun k => State.moored k 1) hr5), Nat.le_add_left 2 3⟩
      | inr hMoored =>
        refine ⟨fun s hs => let ⟨r, n, hsEq, hr⟩ := hMoored s hs; hsEq ▸ hr,
          Act.idle, fun s hs => let ⟨r, n, hsEq, _⟩ := hMoored s hs; hsEq ▸ ⟨State.moored r n, raw, .rest r n⟩,
          fun W ⟨_, _, hW⟩ => Or.inr fun u hu => ?_⟩
        obtain ⟨s, hs, hStep, _⟩ := (hW u).mp hu
        obtain ⟨r, n, hsEq, hr⟩ := hMoored s hs
        rw [hsEq] at hStep
        exact ⟨r, n, plantStepMooredIdle hStep, hr⟩
    · obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
      cases hs with
      | inl h4 =>
        rw [h4] at hStep
        obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep
        have hr2 : r = 2 := Nat.succ.inj (Nat.succ.inj hEq.symm)
        exact Or.inl (htEq.trans (congrArg (fun k => State.fishing (k + 1) 1) hr2))
      | inr h7 =>
        rw [h7] at hStep
        obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep
        have hr5 : r = 5 := Nat.succ.inj (Nat.succ.inj hEq.symm)
        exact Or.inr (htEq.trans (congrArg (fun k => State.fishing (k + 1) 1) hr5))
  · -- 3. `¬ W_R fisheryStartCell` under `fisheryMenuChannel`
    intro hW
    have hComm0 : commonEnabled fisheryBoundarySys fisheryStartCell Act.haul := fun s hs =>
      hs.elim (fun h4 => h4 ▸ (haulOnMenu 4 4 0).mpr ⟨Nat.le_add_left 2 2, Nat.zero_lt_succ 3⟩)
        (fun h7 => h7 ▸ (haulOnMenu 4 7 0).mpr ⟨Nat.le_add_left 2 5, Nat.zero_lt_succ 3⟩)
    let X1 : Range State :=
      { mem := fun t => ∃ s, fisheryStartCell.mem s ∧ (plant 4).step s Act.haul t ∧
          catchAndMenu 4 t = (1, true, true)
        witness := ⟨State.fishing 3 1, State.fishing 4 0, Or.inl rfl,
          ⟨raw, .land 2 0 (Nat.zero_lt_succ 3) rfl⟩, rfl⟩ }
    have hNext1 : ObsNext fisheryBoundarySys fisheryMenuChannel fisheryStartCell Act.haul X1 :=
      ⟨hComm0, (1, true, true), fun _ => Iff.rfl⟩
    have hR0 : fisheryHaulRight fisheryStartCell Act.haul :=
      ⟨rfl, State.fishing 7 0, Or.inr rfl, 7, 0, rfl, Nat.le_add_left 4 3, Nat.zero_lt_succ 3⟩
    have hW1 : PersistentCompat fisheryBoundarySys fisheryMenuChannel fisheryHaulRight X1 :=
      (persistentRightsSubsetSafe fisheryBoundarySys fisheryMenuChannel fisheryHaulRight hW
        Act.haul hR0).2 X1 hNext1
    have hX1_31 : X1.mem (State.fishing 3 1) :=
      ⟨State.fishing 4 0, Or.inl rfl, ⟨raw, .land 2 0 (Nat.zero_lt_succ 3) rfl⟩, rfl⟩
    have hX1_61 : X1.mem (State.fishing 6 1) :=
      ⟨State.fishing 7 0, Or.inr rfl, ⟨raw, .land 5 0 (Nat.zero_lt_succ 3) rfl⟩, rfl⟩
    have hComm1 : commonEnabled fisheryBoundarySys X1 Act.haul := by
      intro s ⟨u, hu, hStep, _⟩
      cases hu with
      | inl h4 =>
        rw [h4] at hStep
        obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep
        have hr2 : r = 2 := Nat.succ.inj (Nat.succ.inj hEq.symm)
        rw [htEq, hr2]
        exact (haulOnMenu 4 3 1).mpr ⟨Nat.le_succ 2, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
      | inr h7 =>
        rw [h7] at hStep
        obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep
        have hr5 : r = 5 := Nat.succ.inj (Nat.succ.inj hEq.symm)
        rw [htEq, hr5]
        exact (haulOnMenu 4 6 1).mpr ⟨Nat.le_add_left 2 4, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    let X2 : Range State :=
      { mem := fun t => ∃ s, X1.mem s ∧ (plant 4).step s Act.haul t ∧
          catchAndMenu 4 t = (2, true, true)
        witness := ⟨State.fishing 2 2, State.fishing 3 1, hX1_31,
          ⟨raw, .land 1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) rfl⟩, rfl⟩ }
    have hNext2 : ObsNext fisheryBoundarySys fisheryMenuChannel X1 Act.haul X2 :=
      ⟨hComm1, (2, true, true), fun _ => Iff.rfl⟩
    have hR1 : fisheryHaulRight X1 Act.haul :=
      ⟨rfl, State.fishing 6 1, hX1_61, 6, 1, rfl, Nat.le_add_left 4 2,
        Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    have hW2 : PersistentCompat fisheryBoundarySys fisheryMenuChannel fisheryHaulRight X2 :=
      (persistentRightsSubsetSafe fisheryBoundarySys fisheryMenuChannel fisheryHaulRight hW1
        Act.haul hR1).2 X2 hNext2
    have hX2_22 : X2.mem (State.fishing 2 2) :=
      ⟨State.fishing 3 1, hX1_31, ⟨raw, .land 1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) rfl⟩, rfl⟩
    obtain ⟨_, ⟨a, hComm2, hNext2Obs⟩, _⟩ :=
      gfpPostfixed (persistentCompatOpMono fisheryBoundarySys fisheryMenuChannel fisheryHaulRight) X2 hW2
    cases a with
    | haul =>
      have hStep23 : (plant 4).step (State.fishing 2 2) Act.haul (State.fishing 1 3) :=
        ⟨raw, .land 0 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) rfl⟩
      obtain ⟨Y3, hObs3, hY3_13⟩ :=
        obsNextLiftOfPhysical fisheryBoundarySys fisheryMenuChannel hComm2 hX2_22 hStep23
      have hFloor3 := (gfpPostfixed (persistentCompatOpMono fisheryBoundarySys fisheryMenuChannel fisheryHaulRight)
        Y3 (hNext2Obs Y3 hObs3)).1 (State.fishing 1 3) hY3_13
      exact Nat.not_succ_le_self 1 hFloor3
    | close =>
      have hStep2M : (plant 4).step (State.fishing 2 2) Act.close (State.moored 1 2) :=
        ⟨fun _ => false, .tieUp 1 2 (Or.inl rfl)⟩
      obtain ⟨Y3, hObs3, hY3_12⟩ :=
        obsNextLiftOfPhysical fisheryBoundarySys fisheryMenuChannel hComm2 hX2_22 hStep2M
      have hFloor3 := (gfpPostfixed (persistentCompatOpMono fisheryBoundarySys fisheryMenuChannel fisheryHaulRight)
        Y3 (hNext2Obs Y3 hObs3)).1 (State.moored 1 2) hY3_12
      exact Nat.not_succ_le_self 1 hFloor3
    | idle =>
      obtain ⟨_, hSt⟩ := hComm2 (State.fishing 2 2) hX2_22
      exact plantStepFishingIdleFalse hSt
  · -- 4. `W_R fisheryStartCell` holds under `fisherySurveyChannel` (`surveyAt 1`)
    let Reg : Range State → Prop := fun X =>
      (∀ s, X.mem s → s = State.fishing 4 0 ∨ s = State.fishing 7 0) ∨
      (∀ s, X.mem s → s = State.fishing 3 1) ∨
      (∀ s, X.mem s → s = State.fishing 6 1) ∨
      (∀ s, X.mem s → s = State.fishing 5 2) ∨
      (∀ s, X.mem s → s = State.fishing 4 3) ∨
      (∀ s, X.mem s → s = State.fishing 3 4) ∨
      (∀ s, X.mem s → ∃ r n, s = State.moored r n ∧ 2 ≤ r)
    refine gfpGreatest (K := Reg) (fun X hX => ?_) fisheryStartCell (Or.inl fun _ h => h)
    rcases hX with hStart | hSmall1 | hLarge1 | hLarge2 | hLarge3 | hLarge4 | hMoored
    · -- Start `{4, 7}`: `haul` splits via `surveyAt 1` into `{3 1}` or `{6 1}`; `close` is not required by `R`
      have hHaulSafe : obsPreserves fisheryBoundarySys fisherySurveyChannel Reg X Act.haul := by
        refine ⟨fun s hs => (hStart s hs).elim
            (fun h4 => h4 ▸ (haulOnMenu 4 4 0).mpr ⟨Nat.le_add_left 2 2, Nat.zero_lt_succ 3⟩)
            (fun h7 => h7 ▸ (haulOnMenu 4 7 0).mpr ⟨Nat.le_add_left 2 5, Nat.zero_lt_succ 3⟩),
          fun Y ⟨_, o, hY⟩ => ?_⟩
        obtain ⟨t₀, ht₀⟩ := Y.witness
        obtain ⟨s₀, hs₀, hStep₀, ho₀⟩ := (hY t₀).mp ht₀
        cases hStart s₀ hs₀ with
        | inl h4 =>
          rw [h4] at hStep₀
          obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep₀
          have hr2 : r = 2 := Nat.succ.inj (Nat.succ.inj hEq.symm)
          have hoVal : o = (1, true, false) := ho₀.symm.trans (by rw [htEq, hr2]; rfl)
          refine Or.inr (Or.inl fun u hu => ?_)
          obtain ⟨su, hsu, hStepU, hoU⟩ := (hY u).mp hu
          cases hStart su hsu with
          | inl hu4 =>
            rw [hu4] at hStepU
            obtain ⟨ru, hEqU, _, htEqU⟩ := plantStepFishingHaul hStepU
            have hru2 : ru = 2 := Nat.succ.inj (Nat.succ.inj hEqU.symm)
            rw [htEqU, hru2]
          | inr hu7 =>
            rw [hu7] at hStepU
            obtain ⟨ru, hEqU, _, htEqU⟩ := plantStepFishingHaul hStepU
            have hru5 : ru = 5 := Nat.succ.inj (Nat.succ.inj hEqU.symm)
            have hClash : (1, true, true) = (1, true, false) :=
              (by rw [htEqU, hru5] at hoU; exact hoU.trans hoVal)
            exact False.elim (Bool.noConfusion (congrArg (fun p => p.2.2) hClash))
        | inr h7 =>
          rw [h7] at hStep₀
          obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep₀
          have hr5 : r = 5 := Nat.succ.inj (Nat.succ.inj hEq.symm)
          have hoVal : o = (1, true, true) := ho₀.symm.trans (by rw [htEq, hr5]; rfl)
          refine Or.inr (Or.inr (Or.inl fun u hu => ?_))
          obtain ⟨su, hsu, hStepU, hoU⟩ := (hY u).mp hu
          cases hStart su hsu with
          | inl hu4 =>
            rw [hu4] at hStepU
            obtain ⟨ru, hEqU, _, htEqU⟩ := plantStepFishingHaul hStepU
            have hru2 : ru = 2 := Nat.succ.inj (Nat.succ.inj hEqU.symm)
            have hClash : (1, true, false) = (1, true, true) :=
              (by rw [htEqU, hru2] at hoU; exact hoU.trans hoVal)
            exact False.elim (Bool.noConfusion (congrArg (fun p => p.2.2) hClash))
          | inr hu7 =>
            rw [hu7] at hStepU
            obtain ⟨ru, hEqU, _, htEqU⟩ := plantStepFishingHaul hStepU
            have hru5 : ru = 5 := Nat.succ.inj (Nat.succ.inj hEqU.symm)
            rw [htEqU, hru5]
      refine ⟨fun s hs => (hStart s hs).elim (fun h4 => h4 ▸ Nat.le_add_left 2 2)
          (fun h7 => h7 ▸ Nat.le_add_left 2 5),
        ⟨Act.haul, hHaulSafe⟩, fun a ⟨haEq, _⟩ => haEq ▸ hHaulSafe⟩
    · -- Small lake after Haul 1 `{fishing 3 1}`: `R` is empty, `close` -> `{moored 2 1}`
      have hNoR : ∀ a, ¬ fisheryHaulRight X a := by
        intro a ⟨_, s, hs, r, n, hsEq, hr, _⟩
        have hs31 : s = State.fishing 3 1 := hSmall1 s hs
        have hReq : r = 3 := congrArg brood (hsEq.symm.trans hs31)
        rw [hReq] at hr
        exact Nat.not_succ_le_self 3 hr
      refine ⟨fun s hs => (hSmall1 s hs) ▸ Nat.le_succ 2,
        ⟨Act.close, fun s hs => (hSmall1 s hs) ▸ (closeOnMenu 4 3 1).mpr (Nat.le_add_left 1 2),
          fun Y ⟨_, _, hY⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun t ht => ?_)))))⟩,
        fun a hR => False.elim (hNoR a hR)⟩
      obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
      rw [hSmall1 s hs] at hStep
      obtain ⟨r, hEq, htEq⟩ := plantStepFishingClose hStep
      have hr2 : r = 2 := Nat.succ.inj hEq.symm
      exact ⟨2, 1, htEq.trans (congrArg (fun k => State.moored k 1) hr2), Nat.le_refl 2⟩
    · -- Large lake `{fishing 6 1}`: `haul` -> `{fishing 5 2}`
      have hHaulSafe : obsPreserves fisheryBoundarySys fisherySurveyChannel Reg X Act.haul := by
        refine ⟨fun s hs => (hLarge1 s hs) ▸
            (haulOnMenu 4 6 1).mpr ⟨Nat.le_add_left 2 4, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩,
          fun Y ⟨_, _, hY⟩ => Or.inr (Or.inr (Or.inr (Or.inl fun t ht => ?_)))⟩
        obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
        rw [hLarge1 s hs] at hStep
        obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep
        have hr4 : r = 4 := Nat.succ.inj (Nat.succ.inj hEq.symm)
        rw [htEq, hr4]
      refine ⟨fun s hs => (hLarge1 s hs) ▸ Nat.le_add_left 2 4,
        ⟨Act.haul, hHaulSafe⟩, fun a ⟨haEq, _⟩ => haEq ▸ hHaulSafe⟩
    · -- Large lake `{fishing 5 2}`: `haul` -> `{fishing 4 3}`
      have hHaulSafe : obsPreserves fisheryBoundarySys fisherySurveyChannel Reg X Act.haul := by
        refine ⟨fun s hs => (hLarge2 s hs) ▸
            (haulOnMenu 4 5 2).mpr ⟨Nat.le_add_left 2 3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩,
          fun Y ⟨_, _, hY⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun t ht => ?_))))⟩
        obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
        rw [hLarge2 s hs] at hStep
        obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep
        have hr3 : r = 3 := Nat.succ.inj (Nat.succ.inj hEq.symm)
        rw [htEq, hr3]
      refine ⟨fun s hs => (hLarge2 s hs) ▸ Nat.le_add_left 2 3,
        ⟨Act.haul, hHaulSafe⟩, fun a ⟨haEq, _⟩ => haEq ▸ hHaulSafe⟩
    · -- Large lake `{fishing 4 3}`: `haul` -> `{fishing 3 4}`
      have hHaulSafe : obsPreserves fisheryBoundarySys fisherySurveyChannel Reg X Act.haul := by
        refine ⟨fun s hs => (hLarge3 s hs) ▸
            (haulOnMenu 4 4 3).mpr ⟨Nat.le_add_left 2 2, Nat.lt_succ_self 3⟩,
          fun Y ⟨_, _, hY⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun t ht => ?_)))))⟩
        obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
        rw [hLarge3 s hs] at hStep
        obtain ⟨r, hEq, _, htEq⟩ := plantStepFishingHaul hStep
        have hr2 : r = 2 := Nat.succ.inj (Nat.succ.inj hEq.symm)
        rw [htEq, hr2]
      refine ⟨fun s hs => (hLarge3 s hs) ▸ Nat.le_add_left 2 2,
        ⟨Act.haul, hHaulSafe⟩, fun a ⟨haEq, _⟩ => haEq ▸ hHaulSafe⟩
    · -- Large lake `{fishing 3 4}`: season ended (`n = 4`), `R` is empty, `close` -> `{moored 2 4}`
      have hNoR : ∀ a, ¬ fisheryHaulRight X a := by
        intro a ⟨_, s, hs, r, n, hsEq, _, hn⟩
        have hs34 : s = State.fishing 3 4 := hLarge4 s hs
        have hnEq : n = 4 := congrArg catchCount (hsEq.symm.trans hs34)
        rw [hnEq] at hn
        exact Nat.lt_irrefl 4 hn
      refine ⟨fun s hs => (hLarge4 s hs) ▸ Nat.le_succ 2,
        ⟨Act.close, fun s hs => (hLarge4 s hs) ▸ (closeOnMenu 4 3 4).mpr (Nat.le_add_left 1 2),
          fun Y ⟨_, _, hY⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun t ht => ?_)))))⟩,
        fun a hR => False.elim (hNoR a hR)⟩
      obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
      rw [hLarge4 s hs] at hStep
      obtain ⟨r, hEq, htEq⟩ := plantStepFishingClose hStep
      have hr2 : r = 2 := Nat.succ.inj hEq.symm
      exact ⟨2, 4, htEq.trans (congrArg (fun k => State.moored k 4) hr2), Nat.le_refl 2⟩
    · -- Moored states `{moored r n}` (`2 ≤ r`): `R` is empty, `idle` -> `{moored r n}`
      have hNoR : ∀ a, ¬ fisheryHaulRight X a := by
        intro a ⟨_, s, hs, _, _, hsEq, _⟩
        obtain ⟨r, n, hmEq, _⟩ := hMoored s hs
        exact State.noConfusion (hmEq.symm.trans hsEq)
      refine ⟨fun s hs => let ⟨_, _, hmEq, hr⟩ := hMoored s hs; hmEq ▸ hr,
        ⟨Act.idle, fun s hs => let ⟨r, n, hmEq, _⟩ := hMoored s hs; hmEq ▸ ⟨State.moored r n, raw, .rest r n⟩,
          fun Y ⟨_, _, hY⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun t ht => ?_)))))⟩,
        fun a hR => False.elim (hNoR a hR)⟩
      obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
      obtain ⟨r, n, hmEq, hr⟩ := hMoored s hs
      rw [hmEq] at hStep
      exact ⟨r, n, plantStepMooredIdle hStep, hr⟩

/-! ## 5. Constructive Nonblocking Decentralized Compatibility (`rectangularCompatibilityIff`) -/

section DecentralizedCompatibility

variable {I : Type w} {H : Type u} {Obs : I → Type v} {ActI : I → Type x}

/-- Observable rectangular hull `Rect_q(P)`: joint `(h, a)` belongs to `Rect_q(P)` iff
each agent `i`'s local observation `q i h` and local action `a i` match some `(h', a')` in `P`. -/
def Rect (q : ∀ i : I, H → Obs i) (P : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i) : Prop :=
  ∀ i : I, ∃ h' a', P h' a' ∧ q i h' = q i h ∧ a' i = a i

/-- Product of decentralized observation-local permission relations `Perm i`. -/
def ProdPerm (Perm : ∀ i : I, Obs i → ActI i → Prop) (q : ∀ i : I, H → Obs i)
    (h : H) (a : ∀ i : I, ActI i) : Prop :=
  ∀ i : I, Perm i (q i h) (a i)

/-- **Exact decentralized factorization (`rectangularExactFactorIff`, `0` axioms):**
under inhabited `(_i₀ : I)`, `(_h₀ : H)`, and `(_a₀ : ∀ i : I, ActI i)`, a decentralized
product permission family `Perm` realizes `J` (`ProdPerm Perm q h a ↔ J h a`) iff `J` is
closed under `Rect_q`. -/
theorem rectangularExactFactorIff (_i₀ : I) (_h₀ : H) (_a₀ : ∀ i : I, ActI i)
    (q : ∀ i : I, H → Obs i)
    (J : H → (∀ i : I, ActI i) → Prop) :
    (∃ Perm : (∀ i : I, Obs i → ActI i → Prop),
      ∀ h a, ProdPerm Perm q h a ↔ J h a) ↔
    (∀ h a, Rect q J h a → J h a) := by
  constructor
  · rintro ⟨Perm, hExact⟩ h a hRect
    apply (hExact h a).mp
    intro i
    obtain ⟨h', a', hJ, hqEq, haEq⟩ := hRect i
    exact hqEq ▸ haEq ▸ ((hExact h' a').mpr hJ i)
  · intro hRectClosed
    refine ⟨fun i o ai => ∃ h' a', J h' a' ∧ q i h' = o ∧ a' i = ai, fun h a => ?_⟩
    exact ⟨fun hProd => hRectClosed h a hProd, fun hJ i => ⟨h, a, hJ, rfl, rfl⟩⟩

/-- **Nonblocking exact decentralized factorization (`rectangularNonblockingExactFactorIff`, `0` axioms):**
`Perm` is nonblocking and exactly realizes `J` iff `J` is serial on every history and closed
under `Rect_q`. -/
theorem rectangularNonblockingExactFactorIff (i₀ : I) (h₀ : H) (a₀ : ∀ i : I, ActI i)
    (q : ∀ i : I, H → Obs i)
    (J : H → (∀ i : I, ActI i) → Prop) :
    (∃ Perm : (∀ i : I, Obs i → ActI i → Prop),
      (∀ h, ∃ a, ProdPerm Perm q h a) ∧
      (∀ h a, ProdPerm Perm q h a ↔ J h a)) ↔
    ((∀ h, ∃ a, J h a) ∧ (∀ h a, Rect q J h a → J h a)) := by
  constructor
  · rintro ⟨Perm, hNb, hExact⟩
    refine ⟨fun h => let ⟨a, ha⟩ := hNb h; ⟨a, (hExact h a).mp ha⟩, ?_⟩
    exact (rectangularExactFactorIff i₀ h₀ a₀ q J).mp ⟨Perm, hExact⟩
  · rintro ⟨hSerial, hRectClosed⟩
    obtain ⟨Perm, hExact⟩ := (rectangularExactFactorIff i₀ h₀ a₀ q J).mpr hRectClosed
    refine ⟨Perm, fun h => let ⟨a, ha⟩ := hSerial h; ⟨a, (hExact h a).mpr ha⟩, hExact⟩

/-- **Constructive nonblocking decentralized compatibility (`rectangularCompatibilityIff`, `0` axioms):**
Under inhabited `(_i₀ : I)`, `(_h₀ : H)`, and `(_a₀ : ∀ i : I, ActI i)`, a nonblocking
decentralized product permission family `Perm` preserving `R` and lying inside `J` exists
iff there exists a nonblocking joint relation `D` such that `Rect_q(R ∪ D) ⊆ J`. -/
theorem rectangularCompatibilityIff (_i₀ : I) (_h₀ : H) (_a₀ : ∀ i : I, ActI i)
    (q : ∀ i : I, H → Obs i)
    (R J : H → (∀ i : I, ActI i) → Prop) :
    (∃ Perm : (∀ i : I, Obs i → ActI i → Prop),
      (∀ h, ∃ a, ProdPerm Perm q h a) ∧
      (∀ h a, R h a → ProdPerm Perm q h a) ∧
      (∀ h a, ProdPerm Perm q h a → J h a)) ↔
    (∃ D : H → (∀ i : I, ActI i) → Prop,
      (∀ h, ∃ a, D h a) ∧
      (∀ h a, Rect q (fun h' a' => R h' a' ∨ D h' a') h a → J h a)) := by
  constructor
  · rintro ⟨Perm, hNonblock, hPresR, hInJ⟩
    refine ⟨fun h a => ProdPerm Perm q h a, hNonblock, fun h a hRect => ?_⟩
    apply hInJ h a
    intro i
    obtain ⟨h', a', hUnion, hqEq, haEq⟩ := hRect i
    have hPermPrime : Perm i (q i h') (a' i) := match hUnion with
      | .inl hR => hPresR h' a' hR i
      | .inr hD => hD i
    exact hqEq ▸ haEq ▸ hPermPrime
  · rintro ⟨D, hNonblock, hRectSub⟩
    let Perm : ∀ i : I, Obs i → ActI i → Prop :=
      fun i o ai => ∃ h' a', (R h' a' ∨ D h' a') ∧ q i h' = o ∧ a' i = ai
    refine ⟨Perm, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨a, hDa⟩ := hNonblock h
      exact ⟨a, fun i => ⟨h, a, Or.inr hDa, rfl, rfl⟩⟩
    · intro h a hRa i
      exact ⟨h, a, Or.inl hRa, rfl, rfl⟩
    · intro h a hProd
      exact hRectSub h a hProd

/-- Specialization of `rectangularCompatibilityIff` at `R = ∅` (nonblocking containment
generalization of `factorIff` excluding empty-product vacuity). -/
theorem rectangularFactorIff (i₀ : I) (h₀ : H) (a₀ : ∀ i : I, ActI i)
    (q : ∀ i : I, H → Obs i)
    (J : H → (∀ i : I, ActI i) → Prop) :
    (∃ Perm : (∀ i : I, Obs i → ActI i → Prop),
      (∀ h, ∃ a, ProdPerm Perm q h a) ∧
      (∀ h a, ProdPerm Perm q h a → J h a)) ↔
    (∃ D : H → (∀ i : I, ActI i) → Prop,
      (∀ h, ∃ a, D h a) ∧
      (∀ h a, Rect q D h a → J h a)) := by
  constructor
  · intro h
    have hCompat := (rectangularCompatibilityIff i₀ h₀ a₀ q (fun _ _ => False) J).mp
      (match h with
      | ⟨Perm, hNb, hJ⟩ => ⟨Perm, hNb, fun _ _ hF => False.elim hF, hJ⟩)
    obtain ⟨D, hNb, hRect⟩ := hCompat
    refine ⟨D, hNb, fun h' a' hR => hRect h' a' fun i => ?_⟩
    obtain ⟨h'', a'', hD, hq, ha⟩ := hR i
    exact ⟨h'', a'', Or.inr hD, hq, ha⟩
  · rintro ⟨D, hNb, hRect⟩
    have hCompat := (rectangularCompatibilityIff i₀ h₀ a₀ q (fun _ _ => False) J).mpr
      ⟨D, hNb, fun h' a' hR => hRect h' a' fun i => by
        obtain ⟨h'', a'', hUnion, hq, ha⟩ := hR i
        exact ⟨h'', a'', hUnion.elim False.elim id, hq, ha⟩⟩
    obtain ⟨Perm, hNbP, _, hJ⟩ := hCompat
    exact ⟨Perm, hNbP, hJ⟩

/-- **Obstruction corollary:** if `Rect_q(R)` already enters `¬ J` at some `(h, a)`, NO
nonblocking decentralized permission family can both preserve `R` and stay inside `J`. -/
theorem rectangularConflictRefutesCompat (i₀ : I) (h₀ : H) (a₀ : ∀ i : I, ActI i)
    (q : ∀ i : I, H → Obs i)
    (R J : H → (∀ i : I, ActI i) → Prop) {h : H} {a : ∀ i : I, ActI i}
    (hRect : Rect q R h a) (hBad : ¬ J h a) :
    ¬ ∃ Perm : (∀ i : I, Obs i → ActI i → Prop),
      (∀ h', ∃ a', ProdPerm Perm q h' a') ∧
      (∀ h' a', R h' a' → ProdPerm Perm q h' a') ∧
      (∀ h' a', ProdPerm Perm q h' a' → J h' a') := by
  intro hEx
  obtain ⟨D, _, hSub⟩ := (rectangularCompatibilityIff i₀ h₀ a₀ q R J).mp hEx
  exact hBad (hSub h a fun i =>
    let ⟨h', a', hR, hq, ha⟩ := hRect i
    ⟨h', a', Or.inl hR, hq, ha⟩)

end DecentralizedCompatibility

end Dao.Alignment.Theory.CompatCore
