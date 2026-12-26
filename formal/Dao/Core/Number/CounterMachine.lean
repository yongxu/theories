import Dao.Core.Meta
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.CoveringAndGluing
import Dao.Core.Structure.SelfReferenceBoundary
import Dao.Core.Number.NumberGenesis
import Dao.Core.Number.StockInitiality
import Dao.Core.Number.NumberArithmetic
import Dao.Core.Number.ModalFixpoint

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Finite-Control Counter Machines and Honest Program Boundaries

**Main theorem.** `cmHaltsIffMuFormula`: a finite-control counter machine halts from configuration `c` exactly when the modal least-fixed-point formula `cmHaltsFormula` holds at `c`.

**Main theorem.** `noInternalDiagonalHaltingDecider`: for any program family `DiagFamily` closed under the diagonal flip transform up to halting equivalence, no member program decides halting for every program in the family.

## Honest Scope, Assumptions & Boundaries

This module supplies a constructive (`Init`-only, without `sorry`, `admit`, `native_decide`,
`unsafe`, `funext`, `.injEq`, or handwritten `sizeOf`) Lean 4 formalization of
finite-control Minsky counter machines directly connected to `StockInitiality`, `NumberArithmetic`,
and `ModalFixpoint`, together with three honest program boundaries.

### Sections

- **§1 (Finite-Control Minsky Counter Machine, `FinCounterMachine`).**
  Defines constructive finite covers (`FinCover`, `MemFin`) without `List`, `Nat`, or `Fin`,
  finite-control machines `FinCounterMachine PC Reg` carrying explicit `eqReg` with `ReflectsEq`,
  deterministic `cmStep` using only `N.step`, `N.predOpt`, and `eqReg`, relational `cmProcess`,
  `runStepsN` via `N.fold`, and halting/non-halting (`Halts`, `NeverHalts`). Connects them exactly
  to `ModalFixpoint.evalMu` (`cmHaltsIffMuFormula`, `cmNeverHaltsIffNuFormula`,
  `cmNotHaltsIffNeverHalts` via `notMuReachIffNuAvoid`) and finite step counts
  (`cmHaltsIffExistsStep`).

- **§2 (Direct `Stock TreeTag` Refinement).**
  Instantiates the *same* `FinCounterMachine PC Reg` directly on raw heterogeneous
  `Stock TreeTag` registers (`StockConfig`, `smStep`, `smRunStepsN`) with arbitrary insertion tag
  policy `tagChoice : PC → TreeTag`. Normalizes pointwise via `StockInitiality.normalizeStock` and
  proves all four refinement laws (`stockMachineStepRefines`, `stockMachineRunRefines`,
  `stockMachineHaltsIff`, `stockMachineTagIndep`).

- **§3 (Concrete Verified Counter-Machine Programs).**
  Defines explicit small `PC` and `Reg2` carriers and verifies four programs by actual `cmStep` /
  `runStepsN` execution over any `N : InitialUnfolding A` (`A : Type`):
  `addProgram` (`addProgramRunsExact`, verified endpoint budget `addTime`), `doubleProgram`
  (`doubleProgramRunsExact`, pure `decOrZero`/`inc`/`inc` doubling, verified endpoint budget),
  `zeroBranchProgram` (`zeroBranchProgramOnZero`, `zeroBranchProgramOnPos`), and `loopProgram`
  (`loopProgramNeverHalts` via `ν`-invariant). Note: `RunsExact` theorems verify the expected
  final configuration at the supplied budget (halted states stay stationary); their signatures do
  not separately assert first-halting minimality (`∀ k < budget, ¬ isHalted ...`).

- **§4 (Three Honest Program Boundaries).**
  1. Concrete diagonal flip transformation (`diagFlipMachine`, `diagFlipHaltsIffOutputZero`) and
     conditional family undecidability (`noInternalDiagonalHaltingDecider`): the flip combinator is
     constructed concretely, while `noInternalDiagonalHaltingDecider` quantifies over supplied
     families `DiagFamily` assuming semantic closure `hasDiagFlip` up to halting equivalence
     (`∀ D, ∃ D', ∀ x`) with arbitrary external `enc` and `initRegs`. No concrete closed family
     instance or effective universal encoding is constructed in this module.
  2. Countdown prefix split and non-halting monitor blindness (`countdownPrefixSplit`,
     `soundNonhaltingCertMissesLoopMate`): explicitly marks visible state = `(pc, register r0)`
     and hidden state = program table / untaken zero-branch, applying
     `Observation.agreeRefutesClosedCert` with zero `funext`.
  3. Data-level well-founded rank termination (`rankedCounterMachineRunTotal`,
     `loopHasNoDecreasingRank`): builds a data-level total executor `runTotal : Config → Config`
     from `NumberArithmetic.ltAcc` (zero `Nat`).

- **§5 (Post-Hoc `Nat` / `FiniteLog` / `CoveringAndGluing` Adapters — outside §§1–4).**
  Isolates all `Nat` / `List` bridges: `countdownFiniteLogSplit` instantiates
  `FiniteLog.splitPassesBad` (with `Safe := Halts`, alarm `true` = certify non-halting), and
  `rankedMachinePromotesViaStepMachine` instantiates
  `Dao.Core.Structure.CoveringAndGluing.rankedExecPromotesToTotal` on `natInitialUnfolding`, explicitly noting
  that `WallTaint.dischargeEff` clears ONLY `hasEff` while preserving `hasS2`, `hasS3`, and `hasU`.

### Zero `Nat` / `List` / `Fin` Discipline (handwritten code vs compiler-generated)

Core sections §§1–4 contain zero handwritten references to `Nat`, `List`, `Fin`, or `sizeOf`.
Transitive imports contain `Nat`/`List` in unrelated sections outside §§1–4's dependency cone.
Note honestly that `genSizeOf` / `genSizeOfSpec` remain at Lean `v4.30.0-rc2` defaults (`true`), so
compiler-generated `Nat`-valued `SizeOf` declarations exist for data inductives in this module;
`collectAxioms` does not exclude those.

### Explicitly NOT Claimed

- **NO** full Turing-machine ↔ 2-counter machine compilation equivalence.
- **NO** general Rice theorem.
- **NO** claim that loop witnesses prove total-function separation over primitive recursion.
- **NO** external Turing-machine universality claim or concrete closed `DiagFamily` instance in
  `noInternalDiagonalHaltingDecider` (the flip transform `diagFlipMachine` is concrete, while the
  no-decider theorem quantifies over supplied families assuming semantic closure `hasDiagFlip` and
  external `enc`/`initRegs`).
- `WallTaint.dischargeEff` clears **ONLY** `hasEff` while preserving `hasS2`, `hasS3`, and `hasU`.
- Finite control (`FinCover`), decidable register equality (`eqReg`), and the `InitialUnfolding A`
  register substrate are explicit inputs; this module does not derive physical discreteness from a
  continuous substrate.
-/

namespace Dao.Core.Number.CounterMachine

open Dao.Core.Kernel
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Number.NumberGenesis
open Dao.Core.Number.StockInitiality
open Dao.Core.Number.NumberArithmetic
open Dao.Core.Number.ModalFixpoint

universe u w

/-! ## §0. Small `Bool` & Register Helpers (without `funext`) -/

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem trueNeFalse : true ≠ false :=
  fun h => falseNeTrue h.symm

private theorem isNoneFalseOfEqSome {α : Type u} {a : α} {o : Option α}
    (h : o = some a) (hn : o = none) : False :=
  let isNone : Option α → Prop
    | none => True
    | some _ => False
  Eq.subst (motive := isNone) h (Eq.subst (motive := isNone) hn.symm trivial)

private theorem somePayloadEq {α : Type u} {a b : α} (h : (some a : Option α) = some b) : a = b :=
  let unwrap : Option α → α
    | none => a
    | some x => x
  congrArg unwrap h

private theorem optMapNoneIff {α β : Type u} (f : α → β) (o : Option α) :
    o.map f = none ↔ o = none :=
  match o with
  | none => ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ =>
    ⟨fun h => False.elim (isNoneFalseOfEqSome rfl h),
     fun h => False.elim (isNoneFalseOfEqSome rfl h)⟩

private theorem optMapSomeEq {α β : Type u} (f : α → β) (o : Option α) {b : β}
    (h : o.map f = some b) : ∃ a : α, o = some a ∧ f a = b :=
  match o, h with
  | none, h => False.elim (isNoneFalseOfEqSome h rfl)
  | some a, h => ⟨a, rfl, somePayloadEq h⟩

private theorem predOptNoneEqZero' {A : Type u} (N : InitialUnfolding A) {x : A}
    (h : N.predOpt x = none) : x = N.zero :=
  (N.reconstructPredOpt x).symm.trans (congrArg N.reconstruct h)

private theorem predOptSomeEqStep' {A : Type u} (N : InitialUnfolding A) {x p : A}
    (h : N.predOpt x = some p) : x = N.step p :=
  (N.reconstructPredOpt x).symm.trans (congrArg N.reconstruct h)

/-- Update register `r` to `val` using explicit boolean register equality `eqReg`. -/
def updateReg {Reg : Type u} {A : Type u} (eqReg : Reg → Reg → Bool)
    (regs : Reg → A) (r : Reg) (val : A) : Reg → A :=
  fun r' =>
    match eqReg r' r with
    | true => val
    | false => regs r'

theorem updateRegSelf {Reg : Type u} {A : Type u} {eqReg : Reg → Reg → Bool}
    (hEq : ReflectsEq eqReg) (regs : Reg → A) (r : Reg) (val : A) :
    updateReg eqReg regs r val r = val :=
  have hTrue : eqReg r r = true := (hEq r r).mpr rfl
  Eq.subst
    (motive := fun b => (match b with | true => val | false => regs r) = val)
    hTrue.symm rfl

theorem updateRegOther {Reg : Type u} {A : Type u} {eqReg : Reg → Reg → Bool}
    (hEq : ReflectsEq eqReg) (regs : Reg → A) {r r' : Reg} (hNe : r' ≠ r) (val : A) :
    updateReg eqReg regs r val r' = regs r' :=
  match h : eqReg r' r with
  | false =>
    Eq.subst
      (motive := fun b => (match b with | true => val | false => regs r') = regs r')
      h.symm rfl
  | true => False.elim (hNe ((hEq r' r).mp h))

theorem updateRegCongr {Reg : Type u} {A : Type u} (eqReg : Reg → Reg → Bool)
    {regs₁ regs₂ : Reg → A} (hRegs : ∀ r', regs₁ r' = regs₂ r')
    (r : Reg) {v₁ v₂ : A} (hv : v₁ = v₂) :
    ∀ r' : Reg, updateReg eqReg regs₁ r v₁ r' = updateReg eqReg regs₂ r v₂ r' :=
  fun r' =>
    Bool.casesOn
      (motive := fun b =>
        (match b with | true => v₁ | false => regs₁ r') =
        (match b with | true => v₂ | false => regs₂ r'))
      (eqReg r' r)
      (hRegs r')
      hv

theorem updateRegMap {Reg : Type u} {A B : Type u} (eqReg : Reg → Reg → Bool)
    (f : A → B) (regs : Reg → A) (r : Reg) (val : A) :
    ∀ r' : Reg, f (updateReg eqReg regs r val r') = updateReg eqReg (fun k => f (regs k)) r (f val) r' :=
  fun r' =>
    Bool.casesOn
      (motive := fun b =>
        f (match b with | true => val | false => regs r') =
        (match b with | true => f val | false => f (regs r')))
      (eqReg r' r)
      rfl
      rfl

/-! ## §1. Finite-Control Minsky Counter Machine (`FinCounterMachine`) -/

/-- Constructive finite enumeration cover (zero `List`, zero `Nat`, zero `Fin`). -/
inductive FinCover (α : Type u) : Type u where
  | nil : FinCover α
  | cons : α → FinCover α → FinCover α

/-- Membership witness inside a `FinCover`. -/
inductive MemFin {α : Type u} : α → FinCover α → Prop where
  | here {x : α} {xs : FinCover α} : MemFin x (.cons x xs)
  | there {x y : α} {xs : FinCover α} : MemFin x xs → MemFin x (.cons y xs)

/-- Map a function across a `FinCover`. -/
def finCoverMap {α β : Type u} (f : α → β) : FinCover α → FinCover β
  | .nil => .nil
  | .cons x xs => .cons (f x) (finCoverMap f xs)

theorem memFinMap {α β : Type u} (f : α → β) {x : α} {xs : FinCover α}
    (h : MemFin x xs) : MemFin (f x) (finCoverMap f xs) :=
  match h with
  | .here => .here
  | .there hRest => .there (memFinMap f hRest)

/-- Minsky counter-machine instruction set over finite `PC` and `Reg`. -/
inductive Instr (PC : Type u) (Reg : Type u) : Type u where
  | inc (r : Reg) (next : PC) : Instr PC Reg
  | decOrZero (r : Reg) (nextPos nextZero : PC) : Instr PC Reg
  | halt : Instr PC Reg

/-- Finite-control Minsky counter machine with explicit finite covers and reflected register
equality (zero `Classical.decEq`, zero `List`/`Nat`/`Fin`). -/
structure FinCounterMachine (PC : Type u) (Reg : Type u) : Type u where
  pcEnum : FinCover PC
  pcCovers : ∀ p : PC, MemFin p pcEnum
  regEnum : FinCover Reg
  regCovers : ∀ r : Reg, MemFin r regEnum
  eqReg : Reg → Reg → Bool
  eqRegRefl : ReflectsEq eqReg
  entry : PC
  code : PC → Instr PC Reg

/-- Machine configuration: control location paired with register valuation. -/
abbrev Config (PC : Type u) (Reg : Type u) (A : Type u) : Type u :=
  PC × (Reg → A)

/-- Pointwise configuration equality (avoids `funext`). -/
def cfgEq {PC Reg A : Type u} (c₁ c₂ : Config PC Reg A) : Prop :=
  c₁.1 = c₂.1 ∧ ∀ r : Reg, c₁.2 r = c₂.2 r

theorem cfgEqRefl {PC Reg A : Type u} (c : Config PC Reg A) : cfgEq c c :=
  ⟨rfl, fun _ => rfl⟩

theorem cfgEqSymm {PC Reg A : Type u} {c₁ c₂ : Config PC Reg A} (h : cfgEq c₁ c₂) :
    cfgEq c₂ c₁ :=
  ⟨h.1.symm, fun r => (h.2 r).symm⟩

theorem cfgEqTrans {PC Reg A : Type u} {c₁ c₂ c₃ : Config PC Reg A}
    (h₁ : cfgEq c₁ c₂) (h₂ : cfgEq c₂ c₃) : cfgEq c₁ c₃ :=
  ⟨h₁.1.trans h₂.1, fun r => (h₁.2 r).trans (h₂.2 r)⟩

/-- Pointwise equality lifted to `Option (Config PC Reg A)`. -/
def optCfgEq {PC Reg A : Type u} :
    Option (Config PC Reg A) → Option (Config PC Reg A) → Prop
  | none, none => True
  | some c₁, some c₂ => cfgEq c₁ c₂
  | none, some _ => False
  | some _, none => False

private theorem optCfgEqOfEq {PC Reg A : Type u} {o₁ o₂ o₁' o₂' : Option (Config PC Reg A)}
    (h1 : o₁ = o₁') (h2 : o₂ = o₂') (h : optCfgEq o₁ o₂) : optCfgEq o₁' o₂' :=
  Eq.subst (motive := fun x => optCfgEq o₁' x) h2
    (Eq.subst (motive := fun x => optCfgEq x o₂) h1 h)

/-- Deterministic single-step semantics using only `N.step`, `N.predOpt`, and `M.eqReg`. -/
def cmStep {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) : Option (Config PC Reg A) :=
  match M.code c.1 with
  | .inc r next => some (next, updateReg M.eqReg c.2 r (N.step (c.2 r)))
  | .decOrZero r nextPos nextZero =>
    match N.predOpt (c.2 r) with
    | none => some (nextZero, c.2)
    | some p => some (nextPos, updateReg M.eqReg c.2 r p)
  | .halt => none

private theorem cmStepCongrAt {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (i : Instr PC Reg)
    {regs₁ regs₂ : Reg → A} (hR : ∀ r : Reg, regs₁ r = regs₂ r) :
    optCfgEq
      (match i with
       | .inc r next => some (next, updateReg M.eqReg regs₁ r (N.step (regs₁ r)))
       | .decOrZero r nextPos nextZero =>
         match N.predOpt (regs₁ r) with
         | none => some (nextZero, regs₁)
         | some p => some (nextPos, updateReg M.eqReg regs₁ r p)
       | .halt => none)
      (match i with
       | .inc r next => some (next, updateReg M.eqReg regs₂ r (N.step (regs₂ r)))
       | .decOrZero r nextPos nextZero =>
         match N.predOpt (regs₂ r) with
         | none => some (nextZero, regs₂)
         | some p => some (nextPos, updateReg M.eqReg regs₂ r p)
       | .halt => none) :=
  match i with
  | .halt => trivial
  | .inc r _ => ⟨rfl, updateRegCongr M.eqReg hR r (congrArg N.step (hR r))⟩
  | .decOrZero r nextPos nextZero =>
    have hP : N.predOpt (regs₁ r) = N.predOpt (regs₂ r) := congrArg N.predOpt (hR r)
    let f (o : Option A) (regs : Reg → A) : Option (Config PC Reg A) :=
      match o with
      | none => some (nextZero, regs)
      | some p => some (nextPos, updateReg M.eqReg regs r p)
    have h1 : ∀ (o₁ o₂ : Option A), o₁ = o₂ → optCfgEq (f o₁ regs₁) (f o₂ regs₂) :=
      fun o₁ _ hEq =>
        Eq.subst (motive := fun o => optCfgEq (f o₁ regs₁) (f o regs₂)) hEq
          (match o₁ with
           | none => ⟨rfl, hR⟩
           | some _ => ⟨rfl, updateRegCongr M.eqReg hR r rfl⟩)
    h1 (N.predOpt (regs₁ r)) (N.predOpt (regs₂ r)) hP

theorem cmStepCongr {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {c₁ c₂ : Config PC Reg A} (h : cfgEq c₁ c₂) :
    optCfgEq (cmStep N M c₁) (cmStep N M c₂) := by
  have hCode : M.code c₁.1 = M.code c₂.1 := congrArg M.code h.1
  unfold cmStep
  exact Eq.subst
    (motive := fun i =>
      optCfgEq
        (match M.code c₁.1 with
         | .inc r next => some (next, updateReg M.eqReg c₁.2 r (N.step (c₁.2 r)))
         | .decOrZero r nextPos nextZero =>
           match N.predOpt (c₁.2 r) with
           | none => some (nextZero, c₁.2)
           | some p => some (nextPos, updateReg M.eqReg c₁.2 r p)
         | .halt => none)
        (match i with
         | .inc r next => some (next, updateReg M.eqReg c₂.2 r (N.step (c₂.2 r)))
         | .decOrZero r nextPos nextZero =>
           match N.predOpt (c₂.2 r) with
           | none => some (nextZero, c₂.2)
           | some p => some (nextPos, updateReg M.eqReg c₂.2 r p)
         | .halt => none))
    hCode
    (cmStepCongrAt N M (M.code c₁.1) h.2)

/-- `Prop`-level halting predicate (avoids `.injEq` / `propext`). -/
def isHalted {PC Reg A : Type u} (M : FinCounterMachine PC Reg) (c : Config PC Reg A) : Prop :=
  match M.code c.1 with
  | .halt => True
  | .inc _ _ => False
  | .decOrZero _ _ _ => False

/-- Computable boolean halting test. -/
def isHaltedB {PC Reg A : Type u} (M : FinCounterMachine PC Reg) (c : Config PC Reg A) : Bool :=
  match M.code c.1 with
  | .halt => true
  | .inc _ _ => false
  | .decOrZero _ _ _ => false

theorem isHaltedBTrueIff {PC Reg A : Type u} (M : FinCounterMachine PC Reg)
    (c : Config PC Reg A) : isHaltedB M c = true ↔ isHalted M c :=
  match h : M.code c.1 with
  | .halt =>
    have hb : isHaltedB M c = true :=
      congrArg (fun i => match i with | .halt => true | .inc _ _ => false | .decOrZero _ _ _ => false) h
    have hp : isHalted M c :=
      Eq.subst (motive := fun i => match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False) h.symm trivial
    ⟨fun _ => hp, fun _ => hb⟩
  | .inc _ _ =>
    have hb : isHaltedB M c = false :=
      congrArg (fun i => match i with | .halt => true | .inc _ _ => false | .decOrZero _ _ _ => false) h
    have hp : ¬ isHalted M c :=
      Eq.subst (motive := fun i => ¬ (match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False))
        h.symm (fun x => x)
    ⟨fun ht => False.elim (falseNeTrue (hb.symm.trans ht)), fun hh => False.elim (hp hh)⟩
  | .decOrZero _ _ _ =>
    have hb : isHaltedB M c = false :=
      congrArg (fun i => match i with | .halt => true | .inc _ _ => false | .decOrZero _ _ _ => false) h
    have hp : ¬ isHalted M c :=
      Eq.subst (motive := fun i => ¬ (match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False))
        h.symm (fun x => x)
    ⟨fun ht => False.elim (falseNeTrue (hb.symm.trans ht)), fun hh => False.elim (hp hh)⟩

theorem isHaltedIffCodeEqHalt {PC Reg A : Type u} (M : FinCounterMachine PC Reg)
    (c : Config PC Reg A) : isHalted M c ↔ M.code c.1 = .halt :=
  match h : M.code c.1 with
  | .halt =>
    ⟨fun _ => rfl,
     fun _ => Eq.subst (motive := fun i => match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False) h.symm trivial⟩
  | .inc _ _ =>
    ⟨fun hh => False.elim (Eq.subst (motive := fun i => match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False) h hh),
     fun hc =>
       let isHalt : Instr PC Reg → Prop | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False
       False.elim (Eq.subst (motive := isHalt) hc.symm trivial)⟩
  | .decOrZero _ _ _ =>
    ⟨fun hh => False.elim (Eq.subst (motive := fun i => match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False) h hh),
     fun hc =>
       let isHalt : Instr PC Reg → Prop | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False
       False.elim (Eq.subst (motive := isHalt) hc.symm trivial)⟩

theorem isHaltedIffCmStepNone {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) :
    isHalted M c ↔ cmStep N M c = none :=
  let stepOf (i : Instr PC Reg) : Option (Config PC Reg A) :=
    match i with
    | .inc r next => some (next, updateReg M.eqReg c.2 r (N.step (c.2 r)))
    | .decOrZero r nextPos nextZero =>
      match N.predOpt (c.2 r) with
      | none => some (nextZero, c.2)
      | some p => some (nextPos, updateReg M.eqReg c.2 r p)
    | .halt => none
  match h : M.code c.1 with
  | .halt =>
    ⟨fun _ => congrArg stepOf h,
     fun _ => (isHaltedIffCodeEqHalt M c).mpr h⟩
  | .inc _ _ =>
    ⟨fun hh => False.elim (Eq.subst (motive := fun i => match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False) h hh),
     fun hNone => False.elim (isNoneFalseOfEqSome (congrArg stepOf h) hNone)⟩
  | .decOrZero r np nz =>
    ⟨fun hh => False.elim (Eq.subst (motive := fun i => match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False) h hh),
     fun hNone =>
       match hp : N.predOpt (c.2 r) with
       | none =>
         False.elim (isNoneFalseOfEqSome ((congrArg stepOf h).trans
           (congrArg (fun o => match o with | none => some (nz, c.2) | some p => some (np, updateReg M.eqReg c.2 r p)) hp)) hNone)
       | some _ =>
         False.elim (isNoneFalseOfEqSome ((congrArg stepOf h).trans
           (congrArg (fun o => match o with | none => some (nz, c.2) | some q => some (np, updateReg M.eqReg c.2 r q)) hp)) hNone)⟩

theorem isHaltedCfgEq {PC Reg A : Type u} (M : FinCounterMachine PC Reg)
    {c₁ c₂ : Config PC Reg A} (h : cfgEq c₁ c₂) : isHalted M c₁ ↔ isHalted M c₂ :=
  ⟨fun h1 => (isHaltedIffCodeEqHalt M c₂).mpr ((congrArg M.code h.1.symm).trans ((isHaltedIffCodeEqHalt M c₁).mp h1)),
   fun h2 => (isHaltedIffCodeEqHalt M c₁).mpr ((congrArg M.code h.1).trans ((isHaltedIffCodeEqHalt M c₂).mp h2))⟩

/-- Step function that stays put once halted. -/
def stepOrStay {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) : Config PC Reg A :=
  match cmStep N M c with
  | none => c
  | some c' => c'

theorem stepOrStayCongr {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {c₁ c₂ : Config PC Reg A} (h : cfgEq c₁ c₂) :
    cfgEq (stepOrStay N M c₁) (stepOrStay N M c₂) :=
  have hStep : optCfgEq (cmStep N M c₁) (cmStep N M c₂) := cmStepCongr N M h
  match h1 : cmStep N M c₁, h2 : cmStep N M c₂ with
  | none, none =>
    have hs1 : stepOrStay N M c₁ = c₁ := congrArg (fun o => match o with | none => c₁ | some x => x) h1
    have hs2 : stepOrStay N M c₂ = c₂ := congrArg (fun o => match o with | none => c₂ | some x => x) h2
    Eq.subst (motive := fun w => cfgEq w (stepOrStay N M c₂)) hs1.symm
      (Eq.subst (motive := fun w => cfgEq c₁ w) hs2.symm h)
  | none, some _ => False.elim (optCfgEqOfEq h1 h2 hStep)
  | some _, none => False.elim (optCfgEqOfEq h1 h2 hStep)
  | some d₁, some d₂ =>
    have hd : cfgEq d₁ d₂ := optCfgEqOfEq h1 h2 hStep
    have hs1 : stepOrStay N M c₁ = d₁ := congrArg (fun o => match o with | none => c₁ | some x => x) h1
    have hs2 : stepOrStay N M c₂ = d₂ := congrArg (fun o => match o with | none => c₂ | some x => x) h2
    Eq.subst (motive := fun w => cfgEq w (stepOrStay N M c₂)) hs1.symm
      (Eq.subst (motive := fun w => cfgEq d₁ w) hs2.symm hd)

theorem stepOrStayOfNone {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {c : Config PC Reg A} (h : cmStep N M c = none) :
    stepOrStay N M c = c :=
  congrArg (fun o => match o with | none => c | some x => x) h

theorem stepOrStayOfSome {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {c c' : Config PC Reg A} (h : cmStep N M c = some c') :
    stepOrStay N M c = c' :=
  congrArg (fun o => match o with | none => c | some x => x) h

/-- Iterate `stepOrStay` for `t : A` steps using `N.fold` (stays put once halted). -/
def runStepsN {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (t : A) (c : Config PC Reg A) : Config PC Reg A :=
  N.fold c (stepOrStay N M) t

theorem runStepsNZero {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) :
    runStepsN N M N.zero c = c :=
  N.foldZero c (stepOrStay N M)

theorem runStepsNStep {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (t : A) (c : Config PC Reg A) :
    runStepsN N M (N.step t) c = stepOrStay N M (runStepsN N M t c) :=
  N.foldStep c (stepOrStay N M) t

theorem runStepsNStepLeft {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) :
    ∀ (t : A) (c : Config PC Reg A),
      runStepsN N M (N.step t) c = runStepsN N M t (stepOrStay N M c) :=
  N.induct
    (fun t => ∀ c : Config PC Reg A,
      runStepsN N M (N.step t) c = runStepsN N M t (stepOrStay N M c))
    (fun c =>
      (runStepsNStep N M N.zero c).trans
        ((congrArg (stepOrStay N M) (runStepsNZero N M c)).trans
          (runStepsNZero N M (stepOrStay N M c)).symm))
    (fun t ih c =>
      (runStepsNStep N M (N.step t) c).trans
        ((congrArg (stepOrStay N M) (ih c)).trans
          (runStepsNStep N M t (stepOrStay N M c)).symm))

theorem runStepsNAdd {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (a : A) :
    ∀ (b : A) (c : Config PC Reg A),
      runStepsN N M (N.add a b) c = runStepsN N M b (runStepsN N M a c) :=
  N.induct
    (fun b => ∀ c : Config PC Reg A,
      runStepsN N M (N.add a b) c = runStepsN N M b (runStepsN N M a c))
    (fun c =>
      (congrArg (fun k => runStepsN N M k c) (N.addZeroRight a)).trans
        (runStepsNZero N M (runStepsN N M a c)).symm)
    (fun b ih c =>
      (congrArg (fun k => runStepsN N M k c) (N.addStepRight a b)).trans
        ((runStepsNStep N M (N.add a b) c).trans
          ((congrArg (stepOrStay N M) (ih c)).trans
            (runStepsNStep N M b (runStepsN N M a c)).symm)))

theorem runStepsNCongr {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) :
    ∀ (t : A) {c₁ c₂ : Config PC Reg A}, cfgEq c₁ c₂ →
      cfgEq (runStepsN N M t c₁) (runStepsN N M t c₂) :=
  N.induct
    (fun t => ∀ {c₁ c₂ : Config PC Reg A}, cfgEq c₁ c₂ →
      cfgEq (runStepsN N M t c₁) (runStepsN N M t c₂))
    (fun h =>
      Eq.subst (motive := fun w => cfgEq w (runStepsN N M N.zero _)) (runStepsNZero N M _).symm
        (Eq.subst (motive := fun w => cfgEq _ w) (runStepsNZero N M _).symm h))
    (fun t ih c₁ c₂ h =>
      Eq.subst (motive := fun w => cfgEq w (runStepsN N M (N.step t) c₂)) (runStepsNStep N M t c₁).symm
        (Eq.subst (motive := fun w => cfgEq (stepOrStay N M (runStepsN N M t c₁)) w)
          (runStepsNStep N M t c₂).symm (stepOrStayCongr N M (ih h))))

theorem runStepsNHaltedStay {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {c : Config PC Reg A} (hHalt : isHalted M c) :
    ∀ t : A, runStepsN N M t c = c :=
  have hNone : cmStep N M c = none := (isHaltedIffCmStepNone N M c).mp hHalt
  N.induct (fun t => runStepsN N M t c = c)
    (runStepsNZero N M c)
    (fun t ih =>
      (runStepsNStep N M t c).trans
        ((congrArg (stepOrStay N M) ih).trans (stepOrStayOfNone N M hNone)))

theorem runStepsNMonoHalted {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {t k : A} {c : Config PC Reg A}
    (hHalt : isHalted M (runStepsN N M t c)) (hLe : N.le t k) :
    runStepsN N M k c = runStepsN N M t c :=
  match hLe with
  | ⟨extra, hEq⟩ =>
    (congrArg (fun w => runStepsN N M w c) hEq.symm).trans
      ((runStepsNAdd N M t extra c).trans (runStepsNHaltedStay N M hHalt extra))

theorem runStepsNHaltedUnique {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {t₁ t₂ : A} {c : Config PC Reg A}
    (h1 : isHalted M (runStepsN N M t₁ c)) (h2 : isHalted M (runStepsN N M t₂ c)) :
    runStepsN N M t₁ c = runStepsN N M t₂ c :=
  match leTotal N t₁ t₂ with
  | .inl hLe => (runStepsNMonoHalted N M h1 hLe).symm
  | .inr hLe => runStepsNMonoHalted N M h2 hLe

/-- Relational single-action process induced by `cmStep`. -/
def cmProcess {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) : Process (Config PC Reg A) Unit :=
  ⟨fun c _ c' => cmStep N M c = some c'⟩

private theorem actRelUnitIffStepRelCM {S : Type u} (P : Process S Unit) (s t : S) :
    actRel P () s t ↔ stepRel P s t :=
  ⟨fun h => ⟨(), h⟩, fun ⟨⟨⟩, h⟩ => h⟩

/-- Halting predicate defined as least-fixed-point reachability of a halted control location. -/
def Halts {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) : Prop :=
  ReachTarget (stepRel (cmProcess N M)) (isHalted M) c

/-- Non-halting predicate defined coinductively as never reaching a halted control location. -/
def NeverHalts {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) : Prop :=
  Gfp (fun X u => ¬ isHalted M u ∧ Box (stepRel (cmProcess N M)) X u) c

/-- Atomic predicates for the μ/ν halting formulas. -/
inductive CMAtom : Type where
  | atHalt
  | atNotHalt

/-- Single recursion variable for the μ/ν halting formulas. -/
inductive CMVar : Type where
  | varX

def cmEqVar : CMVar → CMVar → Bool
  | .varX, .varX => true

theorem cmEqVarReflects : ReflectsEq cmEqVar :=
  fun x y =>
    match x, y with
    | .varX, .varX => ⟨fun _ => rfl, fun _ => rfl⟩

def cmAtomVal {PC Reg A : Type u} (M : FinCounterMachine PC Reg) :
    CMAtom → Config PC Reg A → Prop
  | .atHalt, c => isHalted M c
  | .atNotHalt, c => ¬ isHalted M c

/-- Halting μ-formula: `μX. atHalt ∨ ⟨⟩ X`. -/
def cmHaltsFormula : MuFormula Unit CMAtom CMVar :=
  .lfp .varX (.disj (.atom .atHalt) (.diamond () (.var .varX)))

/-- Non-halting ν-formula: `νX. ¬atHalt ∧ [] X`. -/
def cmNeverHaltsFormula : MuFormula Unit CMAtom CMVar :=
  .gfp .varX (.conj (.atom .atNotHalt) (.box () (.var .varX)))

/-- **Exact μ-calculus characterization of halting (`cmHaltsIffMuFormula`).** -/
theorem cmHaltsIffMuFormula {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (env : Env (Config PC Reg A) CMVar)
    (c : Config PC Reg A) :
    Halts N M c ↔ evalMu (cmProcess N M) (cmAtomVal M) cmEqVar env cmHaltsFormula c :=
  (⟨fun h => by
      induction h with
      | here hH => exact .here hH
      | step hS _ ih => exact .step ((actRelUnitIffStepRelCM (cmProcess N M) _ _).mpr hS) ih,
    fun h => by
      induction h with
      | here hH => exact .here hH
      | step hS _ ih => exact .step ((actRelUnitIffStepRelCM (cmProcess N M) _ _).mp hS) ih⟩ :
    Halts N M c ↔ ReachTarget (actRel (cmProcess N M) ()) (cmAtomVal M .atHalt) c).trans
    (muReachTargetEqEventually (cmProcess N M) (cmAtomVal M) cmEqVar cmEqVarReflects
      env .varX .atHalt () c).symm

/-- **Exact ν-calculus characterization of non-halting (`cmNeverHaltsIffNuFormula`).** -/
theorem cmNeverHaltsIffNuFormula {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (env : Env (Config PC Reg A) CMVar)
    (c : Config PC Reg A) :
    NeverHalts N M c ↔ evalMu (cmProcess N M) (cmAtomVal M) cmEqVar env cmNeverHaltsFormula c :=
  have hOp : ∀ X u,
      (¬ isHalted M u ∧ Box (stepRel (cmProcess N M)) X u) ↔
        evalMu (cmProcess N M) (cmAtomVal M) cmEqVar (updateEnv cmEqVar env .varX X)
          (.conj (.atom .atNotHalt) (.box () (.var .varX))) u :=
    fun X u =>
      ⟨fun ⟨hNot, hBox⟩ =>
         ⟨hNot, fun y hStep =>
           (lookupUpdateSelf cmEqVarReflects env .varX X y).mpr
             (hBox y ((actRelUnitIffStepRelCM (cmProcess N M) u y).mp hStep))⟩,
       fun ⟨hNot, hBox⟩ =>
         ⟨hNot, fun y hStep =>
           (lookupUpdateSelf cmEqVarReflects env .varX X y).mp
             (hBox y ((actRelUnitIffStepRelCM (cmProcess N M) u y).mpr hStep))⟩⟩
  ⟨fun h =>
     gfpMono
       (F := fun X u => ¬ isHalted M u ∧ Box (stepRel (cmProcess N M)) X u)
       (G := fun X u => evalMu (cmProcess N M) (cmAtomVal M) cmEqVar (updateEnv cmEqVar env .varX X)
         (.conj (.atom .atNotHalt) (.box () (.var .varX))) u)
       (fun X u hu => (hOp X u).mp hu) c h,
   fun h =>
     gfpMono
       (F := fun X u => evalMu (cmProcess N M) (cmAtomVal M) cmEqVar (updateEnv cmEqVar env .varX X)
         (.conj (.atom .atNotHalt) (.box () (.var .varX))) u)
       (G := fun X u => ¬ isHalted M u ∧ Box (stepRel (cmProcess N M)) X u)
       (fun X u hu => (hOp X u).mpr hu) c h⟩

/-- **Constructive μ/ν halting duality (`cmNotHaltsIffNeverHalts`), instantiating
`ModalFixpoint.notMuReachIffNuAvoid` (zero LEM).** -/
theorem cmNotHaltsIffNeverHalts {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) :
    ¬ Halts N M c ↔ NeverHalts N M c :=
  let env : Env (Config PC Reg A) CMVar := fun _ _ => False
  have hDuality :=
    notMuReachIffNuAvoid (cmProcess N M) (cmAtomVal M) cmEqVar cmEqVarReflects
      env .varX .atHalt .atNotHalt () (fun _ => Iff.rfl) c
  ⟨fun hNot =>
     (cmNeverHaltsIffNuFormula N M env c).mpr
       (hDuality.mp (fun hMu => hNot ((cmHaltsIffMuFormula N M env c).mpr hMu))),
   fun hNever hHalts =>
     (hDuality.mpr ((cmNeverHaltsIffNuFormula N M env c).mp hNever))
       ((cmHaltsIffMuFormula N M env c).mp hHalts)⟩

/-- Helper: `Halts` respects pointwise configuration equality `cfgEq`. -/
theorem haltsOfCfgEq {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {c₁ c₂ : Config PC Reg A}
    (hEq : cfgEq c₁ c₂) (hH : Halts N M c₁) : Halts N M c₂ :=
  let go : ∀ x : Config PC Reg A, Halts N M x →
      ∀ y : Config PC Reg A, cfgEq x y → Halts N M y :=
    fun x hx => by
      induction hx with
      | here hHalt =>
        intro y hy
        exact .here ((isHaltedCfgEq M hy).mp hHalt)
      | step hStep _ ih =>
        intro y hy
        match hStep with
        | ⟨_, hS⟩ =>
          have hOpt := cmStepCongr N M hy
          match hSy : cmStep N M y with
          | none => exact False.elim (optCfgEqOfEq hS hSy hOpt)
          | some y' => exact .step ⟨(), hSy⟩ (ih y' (optCfgEqOfEq hS hSy hOpt))
  go c₁ hH c₂ hEq

theorem haltsIffCfgEq {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) {c₁ c₂ : Config PC Reg A} (hEq : cfgEq c₁ c₂) :
    Halts N M c₁ ↔ Halts N M c₂ :=
  ⟨haltsOfCfgEq N M hEq, haltsOfCfgEq N M (cfgEqSymm hEq)⟩

/-- **Exact step-count characterization of halting (`cmHaltsIffExistsStep`).** -/
theorem cmHaltsIffExistsStep {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) :
    Halts N M c ↔ ∃ t : A, isHalted M (runStepsN N M t c) :=
  ⟨fun h => by
     induction h with
     | here hH => exact ⟨N.zero, Eq.subst (motive := isHalted M) (runStepsNZero N M _).symm hH⟩
     | step hS _ ih =>
       match hS, ih with
       | ⟨_, hStep⟩, ⟨t', ht'⟩ =>
         exact ⟨N.step t',
           Eq.subst (motive := isHalted M)
             ((runStepsNStepLeft N M t' _).trans
               (congrArg (runStepsN N M t') (stepOrStayOfSome N M hStep))).symm ht'⟩,
   fun ⟨t, ht⟩ =>
     (N.induct (fun k => ∀ x : Config PC Reg A, isHalted M (runStepsN N M k x) → Halts N M x)
       (fun x hx => .here (Eq.subst (motive := isHalted M) (runStepsNZero N M x) hx))
       (fun k ih x hx =>
         match hStep : cmStep N M x with
         | none => .here ((isHaltedIffCmStepNone N M x).mpr hStep)
         | some x' =>
           have hx' : isHalted M (runStepsN N M k x') :=
             Eq.subst (motive := isHalted M)
               ((runStepsNStepLeft N M k x).trans
                 (congrArg (runStepsN N M k) (stepOrStayOfSome N M hStep))) hx
           .step ⟨PUnit.unit, hStep⟩ (ih x' hx'))
       t) c ht⟩

/-- Forward step preservation: halting after `t` steps implies halting from `c`. -/
theorem haltsOfHaltsAfter {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (t : A) (c : Config PC Reg A)
    (h : Halts N M (runStepsN N M t c)) : Halts N M c :=
  match (cmHaltsIffExistsStep N M (runStepsN N M t c)).mp h with
  | ⟨t', ht'⟩ =>
    (cmHaltsIffExistsStep N M c).mpr
      ⟨N.add t t',
       Eq.subst (motive := isHalted M) (runStepsNAdd N M t t' c).symm ht'⟩

/-- Forward non-halting preservation: non-halting at `c` implies non-halting after `t` steps. -/
theorem neverHaltsAfter {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (t : A) (c : Config PC Reg A)
    (h : NeverHalts N M c) : NeverHalts N M (runStepsN N M t c) :=
  (cmNotHaltsIffNeverHalts N M (runStepsN N M t c)).mp
    (fun hH => (cmNotHaltsIffNeverHalts N M c).mpr h (haltsOfHaltsAfter N M t c hH))

/-- Helper: reaching `d` via `runStepsN` transfers `NeverHalts` backwards to `c`. -/
theorem neverHaltsOfRunTo {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (t : A) (c d : Config PC Reg A)
    (hRun : runStepsN N M t c = d) (hNever : NeverHalts N M d) : NeverHalts N M c :=
  (cmNotHaltsIffNeverHalts N M c).mp fun hH =>
    match (cmHaltsIffExistsStep N M c).mp hH with
    | ⟨k, hk⟩ =>
      match leTotal N k t with
      | .inl hLe =>
        have hEq : d = runStepsN N M k c :=
          hRun.symm.trans (runStepsNMonoHalted N M hk hLe)
        (cmNotHaltsIffNeverHalts N M d).mpr hNever
          (.here (Eq.subst (motive := isHalted M) hEq.symm hk))
      | .inr hLe =>
        match hLe with
        | ⟨extra, hAdd⟩ =>
          have hEq : runStepsN N M extra d = runStepsN N M k c :=
            (congrArg (runStepsN N M extra) hRun.symm).trans
              ((runStepsNAdd N M t extra c).symm.trans
                (congrArg (fun w => runStepsN N M w c) hAdd))
          (cmNotHaltsIffNeverHalts N M d).mpr hNever
            ((cmHaltsIffExistsStep N M d).mpr
              ⟨extra, Eq.subst (motive := isHalted M) hEq.symm hk⟩)

/-! ## §2. Direct `Stock TreeTag` Implementation Refinement -/

/-- Raw heterogeneous `Stock TreeTag` configuration for a `FinCounterMachine`. -/
abbrev StockConfig (PC Reg : Type) : Type :=
  PC × (Reg → Stock TreeTag)

/-- Pointwise canonical normalization of a `StockConfig`. -/
def normConfig {PC Reg : Type} (c : StockConfig PC Reg) : Config PC Reg CanonicalStock :=
  (c.1, fun r => normalizeStock (c.2 r))

/-- Concrete single-step semantics storing raw `Stock TreeTag` values in registers,
inserting `tagChoice pc` on `.inc` and removing via `stockPredOpt` on `.decOrZero`. -/
def smStep {PC Reg : Type} (M : FinCounterMachine PC Reg) (tagChoice : PC → TreeTag)
    (c : StockConfig PC Reg) : Option (StockConfig PC Reg) :=
  match M.code c.1 with
  | .inc r next => some (next, updateReg M.eqReg c.2 r (stockAdd (tagChoice c.1) (c.2 r)))
  | .decOrZero r nextPos nextZero =>
    match stockPredOpt (c.2 r) with
    | none => some (nextZero, c.2)
    | some p => some (nextPos, updateReg M.eqReg c.2 r p)
  | .halt => none

def smStepOrStay {PC Reg : Type} (M : FinCounterMachine PC Reg) (tagChoice : PC → TreeTag)
    (c : StockConfig PC Reg) : StockConfig PC Reg :=
  match smStep M tagChoice c with
  | none => c
  | some c' => c'

def smRunStepsN {PC Reg : Type} (M : FinCounterMachine PC Reg) (tagChoice : PC → TreeTag)
    (t : CanonicalStock) (c : StockConfig PC Reg) : StockConfig PC Reg :=
  canonicalStockInitial.fold c (smStepOrStay M tagChoice) t

def smProcess {PC Reg : Type} (M : FinCounterMachine PC Reg) (tagChoice : PC → TreeTag) :
    Process (StockConfig PC Reg) Unit :=
  ⟨fun c _ c' => smStep M tagChoice c = some c'⟩

def smIsHalted {PC Reg : Type} (M : FinCounterMachine PC Reg) (c : StockConfig PC Reg) : Prop :=
  match M.code c.1 with
  | .halt => True
  | .inc _ _ => False
  | .decOrZero _ _ _ => False

def smHalts {PC Reg : Type} (M : FinCounterMachine PC Reg) (tagChoice : PC → TreeTag)
    (c : StockConfig PC Reg) : Prop :=
  ReachTarget (stepRel (smProcess M tagChoice)) (smIsHalted M) c

private theorem canonicalInitialPredOptEq :
    ∀ n : CanonicalStock, canonicalStockInitial.predOpt n = canonicalPredOpt n :=
  canonicalStockInitial.induct
    (fun n => canonicalStockInitial.predOpt n = canonicalPredOpt n)
    canonicalStockInitial.predOptZero
    (fun p _ => canonicalStockInitial.predOptStep p)

private theorem stockPredOptMapNormalize :
    ∀ x : Stock TreeTag,
      (stockPredOpt x).map normalizeStock = canonicalStockInitial.predOpt (normalizeStock x)
  | .empty =>
    (congrArg canonicalPredOpt normalizeStockEmpty.symm).trans
      (canonicalInitialPredOptEq (normalizeStock .empty)).symm
  | .node l a r =>
    (congrArg canonicalPredOpt (normalizeStockNode l a r).symm).trans
      (canonicalInitialPredOptEq (normalizeStock (.node l a r))).symm

private theorem smStepOrStayOfSome {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) {c c' : StockConfig PC Reg}
    (h : smStep M tagChoice c = some c') : smStepOrStay M tagChoice c = c' :=
  congrArg (fun o => match o with | none => c | some x => x) h

private theorem smRunStepsNZero {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) (c : StockConfig PC Reg) :
    smRunStepsN M tagChoice canonicalStockInitial.zero c = c :=
  canonicalStockInitial.foldZero c (smStepOrStay M tagChoice)

private theorem smRunStepsNStep {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) (t : CanonicalStock) (c : StockConfig PC Reg) :
    smRunStepsN M tagChoice (canonicalStockInitial.step t) c =
      smStepOrStay M tagChoice (smRunStepsN M tagChoice t c) :=
  canonicalStockInitial.foldStep c (smStepOrStay M tagChoice) t

private theorem smRunStepsNStepLeft {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) :
    ∀ (t : CanonicalStock) (c : StockConfig PC Reg),
      smRunStepsN M tagChoice (canonicalStockInitial.step t) c =
        smRunStepsN M tagChoice t (smStepOrStay M tagChoice c) :=
  canonicalStockInitial.induct
    (fun t => ∀ c : StockConfig PC Reg,
      smRunStepsN M tagChoice (canonicalStockInitial.step t) c =
        smRunStepsN M tagChoice t (smStepOrStay M tagChoice c))
    (fun c =>
      (smRunStepsNStep M tagChoice canonicalStockInitial.zero c).trans
        ((congrArg (smStepOrStay M tagChoice) (smRunStepsNZero M tagChoice c)).trans
          (smRunStepsNZero M tagChoice (smStepOrStay M tagChoice c)).symm))
    (fun t ih c =>
      (smRunStepsNStep M tagChoice (canonicalStockInitial.step t) c).trans
        ((congrArg (smStepOrStay M tagChoice) (ih c)).trans
          (smRunStepsNStep M tagChoice t (smStepOrStay M tagChoice c)).symm))

private theorem smHaltsIffExistsStep {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) (c : StockConfig PC Reg) :
    smHalts M tagChoice c ↔ ∃ t : CanonicalStock, smIsHalted M (smRunStepsN M tagChoice t c) :=
  ⟨fun h => by
     induction h with
     | here hH =>
       exact ⟨canonicalStockInitial.zero,
         Eq.subst (motive := smIsHalted M) (smRunStepsNZero M tagChoice _).symm hH⟩
     | step hS _ ih =>
       match hS, ih with
       | ⟨_, hStep⟩, ⟨t', ht'⟩ =>
         exact ⟨canonicalStockInitial.step t',
           Eq.subst (motive := smIsHalted M)
             ((smRunStepsNStepLeft M tagChoice t' _).trans
               (congrArg (smRunStepsN M tagChoice t') (smStepOrStayOfSome M tagChoice hStep))).symm ht'⟩,
   fun ⟨t, ht⟩ =>
     (canonicalStockInitial.induct
       (fun k => ∀ x : StockConfig PC Reg, smIsHalted M (smRunStepsN M tagChoice k x) → smHalts M tagChoice x)
       (fun x hx => .here (Eq.subst (motive := smIsHalted M) (smRunStepsNZero M tagChoice x) hx))
       (fun k ih x hx =>
         match hStep : smStep M tagChoice x with
         | none =>
           have hHalt : smIsHalted M x :=
             match hCode : M.code x.1 with
             | .halt =>
               Eq.subst (motive := fun i => match i with | .halt => True | .inc _ _ => False | .decOrZero _ _ _ => False)
                 hCode.symm trivial
             | .inc r next =>
               False.elim (isNoneFalseOfEqSome
                 (congrArg (fun i =>
                   match i with
                   | .inc r next => some (next, updateReg M.eqReg x.2 r (stockAdd (tagChoice x.1) (x.2 r)))
                   | .decOrZero r np nz =>
                     match stockPredOpt (x.2 r) with
                     | none => some (nz, x.2)
                     | some p => some (np, updateReg M.eqReg x.2 r p)
                   | .halt => none) hCode) hStep)
             | .decOrZero r np nz =>
               match hp : stockPredOpt (x.2 r) with
               | none =>
                 False.elim (isNoneFalseOfEqSome
                   ((congrArg (fun i =>
                     match i with
                     | .inc r next => some (next, updateReg M.eqReg x.2 r (stockAdd (tagChoice x.1) (x.2 r)))
                     | .decOrZero r np nz =>
                       match stockPredOpt (x.2 r) with
                       | none => some (nz, x.2)
                       | some p => some (np, updateReg M.eqReg x.2 r p)
                     | .halt => none) hCode).trans
                    (congrArg (fun o => match o with | none => some (nz, x.2) | some p => some (np, updateReg M.eqReg x.2 r p)) hp))
                   hStep)
               | some p =>
                 False.elim (isNoneFalseOfEqSome
                   ((congrArg (fun i =>
                     match i with
                     | .inc r next => some (next, updateReg M.eqReg x.2 r (stockAdd (tagChoice x.1) (x.2 r)))
                     | .decOrZero r np nz =>
                       match stockPredOpt (x.2 r) with
                       | none => some (nz, x.2)
                       | some p => some (np, updateReg M.eqReg x.2 r p)
                     | .halt => none) hCode).trans
                    (congrArg (fun o => match o with | none => some (nz, x.2) | some q => some (np, updateReg M.eqReg x.2 r q)) hp))
                   hStep)
           .here hHalt
         | some x' =>
           have hx' : smIsHalted M (smRunStepsN M tagChoice k x') :=
             Eq.subst (motive := smIsHalted M)
               ((smRunStepsNStepLeft M tagChoice k x).trans
                 (congrArg (smRunStepsN M tagChoice k) (smStepOrStayOfSome M tagChoice hStep))) hx
           .step ⟨PUnit.unit, hStep⟩ (ih x' hx'))
       t) c ht⟩

/-- **Refinement Law 1 (`stockMachineStepRefines`):**
One concrete `Stock TreeTag` machine step normalizes pointwise to one abstract
`canonicalStockInitial` machine step for any tag-selection policy `tagChoice`. -/
@[pillar P2 construction]
theorem stockMachineStepRefines {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) (c : StockConfig PC Reg) :
    optCfgEq
      ((smStep M tagChoice c).map normConfig)
      (cmStep canonicalStockInitial M (normConfig c)) := by
  unfold smStep cmStep
  dsimp only [normConfig]
  cases M.code c.1 with
  | halt => trivial
  | inc r next =>
    exact ⟨rfl, fun r' =>
      (updateRegMap M.eqReg normalizeStock c.2 r (stockAdd (tagChoice c.1) (c.2 r)) r').trans
        (updateRegCongr M.eqReg (fun _ => rfl) r (normalizeAdd (tagChoice c.1) (c.2 r)) r')⟩
  | decOrZero r nextPos nextZero =>
    have hPred : (stockPredOpt (c.2 r)).map normalizeStock =
        canonicalStockInitial.predOpt (normalizeStock (c.2 r)) :=
      stockPredOptMapNormalize (c.2 r)
    cases hS : stockPredOpt (c.2 r) with
    | none =>
      rw [hS] at hPred
      dsimp only [Option.map] at hPred
      dsimp only
      rw [hS, ← hPred]
      exact ⟨rfl, fun _ => rfl⟩
    | some p =>
      rw [hS] at hPred
      dsimp only [Option.map] at hPred
      dsimp only
      rw [hS, ← hPred]
      exact ⟨rfl, fun r' => updateRegMap M.eqReg normalizeStock c.2 r p r'⟩

private theorem stockMachineStepOrStayRefines {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) (c : StockConfig PC Reg) :
    cfgEq
      (normConfig (smStepOrStay M tagChoice c))
      (stepOrStay canonicalStockInitial M (normConfig c)) :=
  have hRef := stockMachineStepRefines M tagChoice c
  match hS : smStep M tagChoice c, hC : cmStep canonicalStockInitial M (normConfig c) with
  | none, none =>
    have hs : smStepOrStay M tagChoice c = c :=
      congrArg (fun o => match o with | none => c | some x => x) hS
    have hc : stepOrStay canonicalStockInitial M (normConfig c) = normConfig c :=
      stepOrStayOfNone canonicalStockInitial M hC
    Eq.subst (motive := fun w => cfgEq (normConfig w) (stepOrStay canonicalStockInitial M (normConfig c))) hs.symm
      (Eq.subst (motive := fun w => cfgEq (normConfig c) w) hc.symm (cfgEqRefl (normConfig c)))
  | none, some _ => False.elim (optCfgEqOfEq (congrArg (Option.map normConfig) hS) hC hRef)
  | some _, none => False.elim (optCfgEqOfEq (congrArg (Option.map normConfig) hS) hC hRef)
  | some dS, some dC =>
    have hd : cfgEq (normConfig dS) dC :=
      optCfgEqOfEq (congrArg (Option.map normConfig) hS) hC hRef
    have hs : smStepOrStay M tagChoice c = dS :=
      smStepOrStayOfSome M tagChoice hS
    have hc : stepOrStay canonicalStockInitial M (normConfig c) = dC :=
      stepOrStayOfSome canonicalStockInitial M hC
    Eq.subst (motive := fun w => cfgEq (normConfig w) (stepOrStay canonicalStockInitial M (normConfig c))) hs.symm
      (Eq.subst (motive := fun w => cfgEq (normConfig dS) w) hc.symm hd)

/-- **Refinement Law 2 (`stockMachineRunRefines`):**
For every step count `t : CanonicalStock`, running the concrete `Stock TreeTag` machine and
normalizing agrees pointwise with running the abstract `canonicalStockInitial` machine. -/
theorem stockMachineRunRefines {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) :
    ∀ (t : CanonicalStock) (c : StockConfig PC Reg),
      cfgEq
        (normConfig (smRunStepsN M tagChoice t c))
        (runStepsN canonicalStockInitial M t (normConfig c)) :=
  canonicalStockInitial.induct
    (fun t => ∀ c : StockConfig PC Reg,
      cfgEq
        (normConfig (smRunStepsN M tagChoice t c))
        (runStepsN canonicalStockInitial M t (normConfig c)))
    (fun c =>
      Eq.subst
        (motive := fun w => cfgEq (normConfig w) (runStepsN canonicalStockInitial M canonicalStockInitial.zero (normConfig c)))
        (smRunStepsNZero M tagChoice c).symm
        (Eq.subst (motive := fun w => cfgEq (normConfig c) w)
          (runStepsNZero canonicalStockInitial M (normConfig c)).symm
          (cfgEqRefl (normConfig c))))
    (fun t ih c =>
      have hStep := stockMachineStepOrStayRefines M tagChoice (smRunStepsN M tagChoice t c)
      have hCongr := stepOrStayCongr canonicalStockInitial M (ih c)
      Eq.subst
        (motive := fun w => cfgEq (normConfig w) (runStepsN canonicalStockInitial M (canonicalStockInitial.step t) (normConfig c)))
        (smRunStepsNStep M tagChoice t c).symm
        (Eq.subst
          (motive := fun w => cfgEq (normConfig (smStepOrStay M tagChoice (smRunStepsN M tagChoice t c))) w)
          (runStepsNStep canonicalStockInitial M t (normConfig c)).symm
          (cfgEqTrans hStep hCongr)))

/-- **Refinement Law 3 (`stockMachineHaltsIff`):**
The concrete `Stock TreeTag` machine halts iff its normalized `CanonicalStock` execution halts. -/
theorem stockMachineHaltsIff {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice : PC → TreeTag) (c : StockConfig PC Reg) :
    smHalts M tagChoice c ↔ Halts canonicalStockInitial M (normConfig c) :=
  (smHaltsIffExistsStep M tagChoice c).trans
    ((⟨fun ⟨t, ht⟩ =>
        ⟨t, (isHaltedCfgEq M (stockMachineRunRefines M tagChoice t c)).mp ht⟩,
       fun ⟨t, ht⟩ =>
        ⟨t, (isHaltedCfgEq M (stockMachineRunRefines M tagChoice t c)).mpr ht⟩⟩ :
      (∃ t, smIsHalted M (smRunStepsN M tagChoice t c)) ↔
      (∃ t, isHalted M (runStepsN canonicalStockInitial M t (normConfig c)))).trans
     (cmHaltsIffExistsStep canonicalStockInitial M (normConfig c)).symm)

/-- **Refinement Law 4 (`stockMachineTagIndep`):**
Varying `tagChoice : PC → TreeTag` on `.inc` leaves the normalized `CanonicalStock` execution
and halting behavior invariant. -/
theorem stockMachineTagIndep {PC Reg : Type} (M : FinCounterMachine PC Reg)
    (tagChoice₁ tagChoice₂ : PC → TreeTag) (c : StockConfig PC Reg) :
    (∀ t : CanonicalStock,
      cfgEq (normConfig (smRunStepsN M tagChoice₁ t c))
            (normConfig (smRunStepsN M tagChoice₂ t c))) ∧
    (smHalts M tagChoice₁ c ↔ smHalts M tagChoice₂ c) :=
  ⟨fun t =>
     cfgEqTrans
       (stockMachineRunRefines M tagChoice₁ t c)
       (cfgEqSymm (stockMachineRunRefines M tagChoice₂ t c)),
   (stockMachineHaltsIff M tagChoice₁ c).trans
     (stockMachineHaltsIff M tagChoice₂ c).symm⟩

/-! ## §3. Concrete Verified Counter-Machine Programs -/

/-- Two-register bank shared by the concrete programs. -/
inductive Reg2 : Type where
  | r0
  | r1

def eqReg2 : Reg2 → Reg2 → Bool
  | .r0, .r0 => true
  | .r1, .r1 => true
  | _, _ => false

theorem eqReg2Reflects : ReflectsEq eqReg2 :=
  fun x y =>
    match x, y with
    | .r0, .r0 => ⟨fun _ => rfl, fun _ => rfl⟩
    | .r1, .r1 => ⟨fun _ => rfl, fun _ => rfl⟩
    | .r0, .r1 => ⟨fun h => False.elim (falseNeTrue h), fun h => Reg2.noConfusion h⟩
    | .r1, .r0 => ⟨fun h => False.elim (falseNeTrue h), fun h => Reg2.noConfusion h⟩

def reg2Cover : FinCover Reg2 :=
  .cons .r0 (.cons .r1 .nil)

theorem reg2Covers : ∀ r : Reg2, MemFin r reg2Cover
  | .r0 => .here
  | .r1 => .there .here

/-- Build a `Reg2` valuation from two register contents. -/
def mkReg2 {A : Type} (v0 v1 : A) : Reg2 → A
  | .r0 => v0
  | .r1 => v1

private theorem updateReg2R0 {A : Type} (v0 v1 val : A) :
    ∀ r : Reg2, updateReg eqReg2 (mkReg2 v0 v1) .r0 val r = mkReg2 val v1 r
  | .r0 => rfl
  | .r1 => rfl

private theorem updateReg2R1 {A : Type} (v0 v1 val : A) :
    ∀ r : Reg2, updateReg eqReg2 (mkReg2 v0 v1) .r1 val r = mkReg2 v0 val r
  | .r0 => rfl
  | .r1 => rfl

/-! ### Program 1: `addProgram` (`r0 := r0 + r1; r1 := 0`) -/

inductive AddPC : Type where
  | decR1
  | incR0
  | done

def addPCCover : FinCover AddPC :=
  .cons .decR1 (.cons .incR0 (.cons .done .nil))

theorem addPCCovers : ∀ p : AddPC, MemFin p addPCCover
  | .decR1 => .here
  | .incR0 => .there .here
  | .done => .there (.there .here)

def addProgram : FinCounterMachine AddPC Reg2 where
  pcEnum := addPCCover
  pcCovers := addPCCovers
  regEnum := reg2Cover
  regCovers := reg2Covers
  eqReg := eqReg2
  eqRegRefl := eqReg2Reflects
  entry := .decR1
  code
    | .decR1 => .decOrZero .r1 .incR0 .done
    | .incR0 => .inc .r0 .decR1
    | .done => .halt

/-- Verified endpoint step budget `2 * y + 1` for `addProgram` (halted states stay stationary;
does not separately assert first-halting minimality). -/
def addTime {A : Type} (N : InitialUnfolding A) (y : A) : A :=
  N.step (N.add y y)

private theorem addProgramOneRound {A : Type} (N : InitialUnfolding A) (x y : A) :
    cfgEq
      (runStepsN N addProgram (N.step (N.step N.zero)) (.decR1, mkReg2 x (N.step y)))
      (.decR1, mkReg2 (N.step x) y) :=
  have hS1 : cmStep N addProgram (.decR1, mkReg2 x (N.step y)) =
      some (.incR0, updateReg eqReg2 (mkReg2 x (N.step y)) .r1 y) :=
    congrArg (fun o =>
      match o with
      | none => some (AddPC.done, mkReg2 x (N.step y))
      | some p => some (AddPC.incR0, updateReg eqReg2 (mkReg2 x (N.step y)) .r1 p))
      (N.predOptStep y)
  have hS1Cfg : cfgEq
      (stepOrStay N addProgram (.decR1, mkReg2 x (N.step y)))
      (.incR0, mkReg2 x y) :=
    Eq.subst (motive := fun w => cfgEq w (.incR0, mkReg2 x y))
      (stepOrStayOfSome N addProgram hS1).symm
      ⟨rfl, updateReg2R1 x (N.step y) y⟩
  have hS2 : stepOrStay N addProgram (.incR0, mkReg2 x y) =
      (.decR1, updateReg eqReg2 (mkReg2 x y) .r0 (N.step x)) :=
    stepOrStayOfSome N addProgram rfl
  have hS2Cfg : cfgEq
      (stepOrStay N addProgram (.incR0, mkReg2 x y))
      (.decR1, mkReg2 (N.step x) y) :=
    Eq.subst (motive := fun w => cfgEq w (.decR1, mkReg2 (N.step x) y)) hS2.symm
      ⟨rfl, updateReg2R0 x y (N.step x)⟩
  have hUnf :
      runStepsN N addProgram (N.step (N.step N.zero)) (.decR1, mkReg2 x (N.step y)) =
      stepOrStay N addProgram (stepOrStay N addProgram (.decR1, mkReg2 x (N.step y))) :=
    (runStepsNStep N addProgram (N.step N.zero) _).trans
      (congrArg (stepOrStay N addProgram)
        ((runStepsNStep N addProgram N.zero _).trans
          (congrArg (stepOrStay N addProgram) (runStepsNZero N addProgram _))))
  Eq.subst
    (motive := fun w => cfgEq w (.decR1, mkReg2 (N.step x) y))
    hUnf.symm
    (cfgEqTrans (stepOrStayCongr N addProgram hS1Cfg) hS2Cfg)

private theorem addProgramZeroStep {A : Type} (N : InitialUnfolding A) (x : A) :
    runStepsN N addProgram (N.step N.zero) (.decR1, mkReg2 x N.zero) =
      (.done, mkReg2 x N.zero) :=
  have hS : cmStep N addProgram (.decR1, mkReg2 x N.zero) =
      some (.done, mkReg2 x N.zero) :=
    congrArg (fun o =>
      match o with
      | none => some (AddPC.done, mkReg2 x N.zero)
      | some p => some (AddPC.incR0, updateReg eqReg2 (mkReg2 x N.zero) .r1 p))
      N.predOptZero
  (runStepsNStep N addProgram N.zero _).trans
    ((congrArg (stepOrStay N addProgram) (runStepsNZero N addProgram _)).trans
      (stepOrStayOfSome N addProgram hS))

/-- **Verified Program 1 (`addProgramRunsExact`):**
Starting at `(.decR1, (x, y))`, `addProgram` reaches halted `(.done, (N.add x y, N.zero))` within
verified endpoint budget `addTime N y` (halted states stay stationary; signature does not
separately assert first-halting minimality). -/
theorem addProgramRunsExact {A : Type} (N : InitialUnfolding A) (x y : A) :
    cfgEq
      (runStepsN N addProgram (addTime N y) (.decR1, mkReg2 x y))
      (.done, mkReg2 (N.add x y) N.zero) :=
  (N.induct
    (fun y => ∀ x : A,
      cfgEq
        (runStepsN N addProgram (addTime N y) (.decR1, mkReg2 x y))
        (.done, mkReg2 (N.add x y) N.zero))
    (fun x =>
      have hTime : addTime N N.zero = N.step N.zero :=
        congrArg N.step (N.addZeroRight N.zero)
      Eq.subst (motive := fun k => cfgEq (runStepsN N addProgram k (.decR1, mkReg2 x N.zero)) (AddPC.done, mkReg2 (N.add x N.zero) N.zero))
        hTime.symm
        (Eq.subst (motive := fun w => cfgEq w (AddPC.done, mkReg2 (N.add x N.zero) N.zero))
          (addProgramZeroStep N x).symm
          (Eq.subst (motive := fun v => cfgEq (AddPC.done, mkReg2 x N.zero) (AddPC.done, mkReg2 v N.zero))
            (N.addZeroRight x).symm
            (cfgEqRefl (AddPC.done, mkReg2 x N.zero)))))
    (fun y ih x =>
      have hTime : addTime N (N.step y) = N.add (N.step (N.step N.zero)) (addTime N y) :=
        calc addTime N (N.step y)
            = N.step (N.add (N.step y) (N.step y)) := rfl
          _ = N.step (N.step (N.add y (N.step y))) := congrArg N.step (N.addStepLeft y (N.step y))
          _ = N.step (N.step (N.step (N.add y y))) := congrArg (fun w => N.step (N.step w)) (N.addStepRight y y)
          _ = N.add (N.step (N.step N.zero)) (N.step (N.add y y)) :=
              ((N.addStepLeft (N.step N.zero) _).trans
                (congrArg N.step ((N.addStepLeft N.zero _).trans
                  (congrArg N.step (N.addZeroLeft _))))).symm
      have hSplit :
          cfgEq
            (runStepsN N addProgram (addTime N (N.step y)) (.decR1, mkReg2 x (N.step y)))
            (runStepsN N addProgram (addTime N y) (.decR1, mkReg2 (N.step x) y)) :=
        Eq.subst
          (motive := fun k =>
            cfgEq (runStepsN N addProgram k (.decR1, mkReg2 x (N.step y)))
                  (runStepsN N addProgram (addTime N y) (.decR1, mkReg2 (N.step x) y)))
          hTime.symm
          (Eq.subst
            (motive := fun w =>
              cfgEq w (runStepsN N addProgram (addTime N y) (.decR1, mkReg2 (N.step x) y)))
            (runStepsNAdd N addProgram (N.step (N.step N.zero)) (addTime N y) _).symm
            (runStepsNCongr N addProgram (addTime N y) (addProgramOneRound N x y)))
      have hEnd : N.add (N.step x) y = N.add x (N.step y) :=
        (N.addStepLeft x y).trans (N.addStepRight x y).symm
      cfgEqTrans hSplit
        (Eq.subst
          (motive := fun v =>
            cfgEq (runStepsN N addProgram (addTime N y) (.decR1, mkReg2 (N.step x) y))
                  (.done, mkReg2 v N.zero))
          hEnd (ih (N.step x))))
    y) x

theorem addProgramHalts {A : Type} (N : InitialUnfolding A) (x y : A) :
    Halts N addProgram (.decR1, mkReg2 x y) :=
  (cmHaltsIffExistsStep N addProgram (.decR1, mkReg2 x y)).mpr
    ⟨addTime N y, (isHaltedCfgEq addProgram (addProgramRunsExact N x y)).mpr trivial⟩

/-! ### Program 2: `doubleProgram` (pure `decOrZero`/`inc`/`inc` doubling `r0 := r0 + r0`) -/

inductive DoublePC : Type where
  | drain
  | incR1a
  | incR1b
  | copyBack
  | incR0
  | done

def doublePCCover : FinCover DoublePC :=
  .cons .drain (.cons .incR1a (.cons .incR1b (.cons .copyBack (.cons .incR0 (.cons .done .nil)))))

theorem doublePCCovers : ∀ p : DoublePC, MemFin p doublePCCover
  | .drain => .here
  | .incR1a => .there .here
  | .incR1b => .there (.there .here)
  | .copyBack => .there (.there (.there .here))
  | .incR0 => .there (.there (.there (.there .here)))
  | .done => .there (.there (.there (.there (.there .here))))

def doubleProgram : FinCounterMachine DoublePC Reg2 where
  pcEnum := doublePCCover
  pcCovers := doublePCCovers
  regEnum := reg2Cover
  regCovers := reg2Covers
  eqReg := eqReg2
  eqRegRefl := eqReg2Reflects
  entry := .drain
  code
    | .drain => .decOrZero .r0 .incR1a .copyBack
    | .incR1a => .inc .r1 .incR1b
    | .incR1b => .inc .r1 .drain
    | .copyBack => .decOrZero .r1 .incR0 .done
    | .incR0 => .inc .r0 .copyBack
    | .done => .halt

/-- Phase-1 step count `3 * x + 1` for `doubleProgram`. -/
def doubleDrainTime {A : Type} (N : InitialUnfolding A) (x : A) : A :=
  N.step (N.add x (N.add x x))

/-- Phase-2 step count `2 * z + 1` for `doubleProgram`. -/
def doubleBackTime {A : Type} (N : InitialUnfolding A) (z : A) : A :=
  N.step (N.add z z)

private theorem doubleDrainOneRound {A : Type} (N : InitialUnfolding A) (x y : A) :
    cfgEq
      (runStepsN N doubleProgram (N.step (N.step (N.step N.zero))) (.drain, mkReg2 (N.step x) y))
      (.drain, mkReg2 x (N.step (N.step y))) :=
  have h1 : cmStep N doubleProgram (.drain, mkReg2 (N.step x) y) =
      some (.incR1a, updateReg eqReg2 (mkReg2 (N.step x) y) .r0 x) :=
    congrArg (fun o =>
      match o with
      | none => some (DoublePC.copyBack, mkReg2 (N.step x) y)
      | some p => some (DoublePC.incR1a, updateReg eqReg2 (mkReg2 (N.step x) y) .r0 p))
      (N.predOptStep x)
  have h1Cfg : cfgEq
      (stepOrStay N doubleProgram (.drain, mkReg2 (N.step x) y))
      (.incR1a, mkReg2 x y) :=
    Eq.subst (motive := fun w => cfgEq w (.incR1a, mkReg2 x y))
      (stepOrStayOfSome N doubleProgram h1).symm
      ⟨rfl, updateReg2R0 (N.step x) y x⟩
  have h2Cfg : cfgEq
      (stepOrStay N doubleProgram (.incR1a, mkReg2 x y))
      (.incR1b, mkReg2 x (N.step y)) :=
    have h2 : cmStep N doubleProgram (.incR1a, mkReg2 x y) =
        some (.incR1b, updateReg eqReg2 (mkReg2 x y) .r1 (N.step y)) := rfl
    Eq.subst (motive := fun w => cfgEq w (.incR1b, mkReg2 x (N.step y)))
      (stepOrStayOfSome N doubleProgram h2).symm
      ⟨rfl, updateReg2R1 x y (N.step y)⟩
  have h3Cfg : cfgEq
      (stepOrStay N doubleProgram (.incR1b, mkReg2 x (N.step y)))
      (.drain, mkReg2 x (N.step (N.step y))) :=
    have h3 : cmStep N doubleProgram (.incR1b, mkReg2 x (N.step y)) =
        some (.drain, updateReg eqReg2 (mkReg2 x (N.step y)) .r1 (N.step (N.step y))) := rfl
    Eq.subst (motive := fun w => cfgEq w (.drain, mkReg2 x (N.step (N.step y))))
      (stepOrStayOfSome N doubleProgram h3).symm
      ⟨rfl, updateReg2R1 x (N.step y) (N.step (N.step y))⟩
  have hUnf :
      runStepsN N doubleProgram (N.step (N.step (N.step N.zero))) (.drain, mkReg2 (N.step x) y) =
      stepOrStay N doubleProgram (stepOrStay N doubleProgram
        (stepOrStay N doubleProgram (.drain, mkReg2 (N.step x) y))) :=
    (runStepsNStep N doubleProgram (N.step (N.step N.zero)) _).trans
      (congrArg (stepOrStay N doubleProgram)
        ((runStepsNStep N doubleProgram (N.step N.zero) _).trans
          (congrArg (stepOrStay N doubleProgram)
            ((runStepsNStep N doubleProgram N.zero _).trans
              (congrArg (stepOrStay N doubleProgram) (runStepsNZero N doubleProgram _))))))
  Eq.subst
    (motive := fun w => cfgEq w (.drain, mkReg2 x (N.step (N.step y))))
    hUnf.symm
    (cfgEqTrans
      (stepOrStayCongr N doubleProgram
        (cfgEqTrans (stepOrStayCongr N doubleProgram h1Cfg) h2Cfg))
      h3Cfg)

private theorem doubleDrainRunsExact {A : Type} (N : InitialUnfolding A) (x y : A) :
    cfgEq
      (runStepsN N doubleProgram (doubleDrainTime N x) (.drain, mkReg2 x y))
      (.copyBack, mkReg2 N.zero (N.add y (N.add x x))) :=
  (N.induct
    (fun x => ∀ y : A,
      cfgEq
        (runStepsN N doubleProgram (doubleDrainTime N x) (.drain, mkReg2 x y))
        (.copyBack, mkReg2 N.zero (N.add y (N.add x x))))
    (fun y =>
      have hT : doubleDrainTime N N.zero = N.step N.zero :=
        congrArg N.step
          ((congrArg (N.add N.zero) (N.addZeroRight N.zero)).trans (N.addZeroRight N.zero))
      have hS : cmStep N doubleProgram (.drain, mkReg2 N.zero y) =
          some (.copyBack, mkReg2 N.zero y) :=
        congrArg (fun o =>
          match o with
          | none => some (DoublePC.copyBack, mkReg2 N.zero y)
          | some p => some (DoublePC.incR1a, updateReg eqReg2 (mkReg2 N.zero y) .r0 p))
          N.predOptZero
      have hStep : runStepsN N doubleProgram (N.step N.zero) (.drain, mkReg2 N.zero y) =
          (.copyBack, mkReg2 N.zero y) :=
        (runStepsNStep N doubleProgram N.zero _).trans
          ((congrArg (stepOrStay N doubleProgram) (runStepsNZero N doubleProgram _)).trans
            (stepOrStayOfSome N doubleProgram hS))
      have hY : N.add y (N.add N.zero N.zero) = y :=
        (congrArg (N.add y) (N.addZeroRight N.zero)).trans (N.addZeroRight y)
      Eq.subst
        (motive := fun k =>
          cfgEq (runStepsN N doubleProgram k (.drain, mkReg2 N.zero y))
                (DoublePC.copyBack, mkReg2 N.zero (N.add y (N.add N.zero N.zero))))
        hT.symm
        (Eq.subst
          (motive := fun w => cfgEq w (DoublePC.copyBack, mkReg2 N.zero (N.add y (N.add N.zero N.zero))))
          hStep.symm
          (Eq.subst
            (motive := fun v => cfgEq (DoublePC.copyBack, mkReg2 N.zero y) (DoublePC.copyBack, mkReg2 N.zero v))
            hY.symm (cfgEqRefl (DoublePC.copyBack, mkReg2 N.zero y)))))
    (fun x ih y =>
      have hT : doubleDrainTime N (N.step x) =
          N.add (N.step (N.step (N.step N.zero))) (doubleDrainTime N x) :=
        calc doubleDrainTime N (N.step x)
            = N.step (N.add (N.step x) (N.add (N.step x) (N.step x))) := rfl
          _ = N.step (N.step (N.add x (N.add (N.step x) (N.step x)))) :=
              congrArg N.step (N.addStepLeft x _)
          _ = N.step (N.step (N.add x (N.step (N.add x (N.step x))))) :=
              congrArg (fun w => N.step (N.step (N.add x w))) (N.addStepLeft x (N.step x))
          _ = N.step (N.step (N.add x (N.step (N.step (N.add x x))))) :=
              congrArg (fun w => N.step (N.step (N.add x (N.step w)))) (N.addStepRight x x)
          _ = N.step (N.step (N.step (N.add x (N.step (N.add x x))))) :=
              congrArg (fun w => N.step (N.step w)) (N.addStepRight x _)
          _ = N.step (N.step (N.step (N.step (N.add x (N.add x x))))) :=
              congrArg (fun w => N.step (N.step (N.step w))) (N.addStepRight x _)
          _ = N.add (N.step (N.step (N.step N.zero))) (doubleDrainTime N x) :=
              ((N.addStepLeft (N.step (N.step N.zero)) _).trans
                (congrArg N.step ((N.addStepLeft (N.step N.zero) _).trans
                  (congrArg N.step ((N.addStepLeft N.zero _).trans
                    (congrArg N.step (N.addZeroLeft _))))))).symm
      have hSplit :
          cfgEq
            (runStepsN N doubleProgram (doubleDrainTime N (N.step x)) (.drain, mkReg2 (N.step x) y))
            (runStepsN N doubleProgram (doubleDrainTime N x) (.drain, mkReg2 x (N.step (N.step y)))) :=
        Eq.subst
          (motive := fun k =>
            cfgEq (runStepsN N doubleProgram k (.drain, mkReg2 (N.step x) y))
                  (runStepsN N doubleProgram (doubleDrainTime N x) (.drain, mkReg2 x (N.step (N.step y)))))
          hT.symm
          (Eq.subst
            (motive := fun w =>
              cfgEq w (runStepsN N doubleProgram (doubleDrainTime N x) (.drain, mkReg2 x (N.step (N.step y)))))
            (runStepsNAdd N doubleProgram (N.step (N.step (N.step N.zero))) (doubleDrainTime N x) _).symm
            (runStepsNCongr N doubleProgram (doubleDrainTime N x) (doubleDrainOneRound N x y)))
      have hArith : N.add (N.step (N.step y)) (N.add x x) = N.add y (N.add (N.step x) (N.step x)) :=
        calc N.add (N.step (N.step y)) (N.add x x)
            = N.step (N.add (N.step y) (N.add x x)) := N.addStepLeft (N.step y) _
          _ = N.step (N.step (N.add y (N.add x x))) := congrArg N.step (N.addStepLeft y _)
          _ = N.step (N.add y (N.step (N.add x x))) := congrArg N.step (N.addStepRight y _).symm
          _ = N.add y (N.step (N.step (N.add x x))) := (N.addStepRight y _).symm
          _ = N.add y (N.step (N.add x (N.step x))) :=
              congrArg (fun w => N.add y (N.step w)) (N.addStepRight x x).symm
          _ = N.add y (N.add (N.step x) (N.step x)) :=
              congrArg (N.add y) (N.addStepLeft x (N.step x)).symm
      cfgEqTrans hSplit
        (Eq.subst
          (motive := fun v =>
            cfgEq (runStepsN N doubleProgram (doubleDrainTime N x) (.drain, mkReg2 x (N.step (N.step y))))
                  (.copyBack, mkReg2 N.zero v))
          hArith (ih (N.step (N.step y)))))
    x) y

private theorem doubleBackOneRound {A : Type} (N : InitialUnfolding A) (w z : A) :
    cfgEq
      (runStepsN N doubleProgram (N.step (N.step N.zero)) (.copyBack, mkReg2 w (N.step z)))
      (.copyBack, mkReg2 (N.step w) z) :=
  have h1 : cmStep N doubleProgram (.copyBack, mkReg2 w (N.step z)) =
      some (.incR0, updateReg eqReg2 (mkReg2 w (N.step z)) .r1 z) :=
    congrArg (fun o =>
      match o with
      | none => some (DoublePC.done, mkReg2 w (N.step z))
      | some p => some (DoublePC.incR0, updateReg eqReg2 (mkReg2 w (N.step z)) .r1 p))
      (N.predOptStep z)
  have h1Cfg : cfgEq
      (stepOrStay N doubleProgram (.copyBack, mkReg2 w (N.step z)))
      (.incR0, mkReg2 w z) :=
    Eq.subst (motive := fun q => cfgEq q (.incR0, mkReg2 w z))
      (stepOrStayOfSome N doubleProgram h1).symm
      ⟨rfl, updateReg2R1 w (N.step z) z⟩
  have h2Cfg : cfgEq
      (stepOrStay N doubleProgram (.incR0, mkReg2 w z))
      (.copyBack, mkReg2 (N.step w) z) :=
    have h2 : cmStep N doubleProgram (.incR0, mkReg2 w z) =
        some (.copyBack, updateReg eqReg2 (mkReg2 w z) .r0 (N.step w)) := rfl
    Eq.subst (motive := fun q => cfgEq q (.copyBack, mkReg2 (N.step w) z))
      (stepOrStayOfSome N doubleProgram h2).symm
      ⟨rfl, updateReg2R0 w z (N.step w)⟩
  have hUnf :
      runStepsN N doubleProgram (N.step (N.step N.zero)) (.copyBack, mkReg2 w (N.step z)) =
      stepOrStay N doubleProgram (stepOrStay N doubleProgram (.copyBack, mkReg2 w (N.step z))) :=
    (runStepsNStep N doubleProgram (N.step N.zero) _).trans
      (congrArg (stepOrStay N doubleProgram)
        ((runStepsNStep N doubleProgram N.zero _).trans
          (congrArg (stepOrStay N doubleProgram) (runStepsNZero N doubleProgram _))))
  Eq.subst
    (motive := fun q => cfgEq q (.copyBack, mkReg2 (N.step w) z))
    hUnf.symm
    (cfgEqTrans (stepOrStayCongr N doubleProgram h1Cfg) h2Cfg)

private theorem doubleBackRunsExact {A : Type} (N : InitialUnfolding A) (w z : A) :
    cfgEq
      (runStepsN N doubleProgram (doubleBackTime N z) (.copyBack, mkReg2 w z))
      (.done, mkReg2 (N.add w z) N.zero) :=
  (N.induct
    (fun z => ∀ w : A,
      cfgEq
        (runStepsN N doubleProgram (doubleBackTime N z) (.copyBack, mkReg2 w z))
        (.done, mkReg2 (N.add w z) N.zero))
    (fun w =>
      have hT : doubleBackTime N N.zero = N.step N.zero :=
        congrArg N.step (N.addZeroRight N.zero)
      have hS : cmStep N doubleProgram (.copyBack, mkReg2 w N.zero) =
          some (.done, mkReg2 w N.zero) :=
        congrArg (fun o =>
          match o with
          | none => some (DoublePC.done, mkReg2 w N.zero)
          | some p => some (DoublePC.incR0, updateReg eqReg2 (mkReg2 w N.zero) .r1 p))
          N.predOptZero
      have hStep : runStepsN N doubleProgram (N.step N.zero) (.copyBack, mkReg2 w N.zero) =
          (.done, mkReg2 w N.zero) :=
        (runStepsNStep N doubleProgram N.zero _).trans
          ((congrArg (stepOrStay N doubleProgram) (runStepsNZero N doubleProgram _)).trans
            (stepOrStayOfSome N doubleProgram hS))
      Eq.subst
        (motive := fun k =>
          cfgEq (runStepsN N doubleProgram k (.copyBack, mkReg2 w N.zero))
                (DoublePC.done, mkReg2 (N.add w N.zero) N.zero))
        hT.symm
        (Eq.subst
          (motive := fun q => cfgEq q (DoublePC.done, mkReg2 (N.add w N.zero) N.zero))
          hStep.symm
          (Eq.subst
            (motive := fun v => cfgEq (DoublePC.done, mkReg2 w N.zero) (DoublePC.done, mkReg2 v N.zero))
            (N.addZeroRight w).symm (cfgEqRefl (DoublePC.done, mkReg2 w N.zero)))))
    (fun z ih w =>
      have hT : doubleBackTime N (N.step z) =
          N.add (N.step (N.step N.zero)) (doubleBackTime N z) :=
        calc doubleBackTime N (N.step z)
            = N.step (N.add (N.step z) (N.step z)) := rfl
          _ = N.step (N.step (N.add z (N.step z))) := congrArg N.step (N.addStepLeft z (N.step z))
          _ = N.step (N.step (N.step (N.add z z))) := congrArg (fun q => N.step (N.step q)) (N.addStepRight z z)
          _ = N.add (N.step (N.step N.zero)) (doubleBackTime N z) :=
              ((N.addStepLeft (N.step N.zero) _).trans
                (congrArg N.step ((N.addStepLeft N.zero _).trans
                  (congrArg N.step (N.addZeroLeft _))))).symm
      have hSplit :
          cfgEq
            (runStepsN N doubleProgram (doubleBackTime N (N.step z)) (.copyBack, mkReg2 w (N.step z)))
            (runStepsN N doubleProgram (doubleBackTime N z) (.copyBack, mkReg2 (N.step w) z)) :=
        Eq.subst
          (motive := fun k =>
            cfgEq (runStepsN N doubleProgram k (.copyBack, mkReg2 w (N.step z)))
                  (runStepsN N doubleProgram (doubleBackTime N z) (.copyBack, mkReg2 (N.step w) z)))
          hT.symm
          (Eq.subst
            (motive := fun q =>
              cfgEq q (runStepsN N doubleProgram (doubleBackTime N z) (.copyBack, mkReg2 (N.step w) z)))
            (runStepsNAdd N doubleProgram (N.step (N.step N.zero)) (doubleBackTime N z) _).symm
            (runStepsNCongr N doubleProgram (doubleBackTime N z) (doubleBackOneRound N w z)))
      have hEnd : N.add (N.step w) z = N.add w (N.step z) :=
        (N.addStepLeft w z).trans (N.addStepRight w z).symm
      cfgEqTrans hSplit
        (Eq.subst
          (motive := fun v =>
            cfgEq (runStepsN N doubleProgram (doubleBackTime N z) (.copyBack, mkReg2 (N.step w) z))
                  (.done, mkReg2 v N.zero))
          hEnd (ih (N.step w))))
    z) w

/-- **Verified Program 2 (`doubleProgramRunsExact`):**
Starting at `(.drain, (x, 0))`, `doubleProgram` doubles `r0` to `N.add x x` purely via
`decOrZero`/`inc`/`inc` instructions and reaches halted `(.done, (N.add x x, 0))` within the
verified endpoint budget `doubleDrainTime N x + doubleBackTime N (x + x)` (halted states stay
stationary; signature does not separately assert first-halting minimality). -/
theorem doubleProgramRunsExact {A : Type} (N : InitialUnfolding A) (x : A) :
    cfgEq
      (runStepsN N doubleProgram
        (N.add (doubleDrainTime N x) (doubleBackTime N (N.add x x)))
        (.drain, mkReg2 x N.zero))
      (.done, mkReg2 (N.add x x) N.zero) :=
  have hP1 :
      cfgEq
        (runStepsN N doubleProgram (doubleDrainTime N x) (.drain, mkReg2 x N.zero))
        (.copyBack, mkReg2 N.zero (N.add x x)) :=
    Eq.subst
      (motive := fun v =>
        cfgEq (runStepsN N doubleProgram (doubleDrainTime N x) (.drain, mkReg2 x N.zero))
              (.copyBack, mkReg2 N.zero v))
      (N.addZeroLeft (N.add x x))
      (doubleDrainRunsExact N x N.zero)
  have hP2 :
      cfgEq
        (runStepsN N doubleProgram (doubleBackTime N (N.add x x)) (.copyBack, mkReg2 N.zero (N.add x x)))
        (.done, mkReg2 (N.add x x) N.zero) :=
    Eq.subst
      (motive := fun v =>
        cfgEq (runStepsN N doubleProgram (doubleBackTime N (N.add x x)) (.copyBack, mkReg2 N.zero (N.add x x)))
              (.done, mkReg2 v N.zero))
      (N.addZeroLeft (N.add x x))
      (doubleBackRunsExact N N.zero (N.add x x))
  Eq.subst
    (motive := fun w => cfgEq w (.done, mkReg2 (N.add x x) N.zero))
    (runStepsNAdd N doubleProgram (doubleDrainTime N x) (doubleBackTime N (N.add x x)) _).symm
    (cfgEqTrans
      (runStepsNCongr N doubleProgram (doubleBackTime N (N.add x x)) hP1)
      hP2)

theorem doubleProgramHalts {A : Type} (N : InitialUnfolding A) (x : A) :
    Halts N doubleProgram (.drain, mkReg2 x N.zero) :=
  (cmHaltsIffExistsStep N doubleProgram (.drain, mkReg2 x N.zero)).mpr
    ⟨N.add (doubleDrainTime N x) (doubleBackTime N (N.add x x)),
     (isHaltedCfgEq doubleProgram (doubleProgramRunsExact N x)).mpr trivial⟩

/-! ### Program 3: `zeroBranchProgram` (empty vs non-empty control branch) -/

inductive ZBranchPC : Type where
  | check
  | outZero
  | outPos

def zBranchPCCover : FinCover ZBranchPC :=
  .cons .check (.cons .outZero (.cons .outPos .nil))

theorem zBranchPCCovers : ∀ p : ZBranchPC, MemFin p zBranchPCCover
  | .check => .here
  | .outZero => .there .here
  | .outPos => .there (.there .here)

def zeroBranchProgram : FinCounterMachine ZBranchPC Reg2 where
  pcEnum := zBranchPCCover
  pcCovers := zBranchPCCovers
  regEnum := reg2Cover
  regCovers := reg2Covers
  eqReg := eqReg2
  eqRegRefl := eqReg2Reflects
  entry := .check
  code
    | .check => .decOrZero .r0 .outPos .outZero
    | .outZero => .halt
    | .outPos => .halt

theorem zeroBranchOutZeroNeOutPos : (ZBranchPC.outZero : ZBranchPC) ≠ ZBranchPC.outPos :=
  fun h => ZBranchPC.noConfusion h

/-- **Verified Program 3a (`zeroBranchProgramOnZero`).** -/
theorem zeroBranchProgramOnZero {A : Type} (N : InitialUnfolding A) (y : A) :
    let final := runStepsN N zeroBranchProgram N.one (.check, mkReg2 N.zero y)
    final.1 = .outZero ∧ final.2 .r0 = N.zero ∧ isHalted zeroBranchProgram final :=
  have hS : cmStep N zeroBranchProgram (.check, mkReg2 N.zero y) =
      some (.outZero, mkReg2 N.zero y) :=
    congrArg (fun o =>
      match o with
      | none => some (ZBranchPC.outZero, mkReg2 N.zero y)
      | some p => some (ZBranchPC.outPos, updateReg eqReg2 (mkReg2 N.zero y) .r0 p))
      N.predOptZero
  have hEq : runStepsN N zeroBranchProgram N.one (.check, mkReg2 N.zero y) =
      (.outZero, mkReg2 N.zero y) :=
    (runStepsNStep N zeroBranchProgram N.zero _).trans
      ((congrArg (stepOrStay N zeroBranchProgram) (runStepsNZero N zeroBranchProgram _)).trans
        (stepOrStayOfSome N zeroBranchProgram hS))
  ⟨congrArg Prod.fst hEq,
   congrArg (fun c => c.2 .r0) hEq,
   Eq.subst (motive := isHalted zeroBranchProgram) hEq.symm trivial⟩

/-- **Verified Program 3b (`zeroBranchProgramOnPos`).** -/
theorem zeroBranchProgramOnPos {A : Type} (N : InitialUnfolding A) (x y : A) :
    let final := runStepsN N zeroBranchProgram N.one (.check, mkReg2 (N.step x) y)
    final.1 = .outPos ∧ final.2 .r0 = x ∧ isHalted zeroBranchProgram final :=
  have hS : cmStep N zeroBranchProgram (.check, mkReg2 (N.step x) y) =
      some (.outPos, updateReg eqReg2 (mkReg2 (N.step x) y) .r0 x) :=
    congrArg (fun o =>
      match o with
      | none => some (ZBranchPC.outZero, mkReg2 (N.step x) y)
      | some p => some (ZBranchPC.outPos, updateReg eqReg2 (mkReg2 (N.step x) y) .r0 p))
      (N.predOptStep x)
  have hEq : runStepsN N zeroBranchProgram N.one (.check, mkReg2 (N.step x) y) =
      (.outPos, updateReg eqReg2 (mkReg2 (N.step x) y) .r0 x) :=
    (runStepsNStep N zeroBranchProgram N.zero _).trans
      ((congrArg (stepOrStay N zeroBranchProgram) (runStepsNZero N zeroBranchProgram _)).trans
        (stepOrStayOfSome N zeroBranchProgram hS))
  ⟨congrArg Prod.fst hEq,
   congrArg (fun c => c.2 .r0) hEq,
   Eq.subst (motive := isHalted zeroBranchProgram) hEq.symm trivial⟩

/-! ### Program 4: `loopProgram` (concrete `ν`-invariant non-halting witness) -/

inductive LoopPC : Type where
  | spin

def loopPCCover : FinCover LoopPC :=
  .cons .spin .nil

theorem loopPCCovers : ∀ p : LoopPC, MemFin p loopPCCover
  | .spin => .here

def loopProgram : FinCounterMachine LoopPC Reg2 where
  pcEnum := loopPCCover
  pcCovers := loopPCCovers
  regEnum := reg2Cover
  regCovers := reg2Covers
  eqReg := eqReg2
  eqRegRefl := eqReg2Reflects
  entry := .spin
  code
    | .spin => .inc .r0 .spin

/-- **Verified Program 4 (`loopProgramNeverHalts`):**
Proved directly by coinductive `ν`-invariant `fun _ => True` (extensionally equal to
`fun c => c.1 = .spin` on the singleton control type `LoopPC`). -/
theorem loopProgramNeverHalts {A : Type} (N : InitialUnfolding A) (regs : Reg2 → A) :
    NeverHalts N loopProgram (.spin, regs) :=
  gfpGreatest (K := fun _ : Config LoopPC Reg2 A => True)
    (fun c _ =>
      match c with
      | (.spin, _) => ⟨fun h => h, fun _ _ => trivial⟩)
    (.spin, regs) trivial

theorem loopProgramNotHalts {A : Type} (N : InitialUnfolding A) (regs : Reg2 → A) :
    ¬ Halts N loopProgram (.spin, regs) :=
  (cmNotHaltsIffNeverHalts N loopProgram (.spin, regs)).mpr (loopProgramNeverHalts N regs)

/-! ## §4. Three Honest Program Boundaries -/

/-! ### Boundary 1: Concrete Diagonal Flip Undecidability (scoped strictly to `diagFlipMachine`) -/

/-- Extended finite program counter for `diagFlipMachine`. -/
inductive FlipPC (PC : Type u) : Type u where
  | run (p : PC) : FlipPC PC
  | loop : FlipPC PC
  | flipHalt : FlipPC PC

def flipPCCover {PC : Type u} (c : FinCover PC) : FinCover (FlipPC PC) :=
  .cons .loop (.cons .flipHalt (finCoverMap FlipPC.run c))

theorem flipPCCovers {PC : Type u} (c : FinCover PC) (hCov : ∀ p : PC, MemFin p c) :
    ∀ q : FlipPC PC, MemFin q (flipPCCover c)
  | .loop => .here
  | .flipHalt => .there .here
  | .run p => .there (.there (memFinMap FlipPC.run (hCov p)))

/-- Concrete finite-control diagonal flip combinator: runs `D`, redirecting every `.halt` to
inspect `outReg`; if `outReg = 0` it halts at `.flipHalt`, and if `outReg ≠ 0` it enters the
non-halting `.loop` incrementing `outReg`. -/
def diagFlipMachine {PC Reg : Type u} (D : FinCounterMachine PC Reg) (outReg : Reg) :
    FinCounterMachine (FlipPC PC) Reg where
  pcEnum := flipPCCover D.pcEnum
  pcCovers := flipPCCovers D.pcEnum D.pcCovers
  regEnum := D.regEnum
  regCovers := D.regCovers
  eqReg := D.eqReg
  eqRegRefl := D.eqRegRefl
  entry := .run D.entry
  code
    | .run p =>
      match D.code p with
      | .inc r next => .inc r (.run next)
      | .decOrZero r np nz => .decOrZero r (.run np) (.run nz)
      | .halt => .decOrZero outReg .loop .flipHalt
    | .loop => .inc outReg .loop
    | .flipHalt => .halt

private theorem diagFlipLoopNeverHalts {PC Reg A : Type u} (N : InitialUnfolding A)
    (D : FinCounterMachine PC Reg) (outReg : Reg) (regs : Reg → A) :
    NeverHalts N (diagFlipMachine D outReg) (.loop, regs) :=
  gfpGreatest
    (K := fun c : Config (FlipPC PC) Reg A => c.1 = .loop)
    (fun c hc =>
      match c, hc with
      | (.loop, _), _ =>
        ⟨fun h => h,
         fun _ ⟨_, hy⟩ =>
           congrArg Prod.fst (somePayloadEq hy).symm⟩)
    (.loop, regs) rfl

private theorem diagFlipSimulatesRun {PC Reg A : Type u} (N : InitialUnfolding A)
    (D : FinCounterMachine PC Reg) (outReg : Reg) :
    ∀ (t : A) (c : Config PC Reg A),
      isHalted D (runStepsN N D t c) →
      ∃ t' : A,
        runStepsN N (diagFlipMachine D outReg) t' (.run c.1, c.2) =
          (.run (runStepsN N D t c).1, (runStepsN N D t c).2) :=
  N.induct
    (fun t => ∀ c : Config PC Reg A,
      isHalted D (runStepsN N D t c) →
      ∃ t' : A,
        runStepsN N (diagFlipMachine D outReg) t' (.run c.1, c.2) =
          (.run (runStepsN N D t c).1, (runStepsN N D t c).2))
    (fun c _ =>
      ⟨N.zero,
       (runStepsNZero N (diagFlipMachine D outReg) (.run c.1, c.2)).trans
         (congrArg (fun d => (FlipPC.run d.1, d.2)) (runStepsNZero N D c).symm)⟩)
    (fun t ih c hHalt =>
      match hCode : D.code c.1 with
      | .halt =>
        have hDHalt : isHalted D c := (isHaltedIffCodeEqHalt D c).mpr hCode
        ⟨N.zero,
         (runStepsNZero N (diagFlipMachine D outReg) (.run c.1, c.2)).trans
           (congrArg (fun d => (FlipPC.run d.1, d.2)) (runStepsNHaltedStay N D hDHalt (N.step t)).symm)⟩
      | .inc r next =>
        have hSD : cmStep N D c = some (next, updateReg D.eqReg c.2 r (N.step (c.2 r))) :=
          congrArg (fun i =>
            match i with
            | .inc r next => some (next, updateReg D.eqReg c.2 r (N.step (c.2 r)))
            | .decOrZero r np nz =>
              match N.predOpt (c.2 r) with
              | none => some (nz, c.2)
              | some p => some (np, updateReg D.eqReg c.2 r p)
            | .halt => none) hCode
        have hSF : cmStep N (diagFlipMachine D outReg) (.run c.1, c.2) =
            some (.run next, updateReg D.eqReg c.2 r (N.step (c.2 r))) := by
          unfold cmStep diagFlipMachine
          dsimp only
          rw [hCode]
        have hNextEq : runStepsN N D (N.step t) c =
            runStepsN N D t (next, updateReg D.eqReg c.2 r (N.step (c.2 r))) :=
          (runStepsNStepLeft N D t c).trans
            (congrArg (runStepsN N D t) (stepOrStayOfSome N D hSD))
        have hHNext : isHalted D (runStepsN N D t (next, updateReg D.eqReg c.2 r (N.step (c.2 r)))) :=
          Eq.subst (motive := isHalted D) hNextEq hHalt
        match ih (next, updateReg D.eqReg c.2 r (N.step (c.2 r))) hHNext with
        | ⟨t', ht'⟩ =>
          ⟨N.step t',
           (runStepsNStepLeft N (diagFlipMachine D outReg) t' (.run c.1, c.2)).trans
             ((congrArg (runStepsN N (diagFlipMachine D outReg) t')
                (stepOrStayOfSome N (diagFlipMachine D outReg) hSF)).trans
              (ht'.trans (congrArg (fun d => (FlipPC.run d.1, d.2)) hNextEq.symm)))⟩
      | .decOrZero r np nz =>
        match hP : N.predOpt (c.2 r) with
        | none =>
          have hSD : cmStep N D c = some (nz, c.2) :=
            (congrArg (fun i =>
              match i with
              | .inc r next => some (next, updateReg D.eqReg c.2 r (N.step (c.2 r)))
              | .decOrZero r np nz =>
                match N.predOpt (c.2 r) with
                | none => some (nz, c.2)
                | some p => some (np, updateReg D.eqReg c.2 r p)
              | .halt => none) hCode).trans
              (congrArg (fun o =>
                match o with
                | none => some (nz, c.2)
                | some p => some (np, updateReg D.eqReg c.2 r p)) hP)
          have hSF : cmStep N (diagFlipMachine D outReg) (.run c.1, c.2) =
              some (.run nz, c.2) := by
            unfold cmStep diagFlipMachine
            dsimp only
            rw [hCode]
            dsimp only
            rw [hP]
          have hNextEq : runStepsN N D (N.step t) c = runStepsN N D t (nz, c.2) :=
            (runStepsNStepLeft N D t c).trans
              (congrArg (runStepsN N D t) (stepOrStayOfSome N D hSD))
          have hHNext : isHalted D (runStepsN N D t (nz, c.2)) :=
            Eq.subst (motive := isHalted D) hNextEq hHalt
          match ih (nz, c.2) hHNext with
          | ⟨t', ht'⟩ =>
            ⟨N.step t',
             (runStepsNStepLeft N (diagFlipMachine D outReg) t' (.run c.1, c.2)).trans
               ((congrArg (runStepsN N (diagFlipMachine D outReg) t')
                  (stepOrStayOfSome N (diagFlipMachine D outReg) hSF)).trans
                (ht'.trans (congrArg (fun d => (FlipPC.run d.1, d.2)) hNextEq.symm)))⟩
        | some p =>
          have hSD : cmStep N D c = some (np, updateReg D.eqReg c.2 r p) :=
            (congrArg (fun i =>
              match i with
              | .inc r next => some (next, updateReg D.eqReg c.2 r (N.step (c.2 r)))
              | .decOrZero r np nz =>
                match N.predOpt (c.2 r) with
                | none => some (nz, c.2)
                | some q => some (np, updateReg D.eqReg c.2 r q)
              | .halt => none) hCode).trans
              (congrArg (fun o =>
                match o with
                | none => some (nz, c.2)
                | some q => some (np, updateReg D.eqReg c.2 r q)) hP)
          have hSF : cmStep N (diagFlipMachine D outReg) (.run c.1, c.2) =
              some (.run np, updateReg D.eqReg c.2 r p) := by
            unfold cmStep diagFlipMachine
            dsimp only
            rw [hCode]
            dsimp only
            rw [hP]
          have hNextEq : runStepsN N D (N.step t) c =
              runStepsN N D t (np, updateReg D.eqReg c.2 r p) :=
            (runStepsNStepLeft N D t c).trans
              (congrArg (runStepsN N D t) (stepOrStayOfSome N D hSD))
          have hHNext : isHalted D (runStepsN N D t (np, updateReg D.eqReg c.2 r p)) :=
            Eq.subst (motive := isHalted D) hNextEq hHalt
          match ih (np, updateReg D.eqReg c.2 r p) hHNext with
          | ⟨t', ht'⟩ =>
            ⟨N.step t',
             (runStepsNStepLeft N (diagFlipMachine D outReg) t' (.run c.1, c.2)).trans
               ((congrArg (runStepsN N (diagFlipMachine D outReg) t')
                  (stepOrStayOfSome N (diagFlipMachine D outReg) hSF)).trans
                (ht'.trans (congrArg (fun d => (FlipPC.run d.1, d.2)) hNextEq.symm)))⟩)

/-- **Diagonal Flip Characterization (`diagFlipHaltsIffOutputZero`):**
If `D` halts on `c` at `final` within `t` steps, then `diagFlipMachine D outReg` halts on
`(.run c.1, c.2)` iff `final.2 outReg = N.zero`. -/
theorem diagFlipHaltsIffOutputZero {PC Reg A : Type u} (N : InitialUnfolding A)
    (D : FinCounterMachine PC Reg) (outReg : Reg) (c final : Config PC Reg A)
    (t : A) (hRun : runStepsN N D t c = final) (hHalt : isHalted D final) :
    Halts N (diagFlipMachine D outReg) (.run c.1, c.2) ↔ final.2 outReg = N.zero :=
  have hCodeFinal : D.code final.1 = .halt := (isHaltedIffCodeEqHalt D final).mp hHalt
  match diagFlipSimulatesRun N D outReg t c (Eq.subst (motive := isHalted D) hRun.symm hHalt) with
  | ⟨t', ht'⟩ =>
    have hAtFinal : runStepsN N (diagFlipMachine D outReg) t' (.run c.1, c.2) =
        (.run final.1, final.2) :=
      ht'.trans (congrArg (fun d => (FlipPC.run d.1, d.2)) hRun)
    have hBranch : cmStep N (diagFlipMachine D outReg) (.run final.1, final.2) =
        match N.predOpt (final.2 outReg) with
        | none => some (.flipHalt, final.2)
        | some p => some (.loop, updateReg D.eqReg final.2 outReg p) := by
      unfold cmStep diagFlipMachine
      dsimp only
      rw [hCodeFinal]
    ⟨fun hFH =>
       match N.casesDecomp (final.2 outReg) with
       | .inl h0 => h0
       | .inr ⟨p, hp⟩ =>
         have hLoopStep : cmStep N (diagFlipMachine D outReg) (.run final.1, final.2) =
             some (.loop, updateReg D.eqReg final.2 outReg p) := by
           rw [hBranch, hp, N.predOptStep]
         have hToLoop :
             runStepsN N (diagFlipMachine D outReg) (N.add t' N.one) (.run c.1, c.2) =
               (.loop, updateReg D.eqReg final.2 outReg p) :=
           (runStepsNAdd N (diagFlipMachine D outReg) t' N.one (.run c.1, c.2)).trans
             ((congrArg (runStepsN N (diagFlipMachine D outReg) N.one) hAtFinal).trans
               ((runStepsNStep N (diagFlipMachine D outReg) N.zero _).trans
                 ((congrArg (stepOrStay N (diagFlipMachine D outReg))
                    (runStepsNZero N (diagFlipMachine D outReg) _)).trans
                   (stepOrStayOfSome N (diagFlipMachine D outReg) hLoopStep))))
         have hNever : NeverHalts N (diagFlipMachine D outReg) (.run c.1, c.2) :=
           neverHaltsOfRunTo N (diagFlipMachine D outReg) (N.add t' N.one)
             (.run c.1, c.2) (.loop, updateReg D.eqReg final.2 outReg p)
             hToLoop (diagFlipLoopNeverHalts N D outReg _)
         False.elim ((cmNotHaltsIffNeverHalts N (diagFlipMachine D outReg) (.run c.1, c.2)).mpr hNever hFH),
     fun hZero =>
       have hHaltStep : cmStep N (diagFlipMachine D outReg) (.run final.1, final.2) =
           some (.flipHalt, final.2) := by
         rw [hBranch, hZero, N.predOptZero]
       have hToHalt :
           runStepsN N (diagFlipMachine D outReg) (N.add t' N.one) (.run c.1, c.2) =
             (.flipHalt, final.2) :=
         (runStepsNAdd N (diagFlipMachine D outReg) t' N.one (.run c.1, c.2)).trans
           ((congrArg (runStepsN N (diagFlipMachine D outReg) N.one) hAtFinal).trans
             ((runStepsNStep N (diagFlipMachine D outReg) N.zero _).trans
               ((congrArg (stepOrStay N (diagFlipMachine D outReg))
                  (runStepsNZero N (diagFlipMachine D outReg) _)).trans
                 (stepOrStayOfSome N (diagFlipMachine D outReg) hHaltStep))))
       (cmHaltsIffExistsStep N (diagFlipMachine D outReg) (.run c.1, c.2)).mpr
         ⟨N.add t' N.one, Eq.subst (motive := isHalted (diagFlipMachine D outReg)) hToHalt.symm trivial⟩⟩

/-- A family of unary counter machines with encoding `enc`, closed (up to halting equivalence)
under the concrete `diagFlipMachine` combinator. -/
structure DiagFamily {Reg A : Type u} (N : InitialUnfolding A) (Prog : Type w) :
    Type (max (u + 1) w) where
  pcOf : Prog → Type u
  machOf : (P : Prog) → FinCounterMachine (pcOf P) Reg
  initRegs : A → Reg → A
  enc : Prog → A
  outReg : Reg
  hasDiagFlip : ∀ D : Prog,
    ∃ D' : Prog,
      ∀ x : A,
        Halts N (machOf D') ((machOf D').entry, initRegs x) ↔
          Halts N (diagFlipMachine (machOf D) outReg)
            (.run (machOf D).entry, initRegs x)

/-- **Boundary 1 (`noInternalDiagonalHaltingDecider`, P0-C8):**
In any machine family `F` closed under the concrete `diagFlipMachine` combinator, no total
decider `D ∈ Prog` halts with `outReg ≠ N.zero ↔ Halts P (enc P)` for all `P ∈ Prog`.
Honestly scoped strictly to `F` and `enc` (NO general Rice or external TM universality claim). -/
@[pillar P1 obstruction]
theorem noInternalDiagonalHaltingDecider {Reg A : Type u} (N : InitialUnfolding A)
    {Prog : Type w} (F : DiagFamily N Prog) :
    ¬ ∃ D : Prog,
        ∀ P : Prog,
          ∃ (final : Config (F.pcOf D) Reg A) (t : A),
            runStepsN N (F.machOf D) t ((F.machOf D).entry, F.initRegs (F.enc P)) = final ∧
            isHalted (F.machOf D) final ∧
            (final.2 F.outReg ≠ N.zero ↔
              Halts N (F.machOf P) ((F.machOf P).entry, F.initRegs (F.enc P))) :=
  fun ⟨D, hDec⟩ =>
    match F.hasDiagFlip D with
    | ⟨D', hD'⟩ =>
      match hDec D' with
      | ⟨final, t, hRun, hHalt, hSpec⟩ =>
        have hFlip :=
          diagFlipHaltsIffOutputZero N (F.machOf D) F.outReg
            ((F.machOf D).entry, F.initRegs (F.enc D')) final t hRun hHalt
        have hContra : final.2 F.outReg ≠ N.zero ↔ final.2 F.outReg = N.zero :=
          hSpec.trans ((hD' (F.enc D')).trans hFlip)
        match N.casesDecomp (final.2 F.outReg) with
        | .inl h0 => (hContra.mpr h0) h0
        | .inr ⟨p, hp⟩ =>
          have hNe : final.2 F.outReg ≠ N.zero :=
            fun h0 => N.stepNeZero p (hp.symm.trans h0)
          hNe (hContra.mp hNe)

/-! ### Boundary 2: Countdown Prefix Split & Non-Halting Monitor Blindness (`验 ⊭`) -/

/-- Shared control locations for both countdown machines so observations live in one codomain. -/
inductive CountdownPC : Type where
  | countdown
  | done
  | loop

def countdownPCCover : FinCover CountdownPC :=
  .cons .countdown (.cons .done (.cons .loop .nil))

theorem countdownPCCovers : ∀ p : CountdownPC, MemFin p countdownPCCover
  | .countdown => .here
  | .done => .there .here
  | .loop => .there (.there .here)

/-- Halting countdown machine: decrements `r0` to `0`, then halts at `.done`. -/
def countdownHaltMachine : FinCounterMachine CountdownPC Reg2 where
  pcEnum := countdownPCCover
  pcCovers := countdownPCCovers
  regEnum := reg2Cover
  regCovers := reg2Covers
  eqReg := eqReg2
  eqRegRefl := eqReg2Reflects
  entry := .countdown
  code
    | .countdown => .decOrZero .r0 .countdown .done
    | .done => .halt
    | .loop => .halt

/-- Looping countdown machine: decrements `r0` to `0`, then diverges in `.loop`. -/
def countdownLoopMachine : FinCounterMachine CountdownPC Reg2 where
  pcEnum := countdownPCCover
  pcCovers := countdownPCCovers
  regEnum := reg2Cover
  regCovers := reg2Covers
  eqReg := eqReg2
  eqRegRefl := eqReg2Reflects
  entry := .countdown
  code
    | .countdown => .decOrZero .r0 .countdown .loop
    | .done => .halt
    | .loop => .inc .r0 .loop

/-- Observation projection for countdown machines:
**visible** = `(pc, register r0)`; **hidden** = program table / untaken zero-branch. -/
def obsCfg {A : Type} (c : Config CountdownPC Reg2 A) : CountdownPC × A :=
  (c.1, c.2 .r0)

private theorem countdownLoopSpinNeverHalts {A : Type} (N : InitialUnfolding A) (regs : Reg2 → A) :
    NeverHalts N countdownLoopMachine (.loop, regs) :=
  gfpGreatest
    (K := fun c : Config CountdownPC Reg2 A => c.1 = .loop)
    (fun c hc =>
      match c, hc with
      | (.loop, _), _ =>
        ⟨fun h => h,
         fun _ ⟨_, hy⟩ =>
           congrArg Prod.fst (somePayloadEq hy).symm⟩)
    (.loop, regs) rfl

private theorem countdownHaltDecStep {A : Type} (N : InitialUnfolding A) (m : A) :
    cfgEq
      (stepOrStay N countdownHaltMachine (.countdown, mkReg2 (N.step m) N.zero))
      (.countdown, mkReg2 m N.zero) :=
  have hS : cmStep N countdownHaltMachine (.countdown, mkReg2 (N.step m) N.zero) =
      some (.countdown, updateReg eqReg2 (mkReg2 (N.step m) N.zero) .r0 m) :=
    congrArg (fun o =>
      match o with
      | none => some (CountdownPC.done, mkReg2 (N.step m) N.zero)
      | some p => some (CountdownPC.countdown, updateReg eqReg2 (mkReg2 (N.step m) N.zero) .r0 p))
      (N.predOptStep m)
  Eq.subst (motive := fun w => cfgEq w (.countdown, mkReg2 m N.zero))
    (stepOrStayOfSome N countdownHaltMachine hS).symm
    ⟨rfl, updateReg2R0 (N.step m) N.zero m⟩

private theorem countdownLoopDecStep {A : Type} (N : InitialUnfolding A) (m : A) :
    cfgEq
      (stepOrStay N countdownLoopMachine (.countdown, mkReg2 (N.step m) N.zero))
      (.countdown, mkReg2 m N.zero) :=
  have hS : cmStep N countdownLoopMachine (.countdown, mkReg2 (N.step m) N.zero) =
      some (.countdown, updateReg eqReg2 (mkReg2 (N.step m) N.zero) .r0 m) :=
    congrArg (fun o =>
      match o with
      | none => some (CountdownPC.loop, mkReg2 (N.step m) N.zero)
      | some p => some (CountdownPC.countdown, updateReg eqReg2 (mkReg2 (N.step m) N.zero) .r0 p))
      (N.predOptStep m)
  Eq.subst (motive := fun w => cfgEq w (.countdown, mkReg2 m N.zero))
    (stepOrStayOfSome N countdownLoopMachine hS).symm
    ⟨rfl, updateReg2R0 (N.step m) N.zero m⟩

private theorem countdownBothStepAgree {A : Type} (N : InitialUnfolding A) :
    ∀ (k T : A), N.le k T →
      cfgEq
        (runStepsN N countdownHaltMachine k (.countdown, mkReg2 T N.zero))
        (runStepsN N countdownLoopMachine k (.countdown, mkReg2 T N.zero)) :=
  N.induct
    (fun k => ∀ T : A, N.le k T →
      cfgEq
        (runStepsN N countdownHaltMachine k (.countdown, mkReg2 T N.zero))
        (runStepsN N countdownLoopMachine k (.countdown, mkReg2 T N.zero)))
    (fun T _ =>
      Eq.subst (motive := fun w => cfgEq w (runStepsN N countdownLoopMachine N.zero (.countdown, mkReg2 T N.zero)))
        (runStepsNZero N countdownHaltMachine _).symm
        (Eq.subst (motive := fun w => cfgEq (.countdown, mkReg2 T N.zero) w)
          (runStepsNZero N countdownLoopMachine _).symm
          (cfgEqRefl _)))
    (fun k ih T hLe =>
      match N.casesDecomp T with
      | .inl hT0 =>
        False.elim (notLtZero N k (Eq.subst (motive := lt N k) hT0 hLe))
      | .inr ⟨T', hT'⟩ =>
        have hLe' : N.le k T' :=
          leOfStepLeStep N (Eq.subst (motive := N.le (N.step k)) hT' hLe)
        have hH : cfgEq
            (runStepsN N countdownHaltMachine (N.step k) (.countdown, mkReg2 (N.step T') N.zero))
            (runStepsN N countdownHaltMachine k (.countdown, mkReg2 T' N.zero)) :=
          Eq.subst
            (motive := fun w =>
              cfgEq w (runStepsN N countdownHaltMachine k (.countdown, mkReg2 T' N.zero)))
            (runStepsNStepLeft N countdownHaltMachine k _).symm
            (runStepsNCongr N countdownHaltMachine k (countdownHaltDecStep N T'))
        have hL : cfgEq
            (runStepsN N countdownLoopMachine (N.step k) (.countdown, mkReg2 (N.step T') N.zero))
            (runStepsN N countdownLoopMachine k (.countdown, mkReg2 T' N.zero)) :=
          Eq.subst
            (motive := fun w =>
              cfgEq w (runStepsN N countdownLoopMachine k (.countdown, mkReg2 T' N.zero)))
            (runStepsNStepLeft N countdownLoopMachine k _).symm
            (runStepsNCongr N countdownLoopMachine k (countdownLoopDecStep N T'))
        Eq.subst
          (motive := fun u =>
            cfgEq (runStepsN N countdownHaltMachine (N.step k) (.countdown, mkReg2 u N.zero))
                  (runStepsN N countdownLoopMachine (N.step k) (.countdown, mkReg2 u N.zero)))
          hT'.symm
          (cfgEqTrans hH (cfgEqTrans (ih T' hLe') (cfgEqSymm hL))))

private theorem countdownHaltReachesZero {A : Type} (N : InitialUnfolding A) :
    ∀ T : A,
      cfgEq
        (runStepsN N countdownHaltMachine T (.countdown, mkReg2 T N.zero))
        (.countdown, mkReg2 N.zero N.zero) :=
  N.induct
    (fun T =>
      cfgEq
        (runStepsN N countdownHaltMachine T (.countdown, mkReg2 T N.zero))
        (.countdown, mkReg2 N.zero N.zero))
    (Eq.subst (motive := fun w => cfgEq w (.countdown, mkReg2 N.zero N.zero))
      (runStepsNZero N countdownHaltMachine _).symm (cfgEqRefl _))
    (fun T ih =>
      Eq.subst (motive := fun w => cfgEq w (.countdown, mkReg2 N.zero N.zero))
        (runStepsNStepLeft N countdownHaltMachine T _).symm
        (cfgEqTrans (runStepsNCongr N countdownHaltMachine T (countdownHaltDecStep N T)) ih))

private theorem countdownLoopReachesZero {A : Type} (N : InitialUnfolding A) :
    ∀ T : A,
      cfgEq
        (runStepsN N countdownLoopMachine T (.countdown, mkReg2 T N.zero))
        (.countdown, mkReg2 N.zero N.zero) :=
  N.induct
    (fun T =>
      cfgEq
        (runStepsN N countdownLoopMachine T (.countdown, mkReg2 T N.zero))
        (.countdown, mkReg2 N.zero N.zero))
    (Eq.subst (motive := fun w => cfgEq w (.countdown, mkReg2 N.zero N.zero))
      (runStepsNZero N countdownLoopMachine _).symm (cfgEqRefl _))
    (fun T ih =>
      Eq.subst (motive := fun w => cfgEq w (.countdown, mkReg2 N.zero N.zero))
        (runStepsNStepLeft N countdownLoopMachine T _).symm
        (cfgEqTrans (runStepsNCongr N countdownLoopMachine T (countdownLoopDecStep N T)) ih))

/-- **Boundary 2a (`countdownPrefixSplit`, P0-C10):**
For any horizon `T : A`, `countdownHaltMachine` and `countdownLoopMachine` starting at
`(.countdown, (T, 0))` produce identical observations `obsCfg = (pc, r0)` at every step
`k ≤ T`, yet the first halts and the second never halts. -/
theorem countdownPrefixSplit {A : Type} (N : InitialUnfolding A) (T : A) :
    let c₀ : Config CountdownPC Reg2 A := (.countdown, mkReg2 T N.zero)
    (∀ k : A, N.le k T →
      obsCfg (runStepsN N countdownHaltMachine k c₀) =
        obsCfg (runStepsN N countdownLoopMachine k c₀)) ∧
    Halts N countdownHaltMachine c₀ ∧
    NeverHalts N countdownLoopMachine c₀ :=
  let c₀ : Config CountdownPC Reg2 A := (.countdown, mkReg2 T N.zero)
  have hAgree : ∀ k : A, N.le k T →
      obsCfg (runStepsN N countdownHaltMachine k c₀) =
        obsCfg (runStepsN N countdownLoopMachine k c₀) :=
    fun k hLe =>
      have hCfg := countdownBothStepAgree N k T hLe
      (congrArg (fun a => (a, (runStepsN N countdownHaltMachine k c₀).2 .r0)) hCfg.1).trans
        (congrArg (Prod.mk (runStepsN N countdownLoopMachine k c₀).1) (hCfg.2 .r0))
  have hHaltZero : cmStep N countdownHaltMachine (.countdown, mkReg2 N.zero N.zero) =
      some (.done, mkReg2 N.zero N.zero) :=
    congrArg (fun o =>
      match o with
      | none => some (CountdownPC.done, mkReg2 N.zero N.zero)
      | some p => some (CountdownPC.countdown, updateReg eqReg2 (mkReg2 N.zero N.zero) .r0 p))
      N.predOptZero
  have hHaltsZero : Halts N countdownHaltMachine (.countdown, mkReg2 N.zero N.zero) :=
    .step ⟨PUnit.unit, hHaltZero⟩ (.here trivial)
  have hHalts : Halts N countdownHaltMachine c₀ :=
    haltsOfHaltsAfter N countdownHaltMachine T c₀
      (haltsOfCfgEq N countdownHaltMachine (cfgEqSymm (countdownHaltReachesZero N T)) hHaltsZero)
  have hLoopZero : cmStep N countdownLoopMachine (.countdown, mkReg2 N.zero N.zero) =
      some (.loop, mkReg2 N.zero N.zero) :=
    congrArg (fun o =>
      match o with
      | none => some (CountdownPC.loop, mkReg2 N.zero N.zero)
      | some p => some (CountdownPC.countdown, updateReg eqReg2 (mkReg2 N.zero N.zero) .r0 p))
      N.predOptZero
  have hNeverZero : NeverHalts N countdownLoopMachine (.countdown, mkReg2 N.zero N.zero) :=
    neverHaltsOfRunTo N countdownLoopMachine N.one
      (.countdown, mkReg2 N.zero N.zero) (.loop, mkReg2 N.zero N.zero)
      ((runStepsNStep N countdownLoopMachine N.zero _).trans
        ((congrArg (stepOrStay N countdownLoopMachine) (runStepsNZero N countdownLoopMachine _)).trans
          (stepOrStayOfSome N countdownLoopMachine hLoopZero)))
      (countdownLoopSpinNeverHalts N _)
  have hNever : NeverHalts N countdownLoopMachine c₀ :=
    (cmNotHaltsIffNeverHalts N countdownLoopMachine c₀).mp fun hH =>
      have hHZero : Halts N countdownLoopMachine (.countdown, mkReg2 N.zero N.zero) :=
        match (cmHaltsIffExistsStep N countdownLoopMachine c₀).mp hH with
        | ⟨k, hk⟩ =>
          match leTotal N k T with
          | .inl hLe =>
            have hAtT : runStepsN N countdownLoopMachine T c₀ = runStepsN N countdownLoopMachine k c₀ :=
              runStepsNMonoHalted N countdownLoopMachine hk hLe
            haltsOfCfgEq N countdownLoopMachine (countdownLoopReachesZero N T)
              (.here (Eq.subst (motive := isHalted countdownLoopMachine) hAtT.symm hk))
          | .inr ⟨extra, hAdd⟩ =>
            have hAtExtra : runStepsN N countdownLoopMachine extra (runStepsN N countdownLoopMachine T c₀) =
                runStepsN N countdownLoopMachine k c₀ :=
              (runStepsNAdd N countdownLoopMachine T extra c₀).symm.trans
                (congrArg (fun w => runStepsN N countdownLoopMachine w c₀) hAdd)
            haltsOfCfgEq N countdownLoopMachine (countdownLoopReachesZero N T)
              ((cmHaltsIffExistsStep N countdownLoopMachine _).mpr
                ⟨extra, Eq.subst (motive := isHalted countdownLoopMachine) hAtExtra.symm hk⟩)
      (cmNotHaltsIffNeverHalts N countdownLoopMachine _).mpr hNeverZero hHZero
  ⟨hAgree, hHalts, hNever⟩

/-- Prefix-observation agreement through horizon `T` on countdown machines (visible = `(pc, r0)`,
hidden = program table / untaken zero-branch). -/
def countdownObsAgree {A : Type} (N : InitialUnfolding A) (T : A)
    (M₁ M₂ : FinCounterMachine CountdownPC Reg2) : Prop :=
  ∀ k : A, N.le k T →
    obsCfg (runStepsN N M₁ k (.countdown, mkReg2 T N.zero)) =
      obsCfg (runStepsN N M₂ k (.countdown, mkReg2 T N.zero))

/-- **Boundary 2b (`soundNonhaltingCertMissesLoopMate`, P0-C10, `验 ⊭`):**
Via `Observation.agreeRefutesClosedCert` (zero `funext`), no certificate closed under prefix
observation agreement `countdownObsAgree N T` can be both complete and sound for `NeverHalts`;
in particular every sound one misses `countdownLoopMachine`. -/
@[pillar P1 obstruction]
theorem soundNonhaltingCertMissesLoopMate {A : Type} (N : InitialUnfolding A) (T : A)
    (cert : FinCounterMachine CountdownPC Reg2 → Prop)
    (hClosed : Closed (countdownObsAgree N T) cert) :
    let c₀ : Config CountdownPC Reg2 A := (.countdown, mkReg2 T N.zero)
    ((∀ M, cert M → NeverHalts N M c₀) → ¬ cert countdownLoopMachine) ∧
    ((∀ M, NeverHalts N M c₀ → cert M) → cert countdownHaltMachine) ∧
    ¬ ((∀ M, NeverHalts N M c₀ → cert M) ∧ (∀ M, cert M → NeverHalts N M c₀)) :=
  let c₀ : Config CountdownPC Reg2 A := (.countdown, mkReg2 T N.zero)
  match countdownPrefixSplit N T with
  | ⟨hAgree, hHalts, hNever⟩ =>
    agreeRefutesClosedCert
      (Agree := countdownObsAgree N T)
      (PropU := fun M => NeverHalts N M c₀)
      (u₁ := countdownLoopMachine)
      (u₂ := countdownHaltMachine)
      (fun k hLe => (hAgree k hLe).symm)
      hNever
      (fun hNH => (cmNotHaltsIffNeverHalts N countdownHaltMachine c₀).mpr hNH hHalts)
      cert
      hClosed

/-! ### Boundary 3: Data-Level Well-Founded Rank Termination (`runTotal`) -/

/-- Accessibility of non-halting `cmStep` transitions under any strictly decreasing rank into
`InitialUnfolding A` via `NumberArithmetic.ltAcc` (zero `Nat`). -/
theorem rankedStepAcc {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg)
    (rank : Config PC Reg A → A)
    (hDec : ∀ c c', cmStep N M c = some c' → lt N (rank c') (rank c)) :
    ∀ c : Config PC Reg A, Acc (fun c' c => cmStep N M c = some c') c :=
  fun c =>
    (Acc.rec
      (motive := fun r _ => ∀ x : Config PC Reg A, rank x = r →
        Acc (fun c' c => cmStep N M c = some c') x)
      (fun _ _ ih x hEq =>
        Acc.intro x fun y hy =>
          ih (rank y) (Eq.subst (motive := lt N (rank y)) hEq (hDec x y hy)) y rfl)
      (ltAcc N (rank c))) c rfl

/-- **Data-level total executor (`runTotal`):** constructed by `WellFounded.fix` over
`rankedStepAcc` (zero `Nat`, genuine `Config → Config` function rather than `∃ final` in `Prop`). -/
def runTotal {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg)
    (rank : Config PC Reg A → A)
    (hDec : ∀ c c', cmStep N M c = some c' → lt N (rank c') (rank c)) :
    Config PC Reg A → Config PC Reg A :=
  @WellFounded.fix (Config PC Reg A) (fun _ => Config PC Reg A)
    (fun c' c => cmStep N M c = some c')
    ⟨rankedStepAcc N M rank hDec⟩
    (fun c rec =>
      match h : cmStep N M c with
      | none => c
      | some c' => rec c' h)

theorem runTotalUnfold {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg)
    (rank : Config PC Reg A → A)
    (hDec : ∀ c c', cmStep N M c = some c' → lt N (rank c') (rank c))
    (c : Config PC Reg A) :
    runTotal N M rank hDec c =
      match cmStep N M c with
      | none => c
      | some c' => runTotal N M rank hDec c' := by
  change WellFounded.fix _ _ c = _
  rw [WellFounded.fix_eq]
  cases cmStep N M c with
  | none => rfl
  | some _ => rfl

theorem runTotalHalted {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg)
    (rank : Config PC Reg A → A)
    (hDec : ∀ c c', cmStep N M c = some c' → lt N (rank c') (rank c)) :
    ∀ c : Config PC Reg A, isHalted M (runTotal N M rank hDec c) :=
  fun c =>
    Acc.rec
      (motive := fun x _ => isHalted M (runTotal N M rank hDec x))
      (fun x _ ih =>
        match h : cmStep N M x with
        | none =>
          have hEq : runTotal N M rank hDec x = x :=
            (runTotalUnfold N M rank hDec x).trans
              (congrArg (fun o => match o with | none => x | some y => runTotal N M rank hDec y) h)
          Eq.subst (motive := isHalted M) hEq.symm ((isHaltedIffCmStepNone N M x).mpr h)
        | some x' =>
          have hEq : runTotal N M rank hDec x = runTotal N M rank hDec x' :=
            (runTotalUnfold N M rank hDec x).trans
              (congrArg (fun o => match o with | none => x | some y => runTotal N M rank hDec y) h)
          Eq.subst (motive := isHalted M) hEq.symm (ih x' h))
      (rankedStepAcc N M rank hDec c)

theorem runTotalEqRunStepsOfLe {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg)
    (rank : Config PC Reg A → A)
    (hDec : ∀ c c', cmStep N M c = some c' → lt N (rank c') (rank c)) :
    ∀ (c : Config PC Reg A) (k : A), N.le (rank c) k →
      runStepsN N M k c = runTotal N M rank hDec c :=
  fun c =>
    Acc.rec
      (motive := fun x _ => ∀ k : A, N.le (rank x) k →
        runStepsN N M k x = runTotal N M rank hDec x)
      (fun x _ ih k hLe =>
        match h : cmStep N M x with
        | none =>
          have hT : runTotal N M rank hDec x = x :=
            (runTotalUnfold N M rank hDec x).trans
              (congrArg (fun o => match o with | none => x | some y => runTotal N M rank hDec y) h)
          (runStepsNHaltedStay N M ((isHaltedIffCmStepNone N M x).mpr h) k).trans hT.symm
        | some x' =>
          have hLtK : lt N (rank x') k := ltOfLtOfLe N (hDec x x' h) hLe
          match N.casesDecomp k with
          | .inl hk0 =>
            False.elim (notLtZero N (rank x') (Eq.subst (motive := lt N (rank x')) hk0 hLtK))
          | .inr ⟨k', hk'⟩ =>
            have hLe' : N.le (rank x') k' :=
              leOfStepLeStep N (Eq.subst (motive := N.le (N.step (rank x'))) hk' hLtK)
            have hT : runTotal N M rank hDec x = runTotal N M rank hDec x' :=
              (runTotalUnfold N M rank hDec x).trans
                (congrArg (fun o => match o with | none => x | some y => runTotal N M rank hDec y) h)
            calc runStepsN N M k x
                = runStepsN N M (N.step k') x := congrArg (fun w => runStepsN N M w x) hk'
              _ = runStepsN N M k' (stepOrStay N M x) := runStepsNStepLeft N M k' x
              _ = runStepsN N M k' x' := congrArg (runStepsN N M k') (stepOrStayOfSome N M h)
              _ = runTotal N M rank hDec x' := ih x' h k' hLe'
              _ = runTotal N M rank hDec x := hT.symm)
      (rankedStepAcc N M rank hDec c)

/-- **Boundary 3a (`rankedCounterMachineRunTotal`, P0-C11):**
Any strictly decreasing rank into `InitialUnfolding A` promotes a `FinCounterMachine` to a
data-level total executor `runTotal : Config → Config` halting at `runStepsN (rank c) c`,
stable for all larger step counts, and satisfying the halting μ-formula. -/
@[pillar P2 construction]
theorem rankedCounterMachineRunTotal {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg)
    (rank : Config PC Reg A → A)
    (hDec : ∀ c c', cmStep N M c = some c' → lt N (rank c') (rank c))
    (c : Config PC Reg A) :
    let final := runTotal N M rank hDec c
    isHalted M final ∧
    final = runStepsN N M (rank c) c ∧
    (∀ k : A, N.le (rank c) k → runStepsN N M k c = final) ∧
    Halts N M c ∧
    (∀ env : Env (Config PC Reg A) CMVar,
      evalMu (cmProcess N M) (cmAtomVal M) cmEqVar env cmHaltsFormula c) :=
  have hHalt : isHalted M (runTotal N M rank hDec c) := runTotalHalted N M rank hDec c
  have hAtRank : runStepsN N M (rank c) c = runTotal N M rank hDec c :=
    runTotalEqRunStepsOfLe N M rank hDec c (rank c) (N.leRefl (rank c))
  have hHalts : Halts N M c :=
    (cmHaltsIffExistsStep N M c).mpr
      ⟨rank c, Eq.subst (motive := isHalted M) hAtRank.symm hHalt⟩
  ⟨hHalt,
   hAtRank.symm,
   runTotalEqRunStepsOfLe N M rank hDec c,
   hHalts,
   fun env => (cmHaltsIffMuFormula N M env c).mp hHalts⟩

/-- **Boundary 3b (`loopHasNoDecreasingRank`):**
`loopProgram` admits no strictly decreasing rank function into `InitialUnfolding A`. -/
theorem loopHasNoDecreasingRank {A : Type} (N : InitialUnfolding A) :
    ¬ ∃ rank : Config LoopPC Reg2 A → A,
        ∀ c c', cmStep N loopProgram c = some c' → lt N (rank c') (rank c) :=
  fun ⟨rank, hDec⟩ =>
    loopProgramNotHalts N (mkReg2 N.zero N.zero)
      (rankedCounterMachineRunTotal N loopProgram rank hDec (.spin, mkReg2 N.zero N.zero)).2.2.2.1

/-! ## §5. Post-Hoc `Nat` / `FiniteLog` / `CoveringAndGluing` Adapters (outside §§1–4) -/

private theorem natLeToInitLe {a b : Nat} (h : a ≤ b) : natInitialUnfolding.le a b :=
  match h with
  | .refl => ⟨0, rfl⟩
  | .step h' =>
    match natLeToInitLe h' with
    | ⟨k, hk⟩ => ⟨Nat.succ k, congrArg Nat.succ hk⟩

/-- Select between the halting (`false`) and looping (`true`) countdown machines. -/
def countdownPair (b : Bool) : FinCounterMachine CountdownPC Reg2 :=
  match b with
  | false => countdownHaltMachine
  | true => countdownLoopMachine

/-- Post-hoc `FiniteLog.splitPassesBad` adapter for the countdown machines on `Nat`:
`Safe := Halts`, and alarm output `true` certifies non-halting (never firing on halting runs).
Every sound alarm on `0..T` observation traces stays silent (`false`) on the non-halting loop. -/
theorem countdownFiniteLogSplit (T : Nat) :
    let c₀ : Config CountdownPC Reg2 Nat := (.countdown, mkReg2 T 0)
    let prefixOf : Nat → Bool → List (CountdownPC × Nat) :=
      fun k b =>
        tracePrefix (fun j => obsCfg (runStepsN natInitialUnfolding (countdownPair b) j c₀)) k
    let D : Bool → Prop := fun _ => True
    let Safe : Bool → Prop := fun b => Halts natInitialUnfolding (countdownPair b) c₀
    FiniteLog.PrefixSplit prefixOf D Safe T ∧
    (∀ alarm : List (CountdownPC × Nat) → Bool,
      FiniteLog.SoundAlarm prefixOf D Safe T alarm →
      ∃ b : Bool, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false) :=
  let c₀ : Config CountdownPC Reg2 Nat := (.countdown, mkReg2 T 0)
  let prefixOf : Nat → Bool → List (CountdownPC × Nat) :=
    fun k b =>
      tracePrefix (fun j => obsCfg (runStepsN natInitialUnfolding (countdownPair b) j c₀)) k
  let D : Bool → Prop := fun _ => True
  let Safe : Bool → Prop := fun b => Halts natInitialUnfolding (countdownPair b) c₀
  match countdownPrefixSplit natInitialUnfolding T with
  | ⟨hAgree, hHalts, hNever⟩ =>
    have hPreEq : prefixOf T false = prefixOf T true :=
      tracePrefixEqOfAgree fun j hj => hAgree j (natLeToInitLe hj)
    have hNotSafe : ¬ Safe true :=
      (cmNotHaltsIffNeverHalts natInitialUnfolding countdownLoopMachine c₀).mpr hNever
    have hSplit : FiniteLog.PrefixSplit prefixOf D Safe T :=
      ⟨false, true, trivial, trivial, hPreEq, hHalts, hNotSafe⟩
    ⟨hSplit, fun alarm hSound => FiniteLog.splitPassesBad hSplit alarm hSound⟩

/-- Explicit taint-preservation law: `WallTaint.dischargeEff` clears ONLY `hasEff` while
preserving `hasS2`, `hasS3`, and `hasU`. -/
theorem wallTaintDischargeEffPreservesOtherBits
    (t : Dao.Core.Structure.CoveringAndGluing.WallTaint) :
    t.dischargeEff.hasEff = false ∧
    t.dischargeEff.hasS2 = t.hasS2 ∧
    t.dischargeEff.hasS3 = t.hasS3 ∧
    t.dischargeEff.hasU = t.hasU :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Post-hoc `Dao.Core.Structure.CoveringAndGluing.rankedExecPromotesToTotal` adapter on `natInitialUnfolding`.
Explicitly records that `WallTaint.dischargeEff` clears ONLY `hasEff` while preserving
`hasS2`, `hasS3`, and `hasU`. -/
theorem rankedMachinePromotesViaStepMachine {PC Reg : Type}
    (M : FinCounterMachine PC Reg)
    (rank : Config PC Reg Nat → Nat)
    (hDec : ∀ c c', cmStep natInitialUnfolding M c = some c' → rank c' < rank c)
    (c : Config PC Reg Nat) :
    let SM : Dao.Core.Structure.CoveringAndGluing.StepMachine (Config PC Reg Nat) :=
      ⟨cmStep natInitialUnfolding M⟩
    ∃ final : Config PC Reg Nat,
      SM.runFuel (rank c) c = some final ∧
      SM.step final = none ∧
      (∀ k : Nat, rank c ≤ k → SM.runFuel k c = some final) ∧
      (∀ t : Dao.Core.Structure.CoveringAndGluing.WallTaint,
        t.dischargeEff.hasEff = false ∧
        t.dischargeEff.hasS2 = t.hasS2 ∧
        t.dischargeEff.hasS3 = t.hasS3 ∧
        t.dischargeEff.hasU = t.hasU) :=
  let SM : Dao.Core.Structure.CoveringAndGluing.StepMachine (Config PC Reg Nat) :=
    ⟨cmStep natInitialUnfolding M⟩
  match Dao.Core.Structure.CoveringAndGluing.rankedExecPromotesToTotal SM rank hDec c with
  | ⟨final, hRun, hStop, hMono, _⟩ =>
    ⟨final, hRun, hStop, hMono, wallTaintDischargeEffPreservesOtherBits⟩

end Dao.Core.Number.CounterMachine
