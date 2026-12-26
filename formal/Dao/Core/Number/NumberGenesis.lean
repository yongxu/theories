import Dao.Core.Meta
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Kernel.Continuation
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Counting from Given Add and Remove Laws

**Main theorem.** `sameUnitOfLocalOpLaws`: from local operational laws (emptiness separation, tag-blind observation factoring through `isEmpty`, exact retrieval, and `removeAct empty = empty`), all added units are behaviorally interchangeable (`SameUnit`).

**Main theorem.** `iterAddInjIffBehEq`: given an `InitialUnfolding N`, `SameUnit`, `UnitRetrievable`, and `EmptySeparated`, two count elements are equal exactly when iterated additions from `empty` are behaviorally equivalent.

## Honest Scope, Assumptions & Boundaries

This module gives a constructive (`Init`-only, without `funext`) Lean 4 formalization of counting without `Nat`. Given are
operations that add and remove, with the laws that removing undoes adding, that the empty state
stays empty and differs from any added state, and that questions see only emptiness. Then all units
are interchangeable (§1), and given an `InitialUnfolding` the reachable states are numbered up to
behavior (§3):

- **§1 (Operational Behavioral Equivalence & Derived `SameUnit`).**
  Defines `UnitSystem`, zero-`List` coinductive behavioral equivalence `BehEq` via
  `Dao.Core.Kernel.Fixpoint.BestSound` on synchronous steps preserving `Dao.Core.Kernel.Observation.ContextEq`,
  and proves `sameUnitOfLocalOpLaws`: `SameUnit` is *derived* (via an impredicative `Lfp`
  synchronous-generation pair relation `SyncGen`) from four local operational laws—emptiness
  separation, tag-blind observation factoring through `isEmpty`, exact retrieval
  `removeAct (addAct i x) = x`, and `removeAct empty = empty`. Shows via
  `tagQuestionBreaksSameUnit` that adding a single tag-reading question breaks `SameUnit`.

- **§2 (Constructive `InitialUnfolding` & 3-Part `Lfp` Split).**
  Defines Lawvere initiality `InitialUnfolding` without `Nat`, `List`, `Fin`, or `funext`
  (using pointwise uniqueness `∀ x, f x = fold b t x`). Proves `induct`, `stepNeZero`, `predOpt`,
  `reconstructPredOpt`, `predOptStep`, `stepInj`, and unique pointwise isomorphism
  `InitialUnfolding.uniqueIso`. Explicitly separates three distinct levels instead of asserting a
  false equivalence `InitialUnfolding ↔ Lfp`:
  1. `initialImpliesLfpGenerated`: `InitialUnfolding` yields `Lfp` generation plus `stepNeZero`/`stepInj`;
  2. `lfpGenSepImpliesUniqueRelRec`: `Lfp` generation plus separation yields unique relational
     recursion (`RelRec`) in `Prop` (without classical choice);
  3. `initialOfComputableDecomp` (and its converse `initialImpliesComputableDecomp`): constructing
     data-level `fold : ... → A → B` in `Type u` requires a computable predecessor `predOpt` with
     accessibility `Acc`.
  Also develops lean arithmetic (`add`, `one`, `mul`, `le`), `toOrderedScale`,
  `toOrderedScaleInterchange` (via `OrderedScale.interchangeIffCommAssoc`),
  `toOrderedScaleRightCancellative` (kept strictly distinct from equality-cancellation
  `addEqRightCancel`), `leAntisymm`, `additiveHomEqMulOne`, and `endoCompEqMul`.

- **§3 (Behavioral Quotient ↔ `InitialUnfolding` Bridge).**
  Given `init : InitialUnfolding N` (universe-aligned with carrier `S`), defines `iterAdd` and
  proves `iterAddTagIndep`, `iterAddTwoTagInjIffBehEq`, `iterAddInjIffBehEq`,
  `reachAllCoveredByIterAdd` (covering states reachable under *both* `addAct` and `removeAct`),
  operation compatibility `iterAddCompat`, and `independentMergeInducesAdd`.

- **§4 (Branching-Tree Witness `Stock Tag` & Four Example Regimes of Operations).**
  Constructs a zero-`Nat`, zero-`List` heterogeneous binary tree `Stock Tag` with three genuinely
  distinct insertion rules (`leftAttach`, `rightAttach`, `rootRebalance`—the third creating both
  non-empty left and right subtrees). Proves `stockHeterogeneousShapesDiffer`,
  `stockSatisfiesLocalOpLaws` (deriving `SameUnit` from §1 and connecting `stockJoin` to §3),
  `stockBranchQueryBreaksSameUnit`, four example regimes (`stockFourRegimeQuotients`) on the
  same carrier (2-state collapse, mod-2 collapse vs `remove` telling `0` from `2`, 3-state
  truncated `{0, 1, ≥2}`, and unbounded counting), and `sharedSourceBreaksMergeAdditivity`
  (applying `Dao.Core.Kernel.Observation.agreeRefutesClosedCert` to the `(1, 1)` count-only fiber split).

- **§5 (Post-Hoc Adapters — outside §§1–4).**
  Provides `natInitialUnfolding : InitialUnfolding Nat` as a model existence check and
  `behEqIffContinuationSame` linking `BehEq` to `Dao.Core.Kernel.Continuation.Same`.

**Zero `Nat` / `List` / `Fin` discipline:** Sections §§1–4 do not mention `Nat`, `List`, or `Fin`
(nor `Continuation.sameIffBestSound`) in definitions, statements, or proof terms.

**Assumed / Not Proved:**
- Inductive types (`Stock`, `TreeTag`, `SourceId`, `CapTwo`) and impredicative `Prop` fixed points
  (`Lfp`, `Gfp`) are formal mathematical carriers; they do not derive physical discreteness from a
  continuous substrate.
- Lawvere initiality characterizes counting up to unique pointwise isomorphism; it is not a
  physical or causal origin story for how an agent acquires `addAct`, `removeAct`, or `isEmpty`.
- Exact retrieval (`removeAct (addAct i x) = x`) and tag-blindness of `ask` are explicit local
  hypotheses. When violated (tag/branch queries, missing `remove`, shared-source deduplicating
  union), counting collapses or fractures as demonstrated in §§1 and 4.
- **Open (`Q14`):** How discrete unit boundaries, persistent invertible removal, and tag-blind
  observation policies arise dynamically under noise, partial observability, and finite resources;
  and whether the impredicative `Prop` fixed-point layer can be replaced by a purely predicative
  formulation.
-/

namespace Dao.Core.Number.NumberGenesis

open Dao.Core.Kernel
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale

universe u v w

/-! ## §1. Operational Behavioral Equivalence & Deriving `SameUnit` from Local Laws -/

/-- Minimal operational signature of a unit-manipulating system with explicit `seedTag`
(no `[Nonempty I]` or classical choice). -/
structure UnitSystem (S : Type u) (I : Type v) (C : Type w) where
  empty : S
  addAct : I → S → S
  removeAct : S → S
  ask : C → S → Prop
  seedTag : I

/-- Single external operation offered to both sides of a behavioral comparison. -/
inductive UnitOp (I : Type v) : Type v where
  | add (tag : I) : UnitOp I
  | remove : UnitOp I

/-- Apply an external operation to a state of a `UnitSystem`. -/
def UnitSystem.applyOp {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : UnitOp I → S → S
  | .add i, s => U.addAct i s
  | .remove, s => U.removeAct s

/-- Synchronous step applying the *same* external operation to both components. -/
def syncUnitStep {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (p q : S × S) : Prop :=
  ∃ op : UnitOp I, q = (U.applyOp op p.1, U.applyOp op p.2)

/-- Zero-`List` coinductive behavioral equivalence via `Fixpoint.BestSound`. -/
def BehEq {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (s t : S) : Prop :=
  BestSound (syncUnitStep U) (fun p => ContextEq U.ask p.1 p.2) (s, t)

theorem behEqNow {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {s t : S} (h : BehEq U s t) : ContextEq U.ask s t :=
  (bestSoundFor (syncUnitStep U) (fun p => ContextEq U.ask p.1 p.2)).2 (s, t) h

theorem behEqStep {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {s t : S} (h : BehEq U s t) (op : UnitOp I) :
    BehEq U (U.applyOp op s) (U.applyOp op t) :=
  (bestSoundFor (syncUnitStep U) (fun p => ContextEq U.ask p.1 p.2)).1 (s, t) h
    (U.applyOp op s, U.applyOp op t) ⟨op, rfl⟩

theorem behEqAdd {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {s t : S} (h : BehEq U s t) (i : I) :
    BehEq U (U.addAct i s) (U.addAct i t) :=
  behEqStep h (.add i)

theorem behEqRemove {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {s t : S} (h : BehEq U s t) :
    BehEq U (U.removeAct s) (U.removeAct t) :=
  behEqStep h .remove

/-- Coinduction principle for `BehEq` directly on state pairs. -/
theorem behEqOfClosed {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (R : S → S → Prop)
    (hNow : ∀ x y, R x y → ContextEq U.ask x y)
    (hNext : ∀ x y, R x y → ∀ op, R (U.applyOp op x) (U.applyOp op y))
    {s t : S} (hR : R s t) : BehEq U s t :=
  have hSound : SoundFor (syncUnitStep U) (fun p => R p.1 p.2)
      (fun p => ContextEq U.ask p.1 p.2) :=
    ⟨fun p hp _ hStep =>
      match hStep with
      | ⟨op, hEq⟩ => Eq.subst (motive := fun r => R r.1 r.2) hEq.symm (hNext p.1 p.2 hp op),
     fun p hp => hNow p.1 p.2 hp⟩
  hSound.withinBest (s, t) hR

theorem behEqRefl {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (s : S) : BehEq U s s :=
  behEqOfClosed U Eq
    (fun _ _ hEq c => Eq.subst (motive := fun z => U.ask c _ ↔ U.ask c z) hEq Iff.rfl)
    (fun _ _ hEq op => congrArg (U.applyOp op) hEq)
    rfl

theorem behEqOfEq {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) {s t : S} (h : s = t) : BehEq U s t :=
  Eq.subst (motive := fun z => BehEq U s z) h (behEqRefl U s)

theorem behEqSymm {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {s t : S} (h : BehEq U s t) : BehEq U t s :=
  behEqOfClosed U (fun x y => BehEq U y x)
    (fun _ _ hxy c => (behEqNow hxy c).symm)
    (fun _ _ hxy op => behEqStep hxy op)
    h

theorem behEqTrans {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {s t r : S}
    (h₁ : BehEq U s t) (h₂ : BehEq U t r) : BehEq U s r :=
  behEqOfClosed U (fun x z => ∃ y, BehEq U x y ∧ BehEq U y z)
    (fun _ _ ⟨_, hxy, hyz⟩ c => (behEqNow hxy c).trans (behEqNow hyz c))
    (fun _ _ ⟨y, hxy, hyz⟩ op => ⟨U.applyOp op y, behEqStep hxy op, behEqStep hyz op⟩)
    ⟨t, h₁, h₂⟩

/-- One-step operator for states reachable from `empty` via `addAct` alone. -/
def addReachOp {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (K : S → Prop) (s : S) : Prop :=
  s = U.empty ∨ ∃ i x, K x ∧ s = U.addAct i x

theorem addReachOpMono {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : MonotoneOp (addReachOp U) :=
  fun _ _ hSub _ h =>
    match h with
    | .inl hE => .inl hE
    | .inr ⟨i, x, hx, hEq⟩ => .inr ⟨i, x, hSub x hx, hEq⟩

/-- States reachable from `empty` by repeated `addAct` steps. -/
def AddReach {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : S → Prop :=
  Lfp (addReachOp U)

theorem addReachEmpty {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : AddReach U U.empty :=
  lfpPrefixed (addReachOpMono U) U.empty (.inl rfl)

theorem addReachAdd {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (i : I) {x : S} (hx : AddReach U x) :
    AddReach U (U.addAct i x) :=
  lfpPrefixed (addReachOpMono U) (U.addAct i x) (.inr ⟨i, x, hx, rfl⟩)

/-- One-step operator for states reachable from `empty` via both `addAct` and `removeAct`. -/
def reachAllOp {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (K : S → Prop) (s : S) : Prop :=
  s = U.empty ∨ (∃ i x, K x ∧ s = U.addAct i x) ∨ (∃ x, K x ∧ s = U.removeAct x)

theorem reachAllOpMono {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : MonotoneOp (reachAllOp U) :=
  fun _ _ hSub _ h =>
    match h with
    | .inl hE => .inl hE
    | .inr (.inl ⟨i, x, hx, hEq⟩) => .inr (.inl ⟨i, x, hSub x hx, hEq⟩)
    | .inr (.inr ⟨x, hx, hEq⟩) => .inr (.inr ⟨x, hSub x hx, hEq⟩)

/-- States reachable from `empty` under *both* `addAct` and `removeAct`. -/
def ReachAll {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : S → Prop :=
  Lfp (reachAllOp U)

theorem reachAllEmpty {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : ReachAll U U.empty :=
  lfpPrefixed (reachAllOpMono U) U.empty (.inl rfl)

theorem reachAllAdd {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (i : I) {x : S} (hx : ReachAll U x) :
    ReachAll U (U.addAct i x) :=
  lfpPrefixed (reachAllOpMono U) (U.addAct i x) (.inr (.inl ⟨i, x, hx, rfl⟩))

theorem reachAllRemove {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {x : S} (hx : ReachAll U x) :
    ReachAll U (U.removeAct x) :=
  lfpPrefixed (reachAllOpMono U) (U.removeAct x) (.inr (.inr ⟨x, hx, rfl⟩))

theorem addReachToReachAll {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {x : S} (hx : AddReach U x) : ReachAll U x :=
  lfpLeast (fun _ h =>
    match h with
    | .inl hE => Eq.subst (motive := ReachAll U) hE.symm (reachAllEmpty U)
    | .inr ⟨i, _, hy, hEq⟩ => Eq.subst (motive := ReachAll U) hEq.symm (reachAllAdd i hy))
    x hx

/-- Derived operational properties characterizing unit-indistinguishable counting systems. -/
def SameUnit {S : Type u} {I : Type v} {C : Type w} (U : UnitSystem S I C) : Prop :=
  ∀ i j x, AddReach U x → BehEq U (U.addAct i x) (U.addAct j x)

def UnitRetrievable {S : Type u} {I : Type v} {C : Type w} (U : UnitSystem S I C) : Prop :=
  ∀ i x, AddReach U x → BehEq U (U.removeAct (U.addAct i x)) x

def EmptySeparated {S : Type u} {I : Type v} {C : Type w} (U : UnitSystem S I C) : Prop :=
  ∀ i x, AddReach U x → ¬ BehEq U (U.addAct i x) U.empty

/-- Four local operational laws from which `SameUnit` is *derived* (not assumed). -/
structure LocalOpLaws {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (isEmpty : S → Prop) : Prop where
  emptyIsEmpty : isEmpty U.empty
  addNotEmpty : ∀ i x, ¬ isEmpty (U.addAct i x)
  askFactors : ∀ c s t, (isEmpty s ↔ isEmpty t) → (U.ask c s ↔ U.ask c t)
  removeAdd : ∀ i x, U.removeAct (U.addAct i x) = x
  removeEmpty : U.removeAct U.empty = U.empty

/-- Synchronous generative pair operator allowing *different* tags on left and right. -/
def syncGenOp {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (K : S × S → Prop) (p : S × S) : Prop :=
  (p.1 = U.empty ∧ p.2 = U.empty) ∨
  ∃ i j x y, K (x, y) ∧ p.1 = U.addAct i x ∧ p.2 = U.addAct j y

theorem syncGenOpMono {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : MonotoneOp (syncGenOp U) :=
  fun _ _ hSub _ h =>
    match h with
    | .inl hE => .inl hE
    | .inr ⟨i, j, x, y, hxy, h1, h2⟩ => .inr ⟨i, j, x, y, hSub (x, y) hxy, h1, h2⟩

/-- Least synchronous generative pair relation allowing independent tags on the two sides. -/
def SyncGen {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : S × S → Prop :=
  Lfp (syncGenOp U)

theorem syncGenEmpty {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) : SyncGen U (U.empty, U.empty) :=
  lfpPrefixed (syncGenOpMono U) (U.empty, U.empty) (.inl ⟨rfl, rfl⟩)

theorem syncGenAdd {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (i j : I) {x y : S} (h : SyncGen U (x, y)) :
    SyncGen U (U.addAct i x, U.addAct j y) :=
  lfpPrefixed (syncGenOpMono U) (U.addAct i x, U.addAct j y) (.inr ⟨i, j, x, y, h, rfl, rfl⟩)

theorem addReachDiagSyncGen {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {x : S} (hx : AddReach U x) : SyncGen U (x, x) :=
  lfpLeast (fun _ h =>
    match h with
    | .inl hE => Eq.subst (motive := fun z => SyncGen U (z, z)) hE.symm (syncGenEmpty U)
    | .inr ⟨i, _, hy, hEq⟩ =>
      Eq.subst (motive := fun z => SyncGen U (z, z)) hEq.symm (syncGenAdd i i hy))
    x hx

/-- `SyncGen U` is `SoundFor` current question agreement under synchronous same-operation steps. -/
theorem syncGenSoundFor {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {isEmpty : S → Prop} (hLaws : LocalOpLaws U isEmpty) :
    SoundFor (syncUnitStep U) (SyncGen U) (fun p => ContextEq U.ask p.1 p.2) :=
  ⟨fun p hp _ hStep =>
    match hStep with
    | ⟨.add k, hEq⟩ =>
      Eq.subst (motive := SyncGen U) hEq.symm (syncGenAdd k k hp)
    | ⟨.remove, hEq⟩ =>
      Eq.subst (motive := SyncGen U) hEq.symm <|
        match lfpPostfixed (syncGenOpMono U) p hp with
        | .inl ⟨h1, h2⟩ =>
          Eq.subst (motive := fun z => SyncGen U (U.removeAct z, U.removeAct p.2)) h1.symm <|
            Eq.subst (motive := fun z => SyncGen U (U.removeAct U.empty, U.removeAct z)) h2.symm <|
              Eq.subst (motive := fun z => SyncGen U (z, z)) hLaws.removeEmpty.symm (syncGenEmpty U)
        | .inr ⟨i, j, x, y, hxy, h1, h2⟩ =>
          Eq.subst (motive := fun z => SyncGen U (U.removeAct z, U.removeAct p.2)) h1.symm <|
            Eq.subst (motive := fun z => SyncGen U (U.removeAct (U.addAct i x), U.removeAct z)) h2.symm <|
              Eq.subst (motive := fun z => SyncGen U (z, U.removeAct (U.addAct j y))) (hLaws.removeAdd i x).symm <|
                Eq.subst (motive := fun z => SyncGen U (x, z)) (hLaws.removeAdd j y).symm hxy,
   fun p hp c =>
    match lfpPostfixed (syncGenOpMono U) p hp with
    | .inl ⟨h1, h2⟩ =>
      hLaws.askFactors c p.1 p.2
        ⟨fun _ => Eq.subst (motive := isEmpty) h2.symm hLaws.emptyIsEmpty,
         fun _ => Eq.subst (motive := isEmpty) h1.symm hLaws.emptyIsEmpty⟩
    | .inr ⟨i, j, x, y, _, h1, h2⟩ =>
      hLaws.askFactors c p.1 p.2
        ⟨fun h => False.elim (hLaws.addNotEmpty i x (Eq.subst (motive := isEmpty) h1 h)),
         fun h => False.elim (hLaws.addNotEmpty j y (Eq.subst (motive := isEmpty) h2 h))⟩⟩

/-- **Flagship (§1):** Local operational laws *derive* `SameUnit` via `SoundFor.withinBest`. -/
theorem sameUnitOfLocalOpLaws {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {isEmpty : S → Prop} (hLaws : LocalOpLaws U isEmpty) :
    SameUnit U :=
  fun i j x hx =>
    (syncGenSoundFor hLaws).withinBest (U.addAct i x, U.addAct j x)
      (syncGenAdd i j (addReachDiagSyncGen hx))

theorem unitRetrievableOfLocalOpLaws {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {isEmpty : S → Prop} (hLaws : LocalOpLaws U isEmpty) :
    UnitRetrievable U :=
  fun i x _ => behEqOfEq U (hLaws.removeAdd i x)

theorem removeEmptyBehEqOfLocalOpLaws {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {isEmpty : S → Prop} (hLaws : LocalOpLaws U isEmpty) :
    BehEq U (U.removeAct U.empty) U.empty :=
  behEqOfEq U hLaws.removeEmpty

theorem emptySeparatedOfLocalOpLaws {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {isEmpty : S → Prop} (hLaws : LocalOpLaws U isEmpty)
    (cEmpty : C) (hObs : ∀ s, U.ask cEmpty s ↔ isEmpty s) :
    EmptySeparated U :=
  fun i x _ hEq =>
    hLaws.addNotEmpty i x ((hObs (U.addAct i x)).mp ((behEqNow hEq cEmpty).mpr ((hObs U.empty).mpr hLaws.emptyIsEmpty)))

theorem reachAllToAddReachOfLocalOpLaws {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {isEmpty : S → Prop} (hLaws : LocalOpLaws U isEmpty)
    {s : S} (hs : ReachAll U s) : AddReach U s :=
  lfpLeast (fun _ h =>
    match h with
    | .inl hE => Eq.subst (motive := AddReach U) hE.symm (addReachEmpty U)
    | .inr (.inl ⟨i, _, hx, hEq⟩) => Eq.subst (motive := AddReach U) hEq.symm (addReachAdd i hx)
    | .inr (.inr ⟨y, hy, hEq⟩) =>
      Eq.subst (motive := AddReach U) hEq.symm <|
        match lfpPostfixed (addReachOpMono U) y hy with
        | .inl hE =>
          Eq.subst (motive := fun z => AddReach U (U.removeAct z)) hE.symm <|
            Eq.subst (motive := AddReach U) hLaws.removeEmpty.symm (addReachEmpty U)
        | .inr ⟨i, x, hx, hEqY⟩ =>
          Eq.subst (motive := fun z => AddReach U (U.removeAct z)) hEqY.symm <|
            Eq.subst (motive := AddReach U) (hLaws.removeAdd i x).symm hx)
    s hs

/-- Adding a single tag-reading question breaks `SameUnit`. -/
theorem tagQuestionBreaksSameUnit {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} {i j : I} {c : C}
    (hi : U.ask c (U.addAct i U.empty)) (hj : ¬ U.ask c (U.addAct j U.empty)) :
    ¬ SameUnit U :=
  fun hSame => hj ((behEqNow (hSame i j U.empty (addReachEmpty U)) c).mp hi)

/-! ## §2. Constructive `InitialUnfolding` (Lawvere NNO) & Honest 3-Part `Lfp` Split -/

/-- Constructive Lawvere natural-number-object signature in universe `u`
(pointwise uniqueness, zero `Nat`, zero `funext`). -/
structure InitialUnfolding (A : Type u) where
  zero : A
  step : A → A
  fold : ∀ {B : Type u}, B → (B → B) → A → B
  foldZero : ∀ {B : Type u} (b : B) (t : B → B), fold b t zero = b
  foldStep : ∀ {B : Type u} (b : B) (t : B → B) (x : A),
    fold b t (step x) = t (fold b t x)
  foldUnique : ∀ {B : Type u} (b : B) (t : B → B) (f : A → B),
    f zero = b → (∀ x, f (step x) = t (f x)) → ∀ x, f x = fold b t x

namespace InitialUnfolding

/-- Induction principle derived purely from `InitialUnfolding` via `{a : A // P a}`. -/
theorem induct {A : Type u} (N : InitialUnfolding A) (P : A → Prop)
    (hZero : P N.zero) (hStep : ∀ x, P x → P (N.step x)) (x : A) : P x :=
  let g : A → {a : A // P a} :=
    N.fold ⟨N.zero, hZero⟩ (fun p => ⟨N.step p.1, hStep p.1 p.2⟩)
  have hProj : ∀ a, (g a).1 = N.fold N.zero N.step a :=
    N.foldUnique N.zero N.step (fun a => (g a).1)
      (congrArg Subtype.val (N.foldZero ⟨N.zero, hZero⟩ (fun p => ⟨N.step p.1, hStep p.1 p.2⟩)))
      (fun a => congrArg Subtype.val (N.foldStep ⟨N.zero, hZero⟩ (fun p => ⟨N.step p.1, hStep p.1 p.2⟩) a))
  have hId : ∀ a, a = N.fold N.zero N.step a :=
    N.foldUnique N.zero N.step id rfl (fun _ => rfl)
  Eq.subst (motive := P) ((hProj x).trans (hId x).symm) (g x).2

/-- `step x ≠ zero` proved via `ULift Bool` without `propext`. -/
theorem stepNeZero {A : Type u} (N : InitialUnfolding A) (x : A) : N.step x ≠ N.zero :=
  let isZero : A → ULift.{u} Bool := N.fold (ULift.up true) (fun _ => ULift.up false)
  fun hEq =>
    have hBool : false = true :=
      congrArg ULift.down <|
        (N.foldStep (ULift.up true) (fun _ => ULift.up false) x).symm.trans <|
          (congrArg isZero hEq).trans (N.foldZero (ULift.up true) (fun _ => ULift.up false))
    Eq.subst (motive := fun b => Bool.casesOn b False True) hBool.symm trivial

/-- Reconstruct an element from its optional predecessor. -/
def reconstruct {A : Type u} (N : InitialUnfolding A) : Option A → A
  | none => N.zero
  | some a => N.step a

/-- Constructive predecessor derived from `fold` on `Option A`. -/
def predOpt {A : Type u} (N : InitialUnfolding A) : A → Option A :=
  N.fold none (fun o => some (N.reconstruct o))

theorem predOptZero {A : Type u} (N : InitialUnfolding A) : N.predOpt N.zero = none :=
  N.foldZero none (fun o => some (N.reconstruct o))

theorem reconstructPredOpt {A : Type u} (N : InitialUnfolding A) :
    ∀ x, N.reconstruct (N.predOpt x) = x :=
  N.induct (fun x => N.reconstruct (N.predOpt x) = x)
    (congrArg N.reconstruct N.predOptZero)
    (fun x ih =>
      (congrArg N.reconstruct (N.foldStep none (fun o => some (N.reconstruct o)) x)).trans
        (congrArg N.step ih))

theorem predOptStep {A : Type u} (N : InitialUnfolding A) (x : A) :
    N.predOpt (N.step x) = some x :=
  (N.foldStep none (fun o => some (N.reconstruct o)) x).trans
    (congrArg some (N.reconstructPredOpt x))

/-- Injectivity of `step` via `predOpt` (zero `Option.some.injEq` / zero `propext`). -/
theorem stepInj {A : Type u} (N : InitialUnfolding A) {x y : A} (h : N.step x = N.step y) :
    x = y :=
  let unwrap : Option A → A
    | none => x
    | some a => a
  congrArg unwrap ((N.predOptStep x).symm.trans ((congrArg N.predOpt h).trans (N.predOptStep y)))

theorem casesDecomp {A : Type u} (N : InitialUnfolding A) :
    ∀ x, x = N.zero ∨ ∃ y, x = N.step y :=
  N.induct (fun x => x = N.zero ∨ ∃ y, x = N.step y)
    (.inl rfl)
    (fun y _ => .inr ⟨y, rfl⟩)

/-- Unique pointwise isomorphism between any two `InitialUnfolding` structures in universe `u`. -/
structure Iso {A B : Type u} (N : InitialUnfolding A) (M : InitialUnfolding B) where
  toFun : A → B
  invFun : B → A
  mapZero : toFun N.zero = M.zero
  mapStep : ∀ x, toFun (N.step x) = M.step (toFun x)
  leftInv : ∀ x, invFun (toFun x) = x
  rightInv : ∀ y, toFun (invFun y) = y
  toUnique : ∀ f : A → B, f N.zero = M.zero → (∀ x, f (N.step x) = M.step (f x)) →
    ∀ x, f x = toFun x

def uniqueIso {A B : Type u} (N : InitialUnfolding A) (M : InitialUnfolding B) : Iso N M :=
  let f : A → B := N.fold M.zero M.step
  let g : B → A := M.fold N.zero N.step
  { toFun := f
    invFun := g
    mapZero := N.foldZero M.zero M.step
    mapStep := N.foldStep M.zero M.step
    leftInv := fun x =>
      (N.foldUnique N.zero N.step (fun a => g (f a))
        ((congrArg g (N.foldZero M.zero M.step)).trans (M.foldZero N.zero N.step))
        (fun a => (congrArg g (N.foldStep M.zero M.step a)).trans (M.foldStep N.zero N.step (f a))) x).trans
        (N.foldUnique N.zero N.step id rfl (fun _ => rfl) x).symm
    rightInv := fun y =>
      (M.foldUnique M.zero M.step (fun b => f (g b))
        ((congrArg f (M.foldZero N.zero N.step)).trans (N.foldZero M.zero M.step))
        (fun b => (congrArg f (M.foldStep N.zero N.step b)).trans (N.foldStep M.zero M.step (g b))) y).trans
        (M.foldUnique M.zero M.step id rfl (fun _ => rfl) y).symm
    toUnique := N.foldUnique M.zero M.step }

end InitialUnfolding

/-! ### Honest 3-Part `Lfp` Split (no false `InitialUnfolding ↔ Lfp`) -/

def lfpGenOp {A : Type u} (z : A) (s : A → A) (K : A → Prop) (a : A) : Prop :=
  a = z ∨ ∃ x, K x ∧ a = s x

theorem lfpGenOpMono {A : Type u} (z : A) (s : A → A) : MonotoneOp (lfpGenOp z s) :=
  fun _ _ hSub _ h =>
    match h with
    | .inl hE => .inl hE
    | .inr ⟨x, hx, hEq⟩ => .inr ⟨x, hSub x hx, hEq⟩

/-- `NoJunk`: every element of `A` lies in the least fixed point generated by `z` and `s`. -/
def LfpGenerated {A : Type u} (z : A) (s : A → A) : Prop :=
  ∀ a, Lfp (lfpGenOp z s) a

def relRecOp {A : Type u} {B : Type v} (z : A) (s : A → A) (b : B) (t : B → B)
    (R : A × B → Prop) (p : A × B) : Prop :=
  (p.1 = z ∧ p.2 = b) ∨ ∃ x u, R (x, u) ∧ p.1 = s x ∧ p.2 = t u

theorem relRecOpMono {A : Type u} {B : Type v} (z : A) (s : A → A) (b : B) (t : B → B) :
    MonotoneOp (relRecOp z s b t) :=
  fun _ _ hSub _ h =>
    match h with
    | .inl hE => .inl hE
    | .inr ⟨x, u, hxu, h1, h2⟩ => .inr ⟨x, u, hSub (x, u) hxu, h1, h2⟩

/-- Relational recursion graph in `Prop` (no `Classical.choice`, no data-level `fold`). -/
def RelRec {A : Type u} {B : Type v} (z : A) (s : A → A) (b : B) (t : B → B)
    (a : A) (y : B) : Prop :=
  Lfp (relRecOp z s b t) (a, y)

/-- **Split Part 1:** `InitialUnfolding` implies `Lfp` generation plus `stepNeZero` and `stepInj`. -/
theorem initialImpliesLfpGenerated {A : Type u} (N : InitialUnfolding A) :
    LfpGenerated N.zero N.step ∧
    (∀ x, N.step x ≠ N.zero) ∧
    (∀ x y, N.step x = N.step y → x = y) :=
  ⟨N.induct (Lfp (lfpGenOp N.zero N.step))
      (lfpPrefixed (lfpGenOpMono N.zero N.step) N.zero (.inl rfl))
      (fun x hx => lfpPrefixed (lfpGenOpMono N.zero N.step) (N.step x) (.inr ⟨x, hx, rfl⟩)),
   N.stepNeZero,
   fun _ _ h => N.stepInj h⟩

/-- **Split Part 2:** `Lfp` generation plus separation yields unique relational recursion in `Prop`
without `Classical.choice` or computable predecessor. -/
theorem lfpGenSepImpliesUniqueRelRec {A : Type u} {B : Type v}
    (z : A) (s : A → A) (b : B) (t : B → B)
    (hGen : LfpGenerated z s)
    (hNe : ∀ x, s x ≠ z)
    (hInj : ∀ x y, s x = s y → x = y) :
    ∀ a, ∃ y, RelRec z s b t a y ∧ ∀ y', RelRec z s b t a y' → y' = y :=
  fun a =>
    lfpLeast (fun _ h =>
      match h with
      | .inl hEq =>
        Eq.subst (motive := fun w => ∃ y, RelRec z s b t w y ∧ ∀ y', RelRec z s b t w y' → y' = y)
          hEq.symm
          ⟨b,
           lfpPrefixed (relRecOpMono z s b t) (z, b) (.inl ⟨rfl, rfl⟩),
           fun y' hy' =>
             match lfpPostfixed (relRecOpMono z s b t) (z, y') hy' with
             | .inl ⟨_, hy⟩ => hy
             | .inr ⟨x, _, _, hzx, _⟩ => False.elim (hNe x hzx.symm)⟩
      | .inr ⟨x, ⟨y, hxy, hUniq⟩, hEq⟩ =>
        Eq.subst (motive := fun w => ∃ y, RelRec z s b t w y ∧ ∀ y', RelRec z s b t w y' → y' = y)
          hEq.symm
          ⟨t y,
           lfpPrefixed (relRecOpMono z s b t) (s x, t y) (.inr ⟨x, y, hxy, rfl, rfl⟩),
           fun y' hy' =>
             match lfpPostfixed (relRecOpMono z s b t) (s x, y') hy' with
             | .inl ⟨hxz, _⟩ => False.elim (hNe x hxz)
             | .inr ⟨x', u, hxu, hsEq, hyEq⟩ =>
               have hxEq : x' = x := hInj x' x hsEq.symm
               have hxu' : RelRec z s b t x u :=
                 Eq.subst (motive := fun w => RelRec z s b t w u) hxEq hxu
               hyEq.trans (congrArg t (hUniq u hxu'))⟩)
      a (hGen a)

/-- Computable predecessor decomposition with accessibility proof: the exact data-level
ingredient that upgrades relational recursion (`Prop`) to Lawvere `fold` (`Type u`). -/
structure ComputableDecomp (A : Type u) where
  zero : A
  step : A → A
  predOpt : A → Option A
  predZero : predOpt zero = none
  predStep : ∀ x, predOpt (step x) = some x
  noneEqZero : ∀ a, predOpt a = none → a = zero
  someEqStep : ∀ a x, predOpt a = some x → a = step x
  acc : ∀ a, Acc (fun x y => predOpt y = some x) a

/-- **Split Part 3:** Computable decomposition constructs a full `InitialUnfolding` in `Type u`. -/
def initialOfComputableDecomp {A : Type u} (D : ComputableDecomp A) : InitialUnfolding A :=
  let foldFn : ∀ {B : Type u}, B → (B → B) → A → B := fun {B} b t =>
    @WellFounded.fix A (fun _ => B) (fun x y => D.predOpt y = some x) ⟨D.acc⟩
      (fun a rec =>
        match h : D.predOpt a with
        | none => b
        | some x => t (rec x h))
  have foldUnfold : ∀ {B : Type u} (b : B) (t : B → B) (a : A),
      foldFn b t a =
        match D.predOpt a with
        | none => b
        | some x => t (foldFn b t x) := by
    intro B b t a
    change WellFounded.fix _ _ a = _
    rw [WellFounded.fix_eq]
    cases h : D.predOpt a with
    | none => rfl
    | some x => rfl
  { zero := D.zero
    step := D.step
    fold := foldFn
    foldZero := fun {_} b t =>
      (foldUnfold b t D.zero).trans (by rw [D.predZero])
    foldStep := fun {_} b t x =>
      (foldUnfold b t (D.step x)).trans (by rw [D.predStep x])
    foldUnique := fun {_} b t f h0 hs a =>
      Acc.rec (motive := fun w _ => f w = foldFn b t w)
        (fun w _ ih =>
          match h : D.predOpt w with
          | none =>
            have hw : w = D.zero := D.noneEqZero w h
            (congrArg f hw).trans
              (h0.trans ((foldUnfold b t w).trans (by rw [h])).symm)
          | some x =>
            have hw : w = D.step x := D.someEqStep w x h
            (congrArg f hw).trans
              ((hs x).trans
                ((congrArg t (ih x h)).trans
                  ((foldUnfold b t w).trans (by rw [h])).symm)))
        (D.acc a) }

/-- Converse of Split Part 3: every `InitialUnfolding` realizes a `ComputableDecomp`. -/
def initialImpliesComputableDecomp {A : Type u} (N : InitialUnfolding A) : ComputableDecomp A where
  zero := N.zero
  step := N.step
  predOpt := N.predOpt
  predZero := N.predOptZero
  predStep := N.predOptStep
  noneEqZero := fun a h =>
    (N.reconstructPredOpt a).symm.trans (congrArg N.reconstruct h)
  someEqStep := fun a _ h =>
    (N.reconstructPredOpt a).symm.trans (congrArg N.reconstruct h)
  acc := N.induct (Acc (fun x y => N.predOpt y = some x))
    (Acc.intro N.zero fun _ h =>
      let isSome : Option A → Prop
        | none => False
        | some _ => True
      False.elim (Eq.subst (motive := isSome) (h.symm.trans N.predOptZero) trivial))
    (fun y ih =>
      Acc.intro (N.step y) fun x h =>
        let unwrap : Option A → A
          | none => x
          | some w => w
        have hEq : x = y :=
          congrArg unwrap (h.symm.trans (N.predOptStep y))
        Eq.subst (motive := fun w => Acc (fun u v => N.predOpt v = some u) w) hEq.symm ih)

/-! ### Lean Arithmetic, OrderedScale, Cancellation Distinction & Endomorphisms -/

namespace InitialUnfolding

def one {A : Type u} (N : InitialUnfolding A) : A := N.step N.zero

def add {A : Type u} (N : InitialUnfolding A) (x y : A) : A := N.fold x N.step y

def mul {A : Type u} (N : InitialUnfolding A) (x y : A) : A := N.fold N.zero (N.add x) y

def le {A : Type u} (N : InitialUnfolding A) (x y : A) : Prop := ∃ k, N.add x k = y

theorem addZeroRight {A : Type u} (N : InitialUnfolding A) (x : A) :
    N.add x N.zero = x :=
  N.foldZero x N.step

theorem addStepRight {A : Type u} (N : InitialUnfolding A) (x y : A) :
    N.add x (N.step y) = N.step (N.add x y) :=
  N.foldStep x N.step y

theorem addZeroLeft {A : Type u} (N : InitialUnfolding A) :
    ∀ y, N.add N.zero y = y :=
  N.induct (fun y => N.add N.zero y = y)
    (N.addZeroRight N.zero)
    (fun y ih => (N.addStepRight N.zero y).trans (congrArg N.step ih))

theorem addStepLeft {A : Type u} (N : InitialUnfolding A) (x : A) :
    ∀ y, N.add (N.step x) y = N.step (N.add x y) :=
  N.induct (fun y => N.add (N.step x) y = N.step (N.add x y))
    ((N.addZeroRight (N.step x)).trans (congrArg N.step (N.addZeroRight x).symm))
    (fun y ih => (N.addStepRight (N.step x) y).trans
      ((congrArg N.step ih).trans (congrArg N.step (N.addStepRight x y).symm)))

theorem addAssoc {A : Type u} (N : InitialUnfolding A) (x y : A) :
    ∀ z, N.add (N.add x y) z = N.add x (N.add y z) :=
  N.induct (fun z => N.add (N.add x y) z = N.add x (N.add y z))
    ((N.addZeroRight (N.add x y)).trans (congrArg (N.add x) (N.addZeroRight y).symm))
    (fun z ih => (N.addStepRight (N.add x y) z).trans
      ((congrArg N.step ih).trans
        ((N.addStepRight x (N.add y z)).symm.trans
          (congrArg (N.add x) (N.addStepRight y z).symm))))

theorem addComm {A : Type u} (N : InitialUnfolding A) (x : A) :
    ∀ y, N.add x y = N.add y x :=
  N.induct (fun y => N.add x y = N.add y x)
    ((N.addZeroRight x).trans (N.addZeroLeft x).symm)
    (fun y ih => (N.addStepRight x y).trans
      ((congrArg N.step ih).trans (N.addStepLeft y x).symm))

theorem addEqZero {A : Type u} (N : InitialUnfolding A) (x : A) :
    ∀ y, N.add x y = N.zero → x = N.zero ∧ y = N.zero :=
  N.induct (fun y => N.add x y = N.zero → x = N.zero ∧ y = N.zero)
    (fun h => ⟨(N.addZeroRight x).symm.trans h, rfl⟩)
    (fun y _ h => False.elim (N.stepNeZero (N.add x y) ((N.addStepRight x y).symm.trans h)))

/-- Equality-cancellation on the right (`a + c = b + c → a = b`), distinct from
`Dao.Core.Dissipation.OrderedScale.RightCancellative` (order-cancellation `a + c ≤ b + c → a ≤ b`). -/
theorem addEqRightCancel {A : Type u} (N : InitialUnfolding A) {x y : A} :
    ∀ {z}, N.add x z = N.add y z → x = y :=
  fun {z} =>
    N.induct (fun z => N.add x z = N.add y z → x = y)
      (fun h => (N.addZeroRight x).symm.trans (h.trans (N.addZeroRight y)))
      (fun z ih h => ih (N.stepInj ((N.addStepRight x z).symm.trans (h.trans (N.addStepRight y z)))))
      z

theorem addEqLeftCancel {A : Type u} (N : InitialUnfolding A) {x y z : A}
    (h : N.add z x = N.add z y) : x = y :=
  N.addEqRightCancel ((N.addComm x z).trans (h.trans (N.addComm z y)))

theorem leRefl {A : Type u} (N : InitialUnfolding A) (x : A) : N.le x x :=
  ⟨N.zero, N.addZeroRight x⟩

theorem leTrans {A : Type u} (N : InitialUnfolding A) {x y z : A}
    (h₁ : N.le x y) (h₂ : N.le y z) : N.le x z :=
  match h₁, h₂ with
  | ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩ =>
    ⟨N.add k₁ k₂, (N.addAssoc x k₁ k₂).symm.trans ((congrArg (fun w => N.add w k₂) hk₁).trans hk₂)⟩

theorem addLeAdd {A : Type u} (N : InitialUnfolding A) {a b c d : A}
    (h₁ : N.le a b) (h₂ : N.le c d) : N.le (N.add a c) (N.add b d) :=
  match h₁, h₂ with
  | ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩ =>
    ⟨N.add k₁ k₂,
      calc N.add (N.add a c) (N.add k₁ k₂)
          = N.add a (N.add c (N.add k₁ k₂)) := N.addAssoc a c (N.add k₁ k₂)
        _ = N.add a (N.add (N.add c k₁) k₂) := congrArg (N.add a) (N.addAssoc c k₁ k₂).symm
        _ = N.add a (N.add (N.add k₁ c) k₂) := congrArg (fun w => N.add a (N.add w k₂)) (N.addComm c k₁)
        _ = N.add a (N.add k₁ (N.add c k₂)) := congrArg (N.add a) (N.addAssoc k₁ c k₂)
        _ = N.add (N.add a k₁) (N.add c k₂) := (N.addAssoc a k₁ (N.add c k₂)).symm
        _ = N.add b d := (congrArg (fun w => N.add w (N.add c k₂)) hk₁).trans (congrArg (N.add b) hk₂)⟩

theorem leAntisymm {A : Type u} (N : InitialUnfolding A) {x y : A}
    (h₁ : N.le x y) (h₂ : N.le y x) : x = y :=
  match h₁, h₂ with
  | ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩ =>
    have hSum : N.add x (N.add k₁ k₂) = N.add x N.zero :=
      (N.addAssoc x k₁ k₂).symm.trans
        ((congrArg (fun w => N.add w k₂) hk₁).trans (hk₂.trans (N.addZeroRight x).symm))
    have hkZero : k₁ = N.zero := (N.addEqZero k₁ k₂ (N.addEqLeftCancel hSum)).1
    (N.addZeroRight x).symm.trans ((congrArg (N.add x) hkZero.symm).trans hk₁)

/-- Canonical `OrderedScale` induced by any `InitialUnfolding`. -/
def toOrderedScale {A : Type u} (N : InitialUnfolding A) : OrderedScale A where
  zero := N.zero
  add := N.add
  le := N.le
  leRefl := N.leRefl
  leTrans := fun h₁ h₂ => N.leTrans h₁ h₂
  zeroAdd := N.addZeroLeft
  addZero := N.addZeroRight
  addLeAdd := fun h₁ h₂ => N.addLeAdd h₁ h₂

/-- Four-term interchange via `OrderedScale.interchangeIffCommAssoc`. -/
theorem toOrderedScaleInterchange {A : Type u} (N : InitialUnfolding A) :
    Interchange N.toOrderedScale :=
  (OrderedScale.interchangeIffCommAssoc N.toOrderedScale).mpr ⟨N.addComm, N.addAssoc⟩

/-- Order-cancellation (`a + c ≤ b + c → a ≤ b`), proved from `addEqRightCancel` and
kept distinct from equality-cancellation. -/
theorem toOrderedScaleRightCancellative {A : Type u} (N : InitialUnfolding A) :
    RightCancellative N.toOrderedScale :=
  fun {a b c} h =>
    match h with
    | ⟨k, hk⟩ =>
      have hRearr : N.add (N.add a k) c = N.add b c :=
        calc N.add (N.add a k) c
            = N.add a (N.add k c) := N.addAssoc a k c
          _ = N.add a (N.add c k) := congrArg (N.add a) (N.addComm k c)
          _ = N.add (N.add a c) k := (N.addAssoc a c k).symm
          _ = N.add b c := hk
      ⟨k, N.addEqRightCancel hRearr⟩

theorem mulZeroRight {A : Type u} (N : InitialUnfolding A) (x : A) :
    N.mul x N.zero = N.zero :=
  N.foldZero N.zero (N.add x)

theorem mulStepRight {A : Type u} (N : InitialUnfolding A) (x y : A) :
    N.mul x (N.step y) = N.add x (N.mul x y) :=
  N.foldStep N.zero (N.add x) y

theorem mulZeroLeft {A : Type u} (N : InitialUnfolding A) :
    ∀ y, N.mul N.zero y = N.zero :=
  N.induct (fun y => N.mul N.zero y = N.zero)
    (N.mulZeroRight N.zero)
    (fun y ih => (N.mulStepRight N.zero y).trans ((congrArg (N.add N.zero) ih).trans (N.addZeroLeft N.zero)))

theorem mulStepLeft {A : Type u} (N : InitialUnfolding A) (x : A) :
    ∀ y, N.mul (N.step x) y = N.add y (N.mul x y) :=
  N.induct (fun y => N.mul (N.step x) y = N.add y (N.mul x y))
    ((N.mulZeroRight (N.step x)).trans
      ((N.addZeroLeft N.zero).symm.trans (congrArg (N.add N.zero) (N.mulZeroRight x).symm)))
    (fun y ih =>
      calc N.mul (N.step x) (N.step y)
          = N.add (N.step x) (N.mul (N.step x) y) := N.mulStepRight (N.step x) y
        _ = N.step (N.add x (N.add y (N.mul x y))) :=
            (congrArg (N.add (N.step x)) ih).trans (N.addStepLeft x (N.add y (N.mul x y)))
        _ = N.step (N.add (N.add x y) (N.mul x y)) :=
            congrArg N.step (N.addAssoc x y (N.mul x y)).symm
        _ = N.step (N.add (N.add y x) (N.mul x y)) :=
            congrArg (fun w => N.step (N.add w (N.mul x y))) (N.addComm x y)
        _ = N.step (N.add y (N.add x (N.mul x y))) :=
            congrArg N.step (N.addAssoc y x (N.mul x y))
        _ = N.add (N.step y) (N.mul x (N.step y)) :=
            (N.addStepLeft y (N.add x (N.mul x y))).symm.trans
              (congrArg (N.add (N.step y)) (N.mulStepRight x y).symm))

theorem mulComm {A : Type u} (N : InitialUnfolding A) (x : A) :
    ∀ y, N.mul x y = N.mul y x :=
  N.induct (fun y => N.mul x y = N.mul y x)
    ((N.mulZeroRight x).trans (N.mulZeroLeft x).symm)
    (fun y ih => (N.mulStepRight x y).trans
      ((congrArg (N.add x) ih).trans (N.mulStepLeft y x).symm))

theorem mulOneRight {A : Type u} (N : InitialUnfolding A) (x : A) :
    N.mul x N.one = x :=
  (N.mulStepRight x N.zero).trans ((congrArg (N.add x) (N.mulZeroRight x)).trans (N.addZeroRight x))

theorem mulOneLeft {A : Type u} (N : InitialUnfolding A) (x : A) :
    N.mul N.one x = x :=
  (N.mulComm N.one x).trans (N.mulOneRight x)

theorem mulAddRight {A : Type u} (N : InitialUnfolding A) (x y : A) :
    ∀ z, N.mul x (N.add y z) = N.add (N.mul x y) (N.mul x z) :=
  N.induct (fun z => N.mul x (N.add y z) = N.add (N.mul x y) (N.mul x z))
    ((congrArg (N.mul x) (N.addZeroRight y)).trans
      ((N.addZeroRight (N.mul x y)).symm.trans
        (congrArg (N.add (N.mul x y)) (N.mulZeroRight x).symm)))
    (fun z ih =>
      calc N.mul x (N.add y (N.step z))
          = N.add x (N.mul x (N.add y z)) :=
            (congrArg (N.mul x) (N.addStepRight y z)).trans (N.mulStepRight x (N.add y z))
        _ = N.add x (N.add (N.mul x y) (N.mul x z)) := congrArg (N.add x) ih
        _ = N.add (N.add x (N.mul x y)) (N.mul x z) := (N.addAssoc x (N.mul x y) (N.mul x z)).symm
        _ = N.add (N.add (N.mul x y) x) (N.mul x z) :=
            congrArg (fun w => N.add w (N.mul x z)) (N.addComm x (N.mul x y))
        _ = N.add (N.mul x y) (N.add x (N.mul x z)) := N.addAssoc (N.mul x y) x (N.mul x z)
        _ = N.add (N.mul x y) (N.mul x (N.step z)) :=
            congrArg (N.add (N.mul x y)) (N.mulStepRight x z).symm)

theorem mulAssoc {A : Type u} (N : InitialUnfolding A) (x y : A) :
    ∀ z, N.mul (N.mul x y) z = N.mul x (N.mul y z) :=
  N.induct (fun z => N.mul (N.mul x y) z = N.mul x (N.mul y z))
    ((N.mulZeroRight (N.mul x y)).trans
      ((N.mulZeroRight x).symm.trans (congrArg (N.mul x) (N.mulZeroRight y).symm)))
    (fun z ih =>
      calc N.mul (N.mul x y) (N.step z)
          = N.add (N.mul x y) (N.mul (N.mul x y) z) := N.mulStepRight (N.mul x y) z
        _ = N.add (N.mul x y) (N.mul x (N.mul y z)) := congrArg (N.add (N.mul x y)) ih
        _ = N.mul x (N.add y (N.mul y z)) := (N.mulAddRight x y (N.mul y z)).symm
        _ = N.mul x (N.mul y (N.step z)) := congrArg (N.mul x) (N.mulStepRight y z).symm)

/-- Every additive endomorphism on `InitialUnfolding A` is multiplication by its value at `one`. -/
theorem additiveHomEqMulOne {A : Type u} (N : InitialUnfolding A) (f : A → A)
    (hZero : f N.zero = N.zero) (hAdd : ∀ x y, f (N.add x y) = N.add (f x) (f y)) :
    ∀ x, f x = N.mul x (f N.one) :=
  N.induct (fun x => f x = N.mul x (f N.one))
    (hZero.trans (N.mulZeroLeft (f N.one)).symm)
    (fun x ih =>
      have hStepEq : N.step x = N.add x N.one :=
        ((N.addStepRight x N.zero).trans (congrArg N.step (N.addZeroRight x))).symm
      calc f (N.step x)
          = f (N.add x N.one) := congrArg f hStepEq
        _ = N.add (f x) (f N.one) := hAdd x N.one
        _ = N.add (N.mul x (f N.one)) (f N.one) := congrArg (fun w => N.add w (f N.one)) ih
        _ = N.add (f N.one) (N.mul x (f N.one)) := N.addComm (N.mul x (f N.one)) (f N.one)
        _ = N.add (f N.one) (N.mul (f N.one) x) := congrArg (N.add (f N.one)) (N.mulComm x (f N.one))
        _ = N.mul (f N.one) (N.step x) := (N.mulStepRight (f N.one) x).symm
        _ = N.mul (N.step x) (f N.one) := N.mulComm (f N.one) (N.step x))

/-- Pointwise composition of additive endomorphisms coincides with multiplication in `A`
(no `funext`). -/
theorem endoCompEqMul {A : Type u} (N : InitialUnfolding A) (f g : A → A)
    (hfZero : f N.zero = N.zero) (hfAdd : ∀ x y, f (N.add x y) = N.add (f x) (f y))
    (hgZero : g N.zero = N.zero) (hgAdd : ∀ x y, g (N.add x y) = N.add (g x) (g y)) :
    (∀ x, f (g x) = N.mul x (N.mul (g N.one) (f N.one))) ∧
    f (g N.one) = N.mul (f N.one) (g N.one) :=
  have hf := N.additiveHomEqMulOne f hfZero hfAdd
  have hg := N.additiveHomEqMulOne g hgZero hgAdd
  ⟨fun x =>
    calc f (g x)
        = N.mul (g x) (f N.one) := hf (g x)
      _ = N.mul (N.mul x (g N.one)) (f N.one) := congrArg (fun w => N.mul w (f N.one)) (hg x)
      _ = N.mul x (N.mul (g N.one) (f N.one)) := N.mulAssoc x (g N.one) (f N.one),
   (hf (g N.one)).trans (N.mulComm (g N.one) (f N.one))⟩

end InitialUnfolding

/-! ## §3. Behavioral Quotient ↔ `InitialUnfolding` Bridge -/

/-- Canonical iteration of `U.addAct i` from `U.empty` along an `InitialUnfolding`. -/
def iterAdd {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (init : InitialUnfolding N) (i : I) : N → S :=
  init.fold U.empty (U.addAct i)

theorem iterAddZero {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (init : InitialUnfolding N) (i : I) :
    iterAdd U init i init.zero = U.empty :=
  init.foldZero U.empty (U.addAct i)

theorem iterAddStep {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (init : InitialUnfolding N) (i : I) (n : N) :
    iterAdd U init i (init.step n) = U.addAct i (iterAdd U init i n) :=
  init.foldStep U.empty (U.addAct i) n

theorem iterAddAddReach {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (init : InitialUnfolding N) (i : I) :
    ∀ n, AddReach U (iterAdd U init i n) :=
  init.induct (fun n => AddReach U (iterAdd U init i n))
    (Eq.subst (motive := AddReach U) (iterAddZero U init i).symm (addReachEmpty U))
    (fun n ih =>
      Eq.subst (motive := AddReach U) (iterAddStep U init i n).symm (addReachAdd i ih))

theorem iterAddTagIndep {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (init : InitialUnfolding N)
    (hSame : SameUnit U) (i j : I) :
    ∀ n, BehEq U (iterAdd U init i n) (iterAdd U init j n) :=
  init.induct (fun n => BehEq U (iterAdd U init i n) (iterAdd U init j n))
    (Eq.subst (motive := fun z => BehEq U z (iterAdd U init j init.zero)) (iterAddZero U init i).symm <|
      Eq.subst (motive := fun z => BehEq U U.empty z) (iterAddZero U init j).symm (behEqRefl U U.empty))
    (fun n ih =>
      Eq.subst (motive := fun z => BehEq U z (iterAdd U init j (init.step n))) (iterAddStep U init i n).symm <|
        Eq.subst (motive := fun z => BehEq U (U.addAct i (iterAdd U init i n)) z) (iterAddStep U init j n).symm <|
          behEqTrans
            (behEqAdd ih i)
            (hSame i j (iterAdd U init j n) (iterAddAddReach U init j n)))

/-- Operation compatibility of `iterAdd` with `addAct` and `removeAct`. -/
theorem iterAddCompat {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (init : InitialUnfolding N)
    (hSame : SameUnit U) (hRetr : UnitRetrievable U) (i i₀ : I) (n : N) :
    BehEq U (U.addAct i (iterAdd U init i₀ n)) (iterAdd U init i₀ (init.step n)) ∧
    BehEq U (U.removeAct (iterAdd U init i₀ (init.step n))) (iterAdd U init i₀ n) :=
  ⟨Eq.subst (motive := fun z => BehEq U (U.addAct i (iterAdd U init i₀ n)) z)
      (iterAddStep U init i₀ n).symm
      (hSame i i₀ (iterAdd U init i₀ n) (iterAddAddReach U init i₀ n)),
   Eq.subst (motive := fun z => BehEq U (U.removeAct z) (iterAdd U init i₀ n))
      (iterAddStep U init i₀ n).symm
      (hRetr i₀ (iterAdd U init i₀ n) (iterAddAddReach U init i₀ n))⟩

/-- Two-tag injectivity equivalence between `InitialUnfolding` equality and `BehEq`. -/
theorem iterAddTwoTagInjIffBehEq {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (init : InitialUnfolding N)
    (hSame : SameUnit U) (hRetr : UnitRetrievable U) (hSep : EmptySeparated U)
    (i j : I) :
    ∀ n₁ n₂ : N, n₁ = n₂ ↔ BehEq U (iterAdd U init i n₁) (iterAdd U init j n₂) :=
  fun n₁ =>
    init.induct
      (fun a => ∀ b : N, a = b ↔ BehEq U (iterAdd U init i a) (iterAdd U init j b))
      (fun b =>
        ⟨fun h =>
          Eq.subst (motive := fun z => BehEq U (iterAdd U init i init.zero) (iterAdd U init j z)) h
            (iterAddTagIndep init hSame i j init.zero),
         fun hBeh =>
          match init.casesDecomp b with
          | .inl h0 => h0.symm
          | .inr ⟨m, hm⟩ =>
            have hContra : BehEq U (U.addAct j (iterAdd U init j m)) U.empty :=
              behEqSymm <|
                Eq.subst (motive := fun z => BehEq U z (U.addAct j (iterAdd U init j m)))
                  (iterAddZero U init i) <|
                  Eq.subst (motive := fun z => BehEq U (iterAdd U init i init.zero) z)
                    ((congrArg (iterAdd U init j) hm).trans (iterAddStep U init j m))
                    hBeh
            False.elim (hSep j (iterAdd U init j m) (iterAddAddReach U init j m) hContra)⟩)
      (fun a ih b =>
        ⟨fun h =>
          Eq.subst (motive := fun z => BehEq U (iterAdd U init i (init.step a)) (iterAdd U init j z)) h
            (iterAddTagIndep init hSame i j (init.step a)),
         fun hBeh =>
          match init.casesDecomp b with
          | .inl h0 =>
            have hContra : BehEq U (U.addAct i (iterAdd U init i a)) U.empty :=
              Eq.subst (motive := fun z => BehEq U z U.empty) (iterAddStep U init i a) <|
                Eq.subst (motive := fun z => BehEq U (iterAdd U init i (init.step a)) z)
                  ((congrArg (iterAdd U init j) h0).trans (iterAddZero U init j))
                  hBeh
            False.elim (hSep i (iterAdd U init i a) (iterAddAddReach U init i a) hContra)
          | .inr ⟨m, hm⟩ =>
            have hStepBeh : BehEq U (iterAdd U init i (init.step a)) (iterAdd U init j (init.step m)) :=
              Eq.subst (motive := fun z => BehEq U (iterAdd U init i (init.step a)) (iterAdd U init j z))
                hm hBeh
            have hRemBeh : BehEq U (iterAdd U init i a) (iterAdd U init j m) :=
              behEqTrans
                (behEqSymm (iterAddCompat init hSame hRetr i i a).2)
                (behEqTrans (behEqRemove hStepBeh) (iterAddCompat init hSame hRetr j j m).2)
            (congrArg init.step ((ih m).mpr hRemBeh)).trans hm.symm⟩)
      n₁

/-- Single-tag injectivity equivalence between `InitialUnfolding` equality and `BehEq`. -/
theorem iterAddInjIffBehEq {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (init : InitialUnfolding N)
    (hSame : SameUnit U) (hRetr : UnitRetrievable U) (hSep : EmptySeparated U)
    (i₀ : I) (n₁ n₂ : N) :
    n₁ = n₂ ↔ BehEq U (iterAdd U init i₀ n₁) (iterAdd U init i₀ n₂) :=
  iterAddTwoTagInjIffBehEq init hSame hRetr hSep i₀ i₀ n₁ n₂

/-- Coverage under *both* `addAct` and `removeAct`: every `ReachAll` state matches some `iterAdd`. -/
theorem reachAllCoveredByIterAdd {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (init : InitialUnfolding N)
    (hSame : SameUnit U) (hRetr : UnitRetrievable U)
    (hRemEmpty : BehEq U (U.removeAct U.empty) U.empty)
    {s : S} (hs : ReachAll U s) :
    ∃ n : N, BehEq U s (iterAdd U init U.seedTag n) :=
  lfpLeast (K := fun w => ∃ n : N, BehEq U w (iterAdd U init U.seedTag n)) (fun _ h =>
    match h with
    | .inl hE =>
      ⟨init.zero,
        Eq.subst (motive := fun z => BehEq U z (iterAdd U init U.seedTag init.zero)) hE.symm <|
          Eq.subst (motive := fun z => BehEq U U.empty z) (iterAddZero U init U.seedTag).symm (behEqRefl U U.empty)⟩
    | .inr (.inl ⟨i, _, ⟨n, hn⟩, hEq⟩) =>
      ⟨init.step n,
        Eq.subst (motive := fun z => BehEq U z (iterAdd U init U.seedTag (init.step n))) hEq.symm <|
          behEqTrans (behEqAdd hn i) (iterAddCompat init hSame hRetr i U.seedTag n).1⟩
    | .inr (.inr ⟨_, ⟨n, hn⟩, hEq⟩) =>
      match init.casesDecomp n with
      | .inl h0 =>
        ⟨init.zero,
          Eq.subst (motive := fun z => BehEq U z (iterAdd U init U.seedTag init.zero)) hEq.symm <|
            Eq.subst (motive := fun z => BehEq U (U.removeAct _) z) (iterAddZero U init U.seedTag).symm <|
              behEqTrans
                (behEqRemove (Eq.subst (motive := fun z => BehEq U _ (iterAdd U init U.seedTag z)) h0 hn))
                (Eq.subst (motive := fun z => BehEq U (U.removeAct z) U.empty)
                  (iterAddZero U init U.seedTag).symm hRemEmpty)⟩
      | .inr ⟨m, hm⟩ =>
        ⟨m,
          Eq.subst (motive := fun z => BehEq U z (iterAdd U init U.seedTag m)) hEq.symm <|
            behEqTrans
              (behEqRemove (Eq.subst (motive := fun z => BehEq U _ (iterAdd U init U.seedTag z)) hm hn))
              (iterAddCompat init hSame hRetr U.seedTag U.seedTag m).2⟩)
    s hs

/-- An independent merge operation (right unit + stepping across `addAct`) induces `init.add` on
canonical `iterAdd` representatives; general quotient descent requires behavioral congruence. -/
theorem independentMergeInducesAdd {N : Type u} {S : Type u} {I : Type v} {C : Type w}
    {U : UnitSystem S I C} (init : InitialUnfolding N) (i₀ : I)
    (merge : S → S → S)
    (hUnitR : ∀ x, AddReach U x → BehEq U (merge x U.empty) x)
    (hStepR : ∀ x y i, AddReach U x → AddReach U y →
      BehEq U (merge x (U.addAct i y)) (U.addAct i (merge x y)))
    (m : N) :
    ∀ n : N,
      BehEq U (merge (iterAdd U init i₀ m) (iterAdd U init i₀ n))
        (iterAdd U init i₀ (init.add m n)) :=
  init.induct
    (fun n => BehEq U (merge (iterAdd U init i₀ m) (iterAdd U init i₀ n))
      (iterAdd U init i₀ (init.add m n)))
    (Eq.subst (motive := fun z => BehEq U (merge (iterAdd U init i₀ m) z) (iterAdd U init i₀ (init.add m init.zero)))
      (iterAddZero U init i₀).symm <|
      Eq.subst (motive := fun z => BehEq U (merge (iterAdd U init i₀ m) U.empty) (iterAdd U init i₀ z))
        (init.addZeroRight m).symm
        (hUnitR (iterAdd U init i₀ m) (iterAddAddReach U init i₀ m)))
    (fun n ih =>
      Eq.subst (motive := fun z => BehEq U (merge (iterAdd U init i₀ m) z) (iterAdd U init i₀ (init.add m (init.step n))))
        (iterAddStep U init i₀ n).symm <|
        Eq.subst (motive := fun z => BehEq U (merge (iterAdd U init i₀ m) (U.addAct i₀ (iterAdd U init i₀ n))) (iterAdd U init i₀ z))
          (init.addStepRight m n).symm <|
          Eq.subst (motive := fun z => BehEq U (merge (iterAdd U init i₀ m) (U.addAct i₀ (iterAdd U init i₀ n))) z)
            (iterAddStep U init i₀ (init.add m n)).symm <|
            behEqTrans
              (hStepR (iterAdd U init i₀ m) (iterAdd U init i₀ n) i₀
                (iterAddAddReach U init i₀ m) (iterAddAddReach U init i₀ n))
              (behEqAdd ih i₀))

/-! ## §4. Heterogeneous Branching-Tree Witness (`Stock Tag`) & Four Example Regimes -/

/-- Zero-`Nat`, zero-`List` heterogeneous branching-tree carrier. -/
inductive Stock (Tag : Type u) : Type u where
  | empty : Stock Tag
  | node (left : Stock Tag) (item : Tag) (right : Stock Tag) : Stock Tag

/-- Associative spine-concatenation merge on `Stock Tag`. -/
def stockJoin {Tag : Type u} : Stock Tag → Stock Tag → Stock Tag
  | .empty, y => y
  | .node l a r, y => .node l a (stockJoin r y)

theorem stockJoinEmptyLeft {Tag : Type u} (y : Stock Tag) :
    stockJoin .empty y = y := rfl

theorem stockJoinEmptyRight {Tag : Type u} :
    ∀ x : Stock Tag, stockJoin x .empty = x
  | .empty => rfl
  | .node l a r => congrArg (Stock.node l a) (stockJoinEmptyRight r)

theorem stockJoinAssoc {Tag : Type u} :
    ∀ x y z : Stock Tag, stockJoin (stockJoin x y) z = stockJoin x (stockJoin y z)
  | .empty, _, _ => rfl
  | .node l a r, y, z => congrArg (Stock.node l a) (stockJoinAssoc r y z)

/-- Remove the root item and join its left and right subtrees. -/
def stockRemove {Tag : Type u} : Stock Tag → Stock Tag
  | .empty => .empty
  | .node l _ r => stockJoin l r

/-- Emptiness predicate on `Stock Tag`. -/
def stockIsEmpty {Tag : Type u} : Stock Tag → Prop
  | .empty => True
  | .node _ _ _ => False

/-- Three genuinely distinct insertion tags: left-attach, right-attach, and root-rebalance. -/
inductive TreeTag : Type where
  | leftAttach
  | rightAttach
  | rootRebalance

/-- Tag-indexed split rules; `rootRebalance` produces non-empty left and right subtrees. -/
def stockSplit : TreeTag → Stock TreeTag → Stock TreeTag × Stock TreeTag
  | .leftAttach, x => (x, .empty)
  | .rightAttach, x => (.empty, x)
  | .rootRebalance, .empty => (.empty, .empty)
  | .rootRebalance, .node l a r => (.node l a .empty, r)

theorem stockSplitJoin (t : TreeTag) (x : Stock TreeTag) :
    stockJoin (stockSplit t x).1 (stockSplit t x).2 = x :=
  match t, x with
  | .leftAttach, y => stockJoinEmptyRight y
  | .rightAttach, _ => rfl
  | .rootRebalance, .empty => rfl
  | .rootRebalance, .node l a _ => congrArg (Stock.node l a) rfl

def stockAdd (t : TreeTag) (x : Stock TreeTag) : Stock TreeTag :=
  let p := stockSplit t x
  .node p.1 t p.2

theorem stockRemoveAdd (t : TreeTag) (x : Stock TreeTag) :
    stockRemove (stockAdd t x) = x :=
  stockSplitJoin t x

/-- Standard tag-blind branching-tree `UnitSystem` offering emptiness observation only. -/
def stockSys : UnitSystem (Stock TreeTag) TreeTag PUnit.{1} where
  empty := .empty
  addAct := stockAdd
  removeAct := stockRemove
  ask := fun _ s => stockIsEmpty s
  seedTag := .leftAttach

/-- `leftAttach`, `rightAttach`, and `rootRebalance` produce three pairwise distinct shapes,
and `rootRebalance` creates both non-empty left and right subtrees. -/
theorem stockHeterogeneousShapesDiffer :
    let base : Stock TreeTag := stockAdd .rightAttach (stockAdd .leftAttach .empty)
    let sL := stockAdd .leftAttach base
    let sR := stockAdd .rightAttach base
    let sB := stockAdd .rootRebalance base
    sL ≠ sR ∧ sL ≠ sB ∧ sR ≠ sB ∧
    (∃ l a r, sB = .node l a r ∧ ¬ stockIsEmpty l ∧ ¬ stockIsEmpty r) :=
  let leftEmpty : Stock TreeTag → Prop
    | .empty => True
    | .node l _ _ => stockIsEmpty l
  let rightEmpty : Stock TreeTag → Prop
    | .empty => True
    | .node _ _ r => stockIsEmpty r
  ⟨fun h => Eq.subst (motive := rightEmpty) h trivial,
   fun h => Eq.subst (motive := rightEmpty) h trivial,
   fun h => Eq.subst (motive := leftEmpty) h trivial,
   .node .empty .rightAttach .empty, .rootRebalance, .node .empty .leftAttach .empty,
   rfl, fun h => h, fun h => h⟩

theorem stockSatisfiesLocalOpLaws : LocalOpLaws stockSys stockIsEmpty where
  emptyIsEmpty := trivial
  addNotEmpty := fun _ _ h => h
  askFactors := fun _ _ _ h => h
  removeAdd := stockRemoveAdd
  removeEmpty := rfl

/-- `SameUnit` on `stockSys`, derived from local operational laws via §1 (not assumed). -/
theorem stockSameUnit : SameUnit stockSys :=
  sameUnitOfLocalOpLaws stockSatisfiesLocalOpLaws

theorem stockEmptySeparated : EmptySeparated stockSys :=
  emptySeparatedOfLocalOpLaws stockSatisfiesLocalOpLaws PUnit.unit (fun _ => Iff.rfl)

theorem stockUnitRetrievable : UnitRetrievable stockSys :=
  unitRetrievableOfLocalOpLaws stockSatisfiesLocalOpLaws

/-- Folding a `Stock Tag` to any `InitialUnfolding N` (zero `Nat`, zero `List`). -/
def stockToN {N : Type u} (init : InitialUnfolding N) {Tag : Type u} : Stock Tag → N
  | .empty => init.zero
  | .node l _ r => init.step (init.add (stockToN init l) (stockToN init r))

theorem stockToNJoin {N : Type u} (init : InitialUnfolding N) {Tag : Type u} :
    ∀ x y : Stock Tag, stockToN init (stockJoin x y) = init.add (stockToN init x) (stockToN init y)
  | .empty, y => (init.addZeroLeft (stockToN init y)).symm
  | .node l a r, y =>
    calc stockToN init (.node l a (stockJoin r y))
        = init.step (init.add (stockToN init l) (stockToN init (stockJoin r y))) := rfl
      _ = init.step (init.add (stockToN init l) (init.add (stockToN init r) (stockToN init y))) :=
          congrArg (fun w => init.step (init.add (stockToN init l) w)) (stockToNJoin init r y)
      _ = init.step (init.add (init.add (stockToN init l) (stockToN init r)) (stockToN init y)) :=
          congrArg init.step (init.addAssoc (stockToN init l) (stockToN init r) (stockToN init y)).symm
      _ = init.add (init.step (init.add (stockToN init l) (stockToN init r))) (stockToN init y) :=
          (init.addStepLeft (init.add (stockToN init l) (stockToN init r)) (stockToN init y)).symm

theorem stockToNAdd {N : Type} (init : InitialUnfolding N) (t : TreeTag) (x : Stock TreeTag) :
    stockToN init (stockAdd t x) = init.step (stockToN init x) :=
  congrArg init.step ((stockToNJoin init (stockSplit t x).1 (stockSplit t x).2).symm.trans
    (congrArg (stockToN init) (stockSplitJoin t x)))

theorem stockToNRemove {N : Type u} (init : InitialUnfolding N) {Tag : Type u} (x : Stock Tag) :
    stockToN init (stockRemove x) =
      match init.predOpt (stockToN init x) with
      | none => init.zero
      | some m => m :=
  match x with
  | .empty => congrArg (fun o => match o with | none => init.zero | some m => m) init.predOptZero.symm
  | .node l _ r =>
    (stockToNJoin init l r).trans <|
      congrArg (fun o => match o with | none => init.zero | some m => m)
        (init.predOptStep (init.add (stockToN init l) (stockToN init r))).symm

theorem stockToNIsZeroIff {N : Type u} (init : InitialUnfolding N) {Tag : Type u} (x : Stock Tag) :
    stockToN init x = init.zero ↔ stockIsEmpty x :=
  match x with
  | .empty => ⟨fun _ => trivial, fun _ => rfl⟩
  | .node l _ r =>
    ⟨fun h => False.elim (init.stepNeZero (init.add (stockToN init l) (stockToN init r)) h),
     fun h => False.elim h⟩

theorem stockToNIterAdd {N : Type} (init : InitialUnfolding N) (t : TreeTag) :
    ∀ n : N, stockToN init (iterAdd stockSys init t n) = n :=
  init.induct (fun n => stockToN init (iterAdd stockSys init t n) = n)
    (congrArg (stockToN init) (iterAddZero stockSys init t))
    (fun n ih =>
      (congrArg (stockToN init) (iterAddStep stockSys init t n)).trans
        ((stockToNAdd init t (iterAdd stockSys init t n)).trans (congrArg init.step ih)))

/-- Exact counting characterization of `BehEq` on `stockSys` (zero `Nat`). -/
theorem stockBehEqIffStockToNEq {N : Type} (init : InitialUnfolding N)
    (x y : Stock TreeTag) :
    BehEq stockSys x y ↔ stockToN init x = stockToN init y :=
  ⟨fun hBeh =>
    have hGo : ∀ a : N, ∀ u v : Stock TreeTag,
        stockToN init u = a → BehEq stockSys u v → stockToN init u = stockToN init v :=
      init.induct
        (fun a => ∀ u v : Stock TreeTag,
          stockToN init u = a → BehEq stockSys u v → stockToN init u = stockToN init v)
        (fun u v hu hB =>
          have huEmpty : stockIsEmpty u := (stockToNIsZeroIff init u).mp hu
          have hvEmpty : stockIsEmpty v := (behEqNow hB PUnit.unit).mp huEmpty
          hu.trans ((stockToNIsZeroIff init v).mpr hvEmpty).symm)
        (fun a ih u v hu hB =>
          have huNotEmpty : ¬ stockIsEmpty u := fun hE =>
            init.stepNeZero a (hu.symm.trans ((stockToNIsZeroIff init u).mpr hE))
          have hvNotEmpty : ¬ stockIsEmpty v := fun hE =>
            huNotEmpty ((behEqNow hB PUnit.unit).mpr hE)
          have hru : stockToN init (stockRemove u) = a :=
            (stockToNRemove init u).trans <|
              congrArg (fun o => match o with | none => init.zero | some m => m)
                ((congrArg init.predOpt hu).trans (init.predOptStep a))
          have hrvEq : stockToN init (stockRemove u) = stockToN init (stockRemove v) :=
            ih (stockRemove u) (stockRemove v) hru (behEqRemove hB)
          have hvPred : init.predOpt (stockToN init v) = some a :=
            match hpd : init.predOpt (stockToN init v) with
            | none =>
              have hv0 : stockToN init v = init.zero :=
                (init.reconstructPredOpt (stockToN init v)).symm.trans (congrArg init.reconstruct hpd)
              False.elim (hvNotEmpty ((stockToNIsZeroIff init v).mp hv0))
            | some m =>
              have hmEq : m = a :=
                calc m = (match init.predOpt (stockToN init v) with | none => init.zero | some w => w) :=
                      congrArg (fun o => match o with | none => init.zero | some w => w) hpd.symm
                  _ = stockToN init (stockRemove v) := (stockToNRemove init v).symm
                  _ = stockToN init (stockRemove u) := hrvEq.symm
                  _ = a := hru
              congrArg some hmEq
          hu.trans
            ((init.reconstructPredOpt (stockToN init v)).symm.trans (congrArg init.reconstruct hvPred)).symm)
    hGo (stockToN init x) x y rfl hBeh,
   fun hEq =>
    behEqOfClosed stockSys (fun u v => stockToN init u = stockToN init v)
      (fun u v huv _ =>
        ⟨fun hu => (stockToNIsZeroIff init v).mp (huv.symm.trans ((stockToNIsZeroIff init u).mpr hu)),
         fun hv => (stockToNIsZeroIff init u).mp (huv.trans ((stockToNIsZeroIff init v).mpr hv))⟩)
      (fun u v huv op =>
        match op with
        | .add t => (stockToNAdd init t u).trans ((congrArg init.step huv).trans (stockToNAdd init t v).symm)
        | .remove =>
          (stockToNRemove init u).trans
            ((congrArg (fun o => match o with | none => init.zero | some m => m) (congrArg init.predOpt huv)).trans
              (stockToNRemove init v).symm))
      hEq⟩

/-- `stockJoin` satisfies the merge-additivity theorem of §3 on `stockSys`. -/
theorem stockJoinInducesAdd {N : Type} (init : InitialUnfolding N) (i₀ : TreeTag) (m n : N) :
    BehEq stockSys (stockJoin (iterAdd stockSys init i₀ m) (iterAdd stockSys init i₀ n))
      (iterAdd stockSys init i₀ (init.add m n)) :=
  independentMergeInducesAdd init i₀ stockJoin
    (fun x _ => behEqOfEq stockSys (stockJoinEmptyRight x))
    (fun x y t _ _ =>
      (stockBehEqIffStockToNEq init _ _).mpr <|
        calc stockToN init (stockJoin x (stockAdd t y))
            = init.add (stockToN init x) (init.step (stockToN init y)) :=
              (stockToNJoin init x (stockAdd t y)).trans (congrArg (init.add (stockToN init x)) (stockToNAdd init t y))
          _ = init.step (init.add (stockToN init x) (stockToN init y)) :=
              init.addStepRight (stockToN init x) (stockToN init y)
          _ = stockToN init (stockAdd t (stockJoin x y)) :=
              ((stockToNAdd init t (stockJoin x y)).trans (congrArg init.step (stockToNJoin init x y))).symm)
    m n

/-- Adding a left-branch emptiness query breaks `SameUnit` on `Stock TreeTag`. -/
theorem stockBranchQueryBreaksSameUnit :
    let leftEmpty : Stock TreeTag → Prop
      | .empty => True
      | .node l _ _ => stockIsEmpty l
    let U : UnitSystem (Stock TreeTag) TreeTag PUnit :=
      { stockSys with ask := fun _ s => leftEmpty s }
    ¬ SameUnit U :=
  let leftEmpty : Stock TreeTag → Prop
    | .empty => True
    | .node l _ _ => stockIsEmpty l
  let U : UnitSystem (Stock TreeTag) TreeTag PUnit :=
    { stockSys with ask := fun _ s => leftEmpty s }
  fun hSame =>
    have h1 := hSame .rightAttach .leftAttach (stockAdd .leftAttach .empty)
      (addReachAdd (U := U) .leftAttach (addReachEmpty U))
    (behEqNow h1 PUnit.unit).mp trivial

/-! ### Quotients under Four Example Regimes on `Stock TreeTag` -/

/-- Synchronous add-only step (no `removeAct`). -/
def syncAddOnlyStep {S : Type u} {I : Type v}
    (addFn : I → S → S) (p q : S × S) : Prop :=
  ∃ i : I, q = (addFn i p.1, addFn i p.2)

/-- Add-only behavioral equivalence for a given observation family. -/
def AddOnlyBehEq {S : Type u} {I : Type v} {C : Type w}
    (addFn : I → S → S) (ask : C → S → Prop) (s t : S) : Prop :=
  BestSound (syncAddOnlyStep addFn) (fun p => ContextEq ask p.1 p.2) (s, t)

theorem addOnlyBehEqOfClosed {S : Type u} {I : Type v} {C : Type w}
    (addFn : I → S → S) (ask : C → S → Prop) (R : S → S → Prop)
    (hNow : ∀ x y, R x y → ContextEq ask x y)
    (hNext : ∀ x y, R x y → ∀ i, R (addFn i x) (addFn i y))
    {s t : S} (hR : R s t) : AddOnlyBehEq addFn ask s t :=
  have hSound : SoundFor (syncAddOnlyStep addFn) (fun p => R p.1 p.2)
      (fun p => ContextEq ask p.1 p.2) :=
    ⟨fun p hp _ ⟨i, hEq⟩ => Eq.subst (motive := fun r => R r.1 r.2) hEq.symm (hNext p.1 p.2 hp i),
     fun p hp => hNow p.1 p.2 hp⟩
  hSound.withinBest (s, t) hR

/-- **Regime 1:** Add-only + `isEmpty` collapses `Stock TreeTag` to 2 states `{empty, nonempty}`. -/
theorem addOnlyCollapsesToTwoStates (x y : Stock TreeTag) :
    AddOnlyBehEq stockAdd (fun (_ : PUnit) s => stockIsEmpty s) x y ↔
      (stockIsEmpty x ↔ stockIsEmpty y) :=
  ⟨fun h => (bestSoundFor _ _).2 (x, y) h PUnit.unit,
   fun h =>
     addOnlyBehEqOfClosed stockAdd (fun (_ : PUnit) s => stockIsEmpty s)
       (fun u v => stockIsEmpty u ↔ stockIsEmpty v)
       (fun _ _ huv _ => huv)
       (fun _ _ _ _ => ⟨fun hF => hF, fun hF => hF⟩)
       h⟩

/-- Zero-`Nat` parity of a `Stock Tag`. -/
def stockParity {Tag : Type u} : Stock Tag → Bool
  | .empty => false
  | .node l _ r => Bool.not (Bool.xor (stockParity l) (stockParity r))

private theorem falseNeTrue (h : false = true) : False :=
  Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem trueNeFalse (h : true = false) : False :=
  Eq.subst (motive := fun b => Bool.casesOn b False True) h trivial

theorem stockParityJoin {Tag : Type u} :
    ∀ x y : Stock Tag, stockParity (stockJoin x y) = Bool.xor (stockParity x) (stockParity y)
  | .empty, y => by
    change stockParity y = Bool.xor false (stockParity y)
    cases stockParity y <;> rfl
  | .node l a r, y => by
    change Bool.not (Bool.xor (stockParity l) (stockParity (stockJoin r y))) =
      Bool.xor (Bool.not (Bool.xor (stockParity l) (stockParity r))) (stockParity y)
    rw [stockParityJoin r y]
    cases stockParity l <;> cases stockParity r <;> cases stockParity y <;> rfl

theorem stockParityAdd (t : TreeTag) (x : Stock TreeTag) :
    stockParity (stockAdd t x) = Bool.not (stockParity x) := by
  change Bool.not (Bool.xor (stockParity (stockSplit t x).1) (stockParity (stockSplit t x).2)) =
    Bool.not (stockParity x)
  rw [← stockParityJoin, stockSplitJoin]

def stockParitySys : UnitSystem (Stock TreeTag) TreeTag PUnit.{1} where
  empty := .empty
  addAct := stockAdd
  removeAct := stockRemove
  ask := fun _ s => stockParity s = true
  seedTag := .leftAttach

/-- **Regime 2a:** Add-only + parity collapses `Stock TreeTag` to `Z/2Z`. -/
theorem addOnlyParityCollapsesToModTwo (x y : Stock TreeTag) :
    AddOnlyBehEq stockAdd (fun (_ : PUnit) s => stockParity s = true) x y ↔
      stockParity x = stockParity y :=
  ⟨fun h =>
    have hIff : stockParity x = true ↔ stockParity y = true := (bestSoundFor _ _).2 (x, y) h PUnit.unit
    match hx : stockParity x, hy : stockParity y with
    | false, false => rfl
    | true, true => rfl
    | true, false => False.elim (falseNeTrue (hy.symm.trans (hIff.mp hx)))
    | false, true => False.elim (falseNeTrue (hx.symm.trans (hIff.mpr hy))),
   fun h =>
     addOnlyBehEqOfClosed stockAdd (fun (_ : PUnit) s => stockParity s = true)
       (fun u v => stockParity u = stockParity v)
       (fun _ _ huv _ => ⟨fun hu => huv.symm.trans hu, fun hv => huv.trans hv⟩)
       (fun u v huv t =>
         (stockParityAdd t u).trans ((congrArg Bool.not huv).trans (stockParityAdd t v).symm))
       h⟩

/-- **Regime 2b:** Restoring `remove` breaks mod-2 collapse, separates `0` from `2`,
and restores the full unbounded counting quotient! -/
theorem parityPlusRemoveRestoresFullCount {N : Type} (init : InitialUnfolding N) :
    (∀ x y : Stock TreeTag, BehEq stockParitySys x y ↔ stockToN init x = stockToN init y) ∧
    ¬ BehEq stockParitySys .empty (stockAdd .leftAttach (stockAdd .leftAttach .empty)) :=
  have hMod : ∀ x y : Stock TreeTag, BehEq stockParitySys x y ↔ stockToN init x = stockToN init y :=
    fun x y =>
      ⟨fun hBeh =>
        have hParityEq : ∀ u v : Stock TreeTag,
            BehEq stockParitySys u v → stockParity u = stockParity v :=
          fun u v hB =>
            have hIff := behEqNow hB PUnit.unit
            match hu : stockParity u, hv : stockParity v with
            | false, false => rfl
            | true, true => rfl
            | true, false => False.elim (falseNeTrue (hv.symm.trans (hIff.mp hu)))
            | false, true => False.elim (falseNeTrue (hu.symm.trans (hIff.mpr hv)))
        have hEmptySep : ∀ u : Stock TreeTag, ¬ stockIsEmpty u →
            stockParity (stockRemove u) ≠ stockParity u :=
          fun u hNe hEq =>
            match u with
            | .empty => hNe trivial
            | .node l a r =>
              have hJoin := stockParityJoin l r
              have hNode : stockParity (.node l a r) = Bool.not (stockParity (stockJoin l r)) :=
                congrArg Bool.not hJoin.symm
              have hContra : stockParity (stockJoin l r) = Bool.not (stockParity (stockJoin l r)) :=
                hEq.trans hNode
              match h : stockParity (stockJoin l r) with
              | false => falseNeTrue (h.symm.trans (hContra.trans (congrArg Bool.not h)))
              | true => trueNeFalse (h.symm.trans (hContra.trans (congrArg Bool.not h)))
        have hSameEmpty : ∀ u v : Stock TreeTag,
            BehEq stockParitySys u v → (stockIsEmpty u ↔ stockIsEmpty v) :=
          fun u v hB =>
            have hStep : stockParity (stockRemove u) = stockParity (stockRemove v) :=
              hParityEq _ _ (behEqRemove hB)
            have hNow : stockParity u = stockParity v := hParityEq _ _ hB
            ⟨fun hu =>
              match v with
              | .empty => trivial
              | .node l a r =>
                have huEq : stockParity (stockRemove u) = stockParity u :=
                  match u with
                  | .empty => rfl
                  | .node _ _ _ => False.elim hu
                False.elim (hEmptySep (.node l a r) (fun h => h) (hStep.symm.trans (huEq.trans hNow))),
             fun hv =>
              match u with
              | .empty => trivial
              | .node l a r =>
                have hvEq : stockParity (stockRemove v) = stockParity v :=
                  match v with
                  | .empty => rfl
                  | .node _ _ _ => False.elim hv
                False.elim (hEmptySep (.node l a r) (fun h => h) (hStep.trans (hvEq.trans hNow.symm)))⟩
        have hGo : ∀ a : N, ∀ u v : Stock TreeTag,
            stockToN init u = a → BehEq stockParitySys u v → stockToN init u = stockToN init v :=
          init.induct
            (fun a => ∀ u v : Stock TreeTag,
              stockToN init u = a → BehEq stockParitySys u v → stockToN init u = stockToN init v)
            (fun u v hu hB =>
              hu.trans ((stockToNIsZeroIff init v).mpr ((hSameEmpty u v hB).mp ((stockToNIsZeroIff init u).mp hu))).symm)
            (fun a ih u v hu hB =>
              have huNotEmpty : ¬ stockIsEmpty u := fun hE =>
                init.stepNeZero a (hu.symm.trans ((stockToNIsZeroIff init u).mpr hE))
              have hvNotEmpty : ¬ stockIsEmpty v := fun hE =>
                huNotEmpty ((hSameEmpty u v hB).mpr hE)
              have hru : stockToN init (stockRemove u) = a :=
                (stockToNRemove init u).trans <|
                  congrArg (fun o => match o with | none => init.zero | some m => m)
                    ((congrArg init.predOpt hu).trans (init.predOptStep a))
              have hrvEq : stockToN init (stockRemove u) = stockToN init (stockRemove v) :=
                ih (stockRemove u) (stockRemove v) hru (behEqRemove hB)
              have hvPred : init.predOpt (stockToN init v) = some a :=
                match hpd : init.predOpt (stockToN init v) with
                | none =>
                  have hv0 : stockToN init v = init.zero :=
                    (init.reconstructPredOpt (stockToN init v)).symm.trans (congrArg init.reconstruct hpd)
                  False.elim (hvNotEmpty ((stockToNIsZeroIff init v).mp hv0))
                | some m =>
                  have hmEq : m = a :=
                    calc m = (match init.predOpt (stockToN init v) with | none => init.zero | some w => w) :=
                          congrArg (fun o => match o with | none => init.zero | some w => w) hpd.symm
                      _ = stockToN init (stockRemove v) := (stockToNRemove init v).symm
                      _ = stockToN init (stockRemove u) := hrvEq.symm
                      _ = a := hru
                  congrArg some hmEq
              hu.trans
                ((init.reconstructPredOpt (stockToN init v)).symm.trans (congrArg init.reconstruct hvPred)).symm)
        hGo (stockToN init x) x y rfl hBeh,
       fun hEq =>
        have hParityOfToN : ∀ u v : Stock TreeTag,
            stockToN init u = stockToN init v → stockParity u = stockParity v :=
          fun u v h =>
            have hFold : ∀ w : Stock TreeTag,
                stockParity w = init.fold false Bool.not (stockToN init w) := by
              intro w
              have hGo : ∀ a : N, ∀ z : Stock TreeTag,
                  stockToN init z = a → stockParity z = init.fold false Bool.not a :=
                init.induct
                  (fun a => ∀ z : Stock TreeTag,
                    stockToN init z = a → stockParity z = init.fold false Bool.not a)
                  (fun z hz =>
                    match z with
                    | .empty => (init.foldZero false Bool.not).symm
                    | .node l _ r => False.elim (init.stepNeZero _ hz))
                  (fun a ih z hz =>
                    match z with
                    | .empty => False.elim (init.stepNeZero a hz.symm)
                    | .node l _ r =>
                      have hPred : stockToN init (stockJoin l r) = a :=
                        (stockToNJoin init l r).trans <|
                          init.stepInj hz
                      (congrArg Bool.not (stockParityJoin l r).symm).trans
                        ((congrArg Bool.not (ih (stockJoin l r) hPred)).trans
                          (init.foldStep false Bool.not a).symm))
              exact hGo (stockToN init w) w rfl
            (hFold u).trans ((congrArg (init.fold false Bool.not) h).trans (hFold v).symm)
        behEqOfClosed stockParitySys (fun u v => stockToN init u = stockToN init v)
          (fun u v huv _ =>
            have hp := hParityOfToN u v huv
            ⟨fun hu => hp.symm.trans hu, fun hv => hp.trans hv⟩)
          (fun u v huv op =>
            match op with
            | .add t => (stockToNAdd init t u).trans ((congrArg init.step huv).trans (stockToNAdd init t v).symm)
            | .remove =>
              (stockToNRemove init u).trans
                ((congrArg (fun o => match o with | none => init.zero | some m => m) (congrArg init.predOpt huv)).trans
                  (stockToNRemove init v).symm))
          hEq⟩
  ⟨hMod,
   fun hBeh =>
    have hEq := (hMod .empty (stockAdd .leftAttach (stockAdd .leftAttach .empty))).mp hBeh
    have hTwo : stockToN init (stockAdd .leftAttach (stockAdd .leftAttach .empty)) =
        init.step (init.step init.zero) :=
      (stockToNAdd init .leftAttach (stockAdd .leftAttach .empty)).trans
        (congrArg init.step (stockToNAdd init .leftAttach .empty))
    init.stepNeZero (init.step init.zero) (hTwo.symm.trans hEq.symm)⟩

/-- 3-state truncated count `{0, 1, ≥2}` (zero `Nat`). -/
inductive CapTwo : Type where
  | zero
  | one
  | twoOrMore

def capTwoAdd : CapTwo → CapTwo → CapTwo
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .twoOrMore
  | .one, .twoOrMore => .twoOrMore
  | .twoOrMore, .one => .twoOrMore
  | .twoOrMore, .twoOrMore => .twoOrMore

def capTwoSucc : CapTwo → CapTwo
  | .zero => .one
  | .one => .twoOrMore
  | .twoOrMore => .twoOrMore

theorem capTwoAddAssoc : ∀ x y z : CapTwo, capTwoAdd (capTwoAdd x y) z = capTwoAdd x (capTwoAdd y z)
  | .zero, _, _ => rfl
  | .one, .zero, _ => rfl
  | .twoOrMore, .zero, _ => rfl
  | .one, .one, .zero => rfl
  | .one, .one, .one => rfl
  | .one, .one, .twoOrMore => rfl
  | .one, .twoOrMore, .zero => rfl
  | .one, .twoOrMore, .one => rfl
  | .one, .twoOrMore, .twoOrMore => rfl
  | .twoOrMore, .one, .zero => rfl
  | .twoOrMore, .one, .one => rfl
  | .twoOrMore, .one, .twoOrMore => rfl
  | .twoOrMore, .twoOrMore, .zero => rfl
  | .twoOrMore, .twoOrMore, .one => rfl
  | .twoOrMore, .twoOrMore, .twoOrMore => rfl

theorem capTwoAddSuccLeft : ∀ x y : CapTwo, capTwoAdd (capTwoSucc x) y = capTwoSucc (capTwoAdd x y)
  | .zero, .zero => rfl
  | .zero, .one => rfl
  | .zero, .twoOrMore => rfl
  | .one, .zero => rfl
  | .one, .one => rfl
  | .one, .twoOrMore => rfl
  | .twoOrMore, .zero => rfl
  | .twoOrMore, .one => rfl
  | .twoOrMore, .twoOrMore => rfl

def stockCapTwo {Tag : Type u} : Stock Tag → CapTwo
  | .empty => .zero
  | .node l _ r => capTwoSucc (capTwoAdd (stockCapTwo l) (stockCapTwo r))

theorem stockCapTwoJoin {Tag : Type u} :
    ∀ x y : Stock Tag, stockCapTwo (stockJoin x y) = capTwoAdd (stockCapTwo x) (stockCapTwo y)
  | .empty, y => rfl
  | .node l a r, y => by
    change capTwoSucc (capTwoAdd (stockCapTwo l) (stockCapTwo (stockJoin r y))) =
      capTwoAdd (capTwoSucc (capTwoAdd (stockCapTwo l) (stockCapTwo r))) (stockCapTwo y)
    rw [stockCapTwoJoin r y, ← capTwoAddAssoc, ← capTwoAddSuccLeft]

theorem stockCapTwoAdd (t : TreeTag) (x : Stock TreeTag) :
    stockCapTwo (stockAdd t x) = capTwoSucc (stockCapTwo x) := by
  change capTwoSucc (capTwoAdd (stockCapTwo (stockSplit t x).1) (stockCapTwo (stockSplit t x).2)) =
    capTwoSucc (stockCapTwo x)
  rw [← stockCapTwoJoin, stockSplitJoin]

def isAtLeastTwo : CapTwo → Prop
  | .twoOrMore => True
  | _ => False

/-- **Regime 3:** Add-only + threshold-2 collapses `Stock TreeTag` to 3 states `{0, 1, ≥2}`. -/
theorem addOnlyThresholdCollapsesToTruncated (x y : Stock TreeTag) :
    AddOnlyBehEq stockAdd (fun (_ : PUnit) s => isAtLeastTwo (stockCapTwo s)) x y ↔
      stockCapTwo x = stockCapTwo y :=
  ⟨fun h =>
    have h0 : isAtLeastTwo (stockCapTwo x) ↔ isAtLeastTwo (stockCapTwo y) :=
      (bestSoundFor _ _).2 (x, y) h PUnit.unit
    have h1 := (bestSoundFor _ _).1 (x, y) h _ ⟨.leftAttach, rfl⟩
    have h1Raw : isAtLeastTwo (stockCapTwo (stockAdd .leftAttach x)) ↔
        isAtLeastTwo (stockCapTwo (stockAdd .leftAttach y)) :=
      (bestSoundFor _ _).2 _ h1 PUnit.unit
    have h1Iff : isAtLeastTwo (capTwoSucc (stockCapTwo x)) ↔ isAtLeastTwo (capTwoSucc (stockCapTwo y)) :=
      ⟨fun hx => Eq.subst (motive := isAtLeastTwo) (stockCapTwoAdd .leftAttach y)
          (h1Raw.mp (Eq.subst (motive := isAtLeastTwo) (stockCapTwoAdd .leftAttach x).symm hx)),
       fun hy => Eq.subst (motive := isAtLeastTwo) (stockCapTwoAdd .leftAttach x)
          (h1Raw.mpr (Eq.subst (motive := isAtLeastTwo) (stockCapTwoAdd .leftAttach y).symm hy))⟩
    match hx : stockCapTwo x, hy : stockCapTwo y with
    | .zero, .zero => rfl
    | .one, .one => rfl
    | .twoOrMore, .twoOrMore => rfl
    | .zero, .one =>
      have hy1 : isAtLeastTwo (capTwoSucc (stockCapTwo y)) :=
        Eq.subst (motive := fun c => isAtLeastTwo (capTwoSucc c)) hy.symm trivial
      False.elim (Eq.subst (motive := fun c => isAtLeastTwo (capTwoSucc c)) hx (h1Iff.mpr hy1))
    | .one, .zero =>
      have hx1 : isAtLeastTwo (capTwoSucc (stockCapTwo x)) :=
        Eq.subst (motive := fun c => isAtLeastTwo (capTwoSucc c)) hx.symm trivial
      False.elim (Eq.subst (motive := fun c => isAtLeastTwo (capTwoSucc c)) hy (h1Iff.mp hx1))
    | .zero, .twoOrMore =>
      have hy0 : isAtLeastTwo (stockCapTwo y) := Eq.subst (motive := isAtLeastTwo) hy.symm trivial
      False.elim (Eq.subst (motive := isAtLeastTwo) hx (h0.mpr hy0))
    | .twoOrMore, .zero =>
      have hx0 : isAtLeastTwo (stockCapTwo x) := Eq.subst (motive := isAtLeastTwo) hx.symm trivial
      False.elim (Eq.subst (motive := isAtLeastTwo) hy (h0.mp hx0))
    | .one, .twoOrMore =>
      have hy0 : isAtLeastTwo (stockCapTwo y) := Eq.subst (motive := isAtLeastTwo) hy.symm trivial
      False.elim (Eq.subst (motive := isAtLeastTwo) hx (h0.mpr hy0))
    | .twoOrMore, .one =>
      have hx0 : isAtLeastTwo (stockCapTwo x) := Eq.subst (motive := isAtLeastTwo) hx.symm trivial
      False.elim (Eq.subst (motive := isAtLeastTwo) hy (h0.mp hx0)),
   fun h =>
     addOnlyBehEqOfClosed stockAdd (fun (_ : PUnit) s => isAtLeastTwo (stockCapTwo s))
       (fun u v => stockCapTwo u = stockCapTwo v)
       (fun _ _ huv _ => ⟨fun hu => Eq.subst (motive := isAtLeastTwo) huv hu,
                          fun hv => Eq.subst (motive := isAtLeastTwo) huv.symm hv⟩)
       (fun u v huv t =>
         (stockCapTwoAdd t u).trans ((congrArg capTwoSucc huv).trans (stockCapTwoAdd t v).symm))
       h⟩

/-- **Flagship (§4):** Quotients under four example regimes of operations on the *same* carrier
`Stock TreeTag`. The four are examples; that they exhaust the regimes is not stated. -/
theorem stockFourRegimeQuotients {N : Type} (init : InitialUnfolding N) :
    (∀ x y : Stock TreeTag,
      AddOnlyBehEq stockAdd (fun (_ : PUnit) s => stockIsEmpty s) x y ↔
        (stockIsEmpty x ↔ stockIsEmpty y)) ∧
    (∀ x y : Stock TreeTag,
      AddOnlyBehEq stockAdd (fun (_ : PUnit) s => stockParity s = true) x y ↔
        stockParity x = stockParity y) ∧
    (¬ BehEq stockParitySys .empty (stockAdd .leftAttach (stockAdd .leftAttach .empty))) ∧
    (∀ x y : Stock TreeTag,
      AddOnlyBehEq stockAdd (fun (_ : PUnit) s => isAtLeastTwo (stockCapTwo s)) x y ↔
        stockCapTwo x = stockCapTwo y) ∧
    (∀ x y : Stock TreeTag,
      BehEq stockSys x y ↔ stockToN init x = stockToN init y) :=
  ⟨addOnlyCollapsesToTwoStates,
   addOnlyParityCollapsesToModTwo,
   (parityPlusRemoveRestoresFullCount init).2,
   addOnlyThresholdCollapsesToTruncated,
   stockBehEqIffStockToNEq init⟩

/-! ### Shared-Source Union Breaks Merge Additivity -/

inductive SourceId : Type where
  | srcA
  | srcB

def sameSourceId : SourceId → SourceId → Bool
  | .srcA, .srcA => true
  | .srcB, .srcB => true
  | _, _ => false

def hasSource (s : SourceId) : Stock SourceId → Bool
  | .empty => false
  | .node l a r => sameSourceId s a || hasSource s l || hasSource s r

/-- Deduplicating union by `SourceId` (shared sources merge rather than double-count). -/
def sharedMerge (x : Stock SourceId) : Stock SourceId → Stock SourceId
  | .empty => x
  | .node l a r =>
    let x' := sharedMerge (sharedMerge x l) r
    if hasSource a x' then x' else .node x' a .empty

def sourcedSys : UnitSystem (Stock SourceId) SourceId PUnit.{1} where
  empty := .empty
  addAct := fun s x => .node x s .empty
  removeAct := stockRemove
  ask := fun _ x => stockIsEmpty x
  seedTag := .srcA

theorem sourcedSatisfiesLocalOpLaws : LocalOpLaws sourcedSys stockIsEmpty where
  emptyIsEmpty := trivial
  addNotEmpty := fun _ _ h => h
  askFactors := fun _ _ _ h => h
  removeAdd := fun _ x => stockJoinEmptyRight x
  removeEmpty := rfl

/-- Independent merge (`stockJoin`) induces `init.add`, while shared-source union
(`sharedMerge`) violates `merge x (add i y) ~ add i (merge x y)` and produces an unresolvable
`(1, 1)` count-only fiber split under `Observation.agreeRefutesClosedCert`. -/
theorem sharedSourceBreaksMergeAdditivity {N : Type} (init : InitialUnfolding N) :
    let x := sourcedSys.addAct .srcA .empty
    let y := sourcedSys.empty
    let agreeCount : (Stock SourceId × Stock SourceId) → (Stock SourceId × Stock SourceId) → Prop :=
      fun p q => BehEq sourcedSys p.1 q.1 ∧ BehEq sourcedSys p.2 q.2
    let mergeAdditive : Stock SourceId × Stock SourceId → Prop :=
      fun p => BehEq sourcedSys (sharedMerge p.1 p.2) (stockJoin p.1 p.2)
    (∀ m n : N,
      BehEq sourcedSys (stockJoin (iterAdd sourcedSys init .srcA m) (iterAdd sourcedSys init .srcA n))
        (iterAdd sourcedSys init .srcA (init.add m n))) ∧
    (¬ BehEq sourcedSys (sharedMerge x (sourcedSys.addAct .srcA y))
        (sourcedSys.addAct .srcA (sharedMerge x y))) ∧
    (∀ cert : Stock SourceId × Stock SourceId → Prop, Closed agreeCount cert →
      ¬ ((∀ p, mergeAdditive p → cert p) ∧ (∀ p, cert p → mergeAdditive p))) := by
  have hSame : SameUnit sourcedSys := sameUnitOfLocalOpLaws sourcedSatisfiesLocalOpLaws
  have hIndepAdd : ∀ m n : N,
      BehEq sourcedSys (stockJoin (iterAdd sourcedSys init .srcA m) (iterAdd sourcedSys init .srcA n))
        (iterAdd sourcedSys init .srcA (init.add m n)) :=
    independentMergeInducesAdd init .srcA stockJoin
      (fun w _ => behEqOfEq sourcedSys (stockJoinEmptyRight w))
      (fun w z s _ _ =>
        have hStepEq : ∀ a b : Stock SourceId,
            BehEq sourcedSys (stockJoin a (sourcedSys.addAct s b))
              (sourcedSys.addAct s (stockJoin a b)) := by
          intro a b
          have hToN : ∀ u v : Stock SourceId, stockToN init u = stockToN init v → BehEq sourcedSys u v :=
            fun u v huv =>
              behEqOfClosed sourcedSys (fun p q => stockToN init p = stockToN init q)
                (fun p q hpq _ =>
                  ⟨fun hp => (stockToNIsZeroIff init q).mp (hpq.symm.trans ((stockToNIsZeroIff init p).mpr hp)),
                   fun hq => (stockToNIsZeroIff init p).mp (hpq.trans ((stockToNIsZeroIff init q).mpr hq))⟩)
                (fun p q hpq op =>
                  match op with
                  | .add r =>
                    calc stockToN init (.node p r .empty)
                        = init.step (init.add (stockToN init p) init.zero) := rfl
                      _ = init.step (stockToN init p) := congrArg init.step (init.addZeroRight _)
                      _ = init.step (stockToN init q) := congrArg init.step hpq
                      _ = init.step (init.add (stockToN init q) init.zero) := congrArg init.step (init.addZeroRight _).symm
                  | .remove =>
                    (stockToNRemove init p).trans
                      ((congrArg (fun o => match o with | none => init.zero | some m => m) (congrArg init.predOpt hpq)).trans
                        (stockToNRemove init q).symm))
                huv
          exact hToN _ _ <|
            calc stockToN init (stockJoin a (.node b s .empty))
                = init.add (stockToN init a) (init.step (init.add (stockToN init b) init.zero)) := stockToNJoin init a _
              _ = init.add (stockToN init a) (init.step (stockToN init b)) :=
                  congrArg (fun k => init.add (stockToN init a) (init.step k)) (init.addZeroRight _)
              _ = init.step (init.add (stockToN init a) (stockToN init b)) :=
                  init.addStepRight _ _
              _ = init.step (init.add (stockToN init (stockJoin a b)) init.zero) :=
                  congrArg init.step ((init.addZeroRight _).symm.trans (congrArg (fun k => init.add k init.zero) (stockToNJoin init a b).symm))
        hStepEq w z)
  have hViolate :
      ¬ BehEq sourcedSys (sharedMerge (sourcedSys.addAct .srcA .empty) (sourcedSys.addAct .srcA .empty))
          (sourcedSys.addAct .srcA (sharedMerge (sourcedSys.addAct .srcA .empty) .empty)) :=
    fun hBeh => (behEqNow (behEqRemove hBeh) PUnit.unit).mp trivial
  have hAgree :
      BehEq sourcedSys (sourcedSys.addAct .srcA .empty) (sourcedSys.addAct .srcA .empty) ∧
      BehEq sourcedSys (sourcedSys.addAct .srcB .empty) (sourcedSys.addAct .srcA .empty) :=
    ⟨behEqRefl sourcedSys _, hSame .srcB .srcA .empty (addReachEmpty sourcedSys)⟩
  have hYes :
      BehEq sourcedSys
        (sharedMerge (sourcedSys.addAct .srcA .empty) (sourcedSys.addAct .srcB .empty))
        (stockJoin (sourcedSys.addAct .srcA .empty) (sourcedSys.addAct .srcB .empty)) :=
    behEqOfClosed sourcedSys (fun p q => stockToN init p = stockToN init q)
      (fun p q hpq _ =>
        ⟨fun hp => (stockToNIsZeroIff init q).mp (hpq.symm.trans ((stockToNIsZeroIff init p).mpr hp)),
         fun hq => (stockToNIsZeroIff init p).mp (hpq.trans ((stockToNIsZeroIff init q).mpr hq))⟩)
      (fun p q hpq op =>
        match op with
        | .add r =>
          calc stockToN init (.node p r .empty)
              = init.step (init.add (stockToN init p) init.zero) := rfl
            _ = init.step (stockToN init p) := congrArg init.step (init.addZeroRight _)
            _ = init.step (stockToN init q) := congrArg init.step hpq
            _ = init.step (init.add (stockToN init q) init.zero) := congrArg init.step (init.addZeroRight _).symm
        | .remove =>
          (stockToNRemove init p).trans
            ((congrArg (fun o => match o with | none => init.zero | some m => m) (congrArg init.predOpt hpq)).trans
              (stockToNRemove init q).symm))
      (calc stockToN init (sharedMerge (sourcedSys.addAct .srcA .empty) (sourcedSys.addAct .srcB .empty))
          = init.step (init.add (init.step (init.add init.zero init.zero)) init.zero) := rfl
        _ = init.step (init.step init.zero) :=
            congrArg init.step ((init.addZeroRight _).trans (congrArg init.step (init.addZeroRight _)))
        _ = init.step (init.add init.zero (init.step (init.add init.zero init.zero))) :=
            congrArg init.step ((init.addZeroLeft _).symm.trans
              (congrArg (fun k => init.add init.zero (init.step k)) (init.addZeroRight _).symm)))
  have hNo :
      ¬ BehEq sourcedSys
        (sharedMerge (sourcedSys.addAct .srcA .empty) (sourcedSys.addAct .srcA .empty))
        (stockJoin (sourcedSys.addAct .srcA .empty) (sourcedSys.addAct .srcA .empty)) :=
    fun hBeh => (behEqNow (behEqRemove hBeh) PUnit.unit).mp trivial
  exact ⟨hIndepAdd, hViolate, fun cert hClosed =>
    (agreeRefutesClosedCert
      (Agree := fun p q => BehEq sourcedSys p.1 q.1 ∧ BehEq sourcedSys p.2 q.2)
      (PropU := fun p => BehEq sourcedSys (sharedMerge p.1 p.2) (stockJoin p.1 p.2))
      (u₁ := (sourcedSys.addAct .srcA .empty, sourcedSys.addAct .srcB .empty))
      (u₂ := (sourcedSys.addAct .srcA .empty, sourcedSys.addAct .srcA .empty))
      hAgree hYes hNo cert hClosed).2.2⟩

/-! ## §5. Post-Hoc Adapters (explicitly outside §§1–4) -/

/-- Post-hoc model existence witness instantiating `InitialUnfolding` at `Nat`. -/
def natInitialUnfolding : InitialUnfolding Nat where
  zero := 0
  step := Nat.succ
  fold := fun {B} b t n => Nat.rec (motive := fun _ => B) b (fun _ acc => t acc) n
  foldZero := fun _ _ => rfl
  foldStep := fun _ _ _ => rfl
  foldUnique := fun {B} b t f h0 hs n =>
    Nat.rec (motive := fun k => f k = Nat.rec (motive := fun _ => B) b (fun _ acc => t acc) k)
      h0
      (fun k ih => (hs k).trans (congrArg t ih))
      n

/-- Adapter linking zero-`List` `BehEq` to `Dao.Core.Kernel.Continuation.Same` via
`Continuation.sameIffBestSound`. -/
theorem behEqIffContinuationSame {S : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem S I C) (s t : S) :
    BehEq U s t ↔ Continuation.Same (fun x op => U.applyOp op x) U.ask s t :=
  (Continuation.sameIffBestSound (fun x op => U.applyOp op x) U.ask s t).symm

end Dao.Core.Number.NumberGenesis
