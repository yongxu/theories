import Dao.Core.Meta
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Number.NumberGenesis

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Zero from Given Merge and Drain Laws and Observation Boundaries

**Main theorem.** `zeroIsBoundaryRelative`: on one `Bool × Bool` carrier with coordinatewise `Bool.or`, `(false, true)` is a boundary zero under channel-1 observation `worldB1` yet is neither neutral nor a boundary zero under two-channel observation `worldB2`.

**Main theorem.** `behavioralBridgeToNumberGenesis`: given a data-level boundary zero and modulo-`PreBehEq` operational laws `BehOpLaws`, the induced `UnitSystem` satisfies `SameUnit`, `UnitRetrievable`, `EmptySeparated`, and `drain z ~ z`.

## Honest Scope, Assumptions & Boundaries

This module gives a constructive (`Init`-only, without `funext`) Lean 4 formalization of zero without a given `empty`
field. If a merge is associative, cancellative and respects behavior, a drain terminates, stability
is decidable, and drain-stable states are idempotent under the merge, then the drain reaches a zero.
The module also shows how zero shifts with observation boundaries, and how it bridges back to
`Dao.Core.Number.NumberGenesis`.

- **§1 (Zero-Free Operational Signature & Decomposed Zero Qualities).**
  Defines `PreZeroSystem W I C` with `addAct`, `drainAct`, and `ask` only (no `empty` field).
  Defines synchronous behavioral equivalence `PreBehEq` via `Dao.Core.Kernel.Fixpoint.BestSound`
  on `(addAct i, drainAct)` steps preserving `Dao.Core.Kernel.Observation.ContextEq`, and shows
  `preBehEqIffUnitSystemBehEq` once any state `z` is pointed as `empty` with an explicit `seedTag`.
  Keeps four predicates strictly separated (without baking `NontrivialBoundary` into zero):
  `MergeCongruent`, `IsNeutral`, `DrainStable` (not an absorbing bottom), and
  `NontrivialBoundary`, plus composite `IsBoundaryZero := IsNeutral ∧ DrainStable`.
  Includes `boundaryZeroUniqueUpToBehEq` (`z₁ ~ merge z₁ z₂ ~ z₂`), explicitly documented as a
  basic unit uniqueness lemma rather than the origin proof.

- **§2 (Constructing a Zero from Given Merge and Drain Laws).**
  Under `MergeCongruent`, associativity (mod `PreBehEq`), and left/right cancellation (mod
  `PreBehEq`):
  - `neutralOfCancellativeIdempotent`: any idempotent `e ⋆ e ~ e` is globally two-sided neutral;
  - `neutralOfLocalNoEffect`: a single local no-effect observation `p ⋆ e ~ p` yields `e ⋆ e ~ e`
    and hence global `IsNeutral` (with symmetric left-handed variant);
  - `stabilizeFromDrain` and `boundaryZeroOfDrainStabilization` (plus no-effect variant): given
    an `Acc`-accessible terminating drain from an arbitrary starting state `x₀` and a constructive
    stability decision, constructs a data-level `{ z : W // IsBoundaryZero P merge z }` witness
    in `Type u` (not merely `∃ z` in `Prop`).
  Witnesses show neither hypothesis can be dropped: `boolOrIdempotentNotNeutralWitness` (idempotent
  `true` under `Bool.or` fails neutrality and cancellation) and `noBoundaryZeroInStrictMergeWitness`
  (strictly incrementing associative cancellative semigroup `PosTally` has no neutral state at all,
  even though it has a `DrainStable` state).

- **§3 (Three-Way Boundary Shift on One `Bool × Bool` World).**
  Fixes one physical carrier `Bool × Bool` with coordinatewise `Bool.or` merge and channel-2 drain,
  paired with three observation boundaries: `worldB1` (channel 1 only), `worldB2` (both channels),
  and `worldB0` (constant `True` query). Proves:
  - `zeroIsBoundaryRelative`: `(false, true)` is `IsBoundaryZero` under `worldB1` yet neither
    `IsNeutral` nor `IsBoundaryZero` under `worldB2`;
  - `wideningBoundarySplitsZero`: widening `worldB1 → worldB2` splits `(false, false)` from
    `(false, true)` directly via `Dao.Core.Kernel.Observation.wideningRefinesSeparates`;
  - `partialShrinkMergesNonzeroWithZero`: shrinking `worldB2 → worldB1` merges non-zero
    `(false, true)` into the zero class while preserving `NontrivialBoundary`;
  - `totalShrinkDestroysNontriviality`: shrinking to `worldB0` destroys `NontrivialBoundary`
    and collapses every state into `IsBoundaryZero`.

- **§4 (Two Honest Bridges to `NumberGenesis`).**
  - Bridge 1 (`strictBridgeToNumberGenesis`): from data-level `{ z : W // IsBoundaryZero ... z }`,
    explicit 5-field `LocalOpLaws`, `(cEmpty, hObs)`, and `seedTag`, induces `UnitSystem` and
    invokes `sameUnitOfLocalOpLaws`, `unitRetrievableOfLocalOpLaws`,
    `emptySeparatedOfLocalOpLaws`, and `removeEmptyBehEqOfLocalOpLaws`.
  - Bridge 2 (`behavioralBridgeToNumberGenesis`): assuming only modulo-`PreBehEq` laws
    (`BehOpLaws`), proves `SameUnit`, `UnitRetrievable`, `EmptySeparated`, and `drain z ~ z`
    via the `BehEq`-saturated synchronous generative relation `BehSyncGen`.
  - Subsequent representation theorem (`behBridgeIterAddBijection`): **additionally requires an
    external `(init : InitialUnfolding N)`**, plugging into `NumberGenesis` §3
    (`iterAddInjIffBehEq`, `reachAllCoveredByIterAdd`) with coverage restricted to `ReachAll`
    states modulo `BehEq`.
  - Two minimal bridge-failure countermodels: `boolOrDrainCollapseFailsRetrieval` (valid zero and
    1-step drain, fails `UnitRetrievable`) and `idOpsFailEmptySeparation` (strict retrieval, fails
    `EmptySeparated`).

**Zero `Nat` / `List` / `Fin` discipline (handwritten code vs compiler-generated):** All handwritten
definitions, propositions, and proof implementations in this module avoid `Nat`, `List`, and `Fin`
(transitive imports `Observation`, `Fixpoint`, and `NumberGenesis` §5 contain them in unrelated
sections). Note honestly that `genSizeOf` / `genSizeOfSpec` remain at Lean `v4.30.0-rc2` defaults
(`true`), so compiler-generated `Nat`-valued `SizeOf` declarations exist for data inductives in
this module; `collectAxioms` does not exclude those.

**Assumed / Not Proved:**
- Carrier types (`Bool`, `Bool × Bool`, `PosTally`), explicit merge/drain operators, and
  impredicative `Prop` fixed points (`Lfp`, `Gfp`) are formal mathematical inputs; they do not
  derive discrete states from a continuous substrate.
- `boundaryZeroOfDrainStabilization` explicitly assumes a terminating drain (`Acc`), a
  constructive stability decision, a cancellative associative congruent merge, and idempotence (or
  local no-effect) at drain-stable states.
- `BehOpLaws` assumes modulo-`PreBehEq` retrieval, drain stability, zero-factoring observation,
  and non-collapse of `addAct`.
- **Open (`Q14`):** How bounded agents dynamically acquire or revise observation boundaries,
  drain operators, and cancellation-supporting merges without being pre-fed them; and whether
  the impredicative `Prop` fixed-point layer can be replaced by a purely predicative one.
-/

namespace Dao.Core.Number.ZeroBoundary

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Number.NumberGenesis

universe u v w

/-! ## §1. Zero-Free Operational Signature & Decomposed Zero Qualities -/

/-- Zero-free operational signature: offers `addAct`, `drainAct`, and `ask` without any
pre-supplied `empty` state. -/
structure PreZeroSystem (W : Type u) (I : Type v) (C : Type w) where
  addAct : I → W → W
  drainAct : W → W
  ask : C → W → Prop

/-- Apply a single external operation (`UnitOp I`) to a state of a `PreZeroSystem`. -/
def PreZeroSystem.applyOp {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) : UnitOp I → W → W
  | .add i, s => P.addAct i s
  | .remove, s => P.drainAct s

/-- Point any state `z` as `empty` (with explicit `seedTag`) to obtain a `UnitSystem`. -/
def PreZeroSystem.toUnitSystem {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (z : W) (seedTag : I) : UnitSystem W I C where
  empty := z
  addAct := P.addAct
  removeAct := P.drainAct
  ask := P.ask
  seedTag := seedTag

/-- Synchronous step applying the *same* external operation to both components. -/
def syncPreStep {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (p q : W × W) : Prop :=
  ∃ op : UnitOp I, q = (P.applyOp op p.1, P.applyOp op p.2)

/-- Zero-`List` coinductive behavioral equivalence via `Fixpoint.BestSound`. -/
def PreBehEq {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (x y : W) : Prop :=
  BestSound (syncPreStep P) (fun p => ContextEq P.ask p.1 p.2) (x, y)

/-- Pointing any state `z` with an explicit `seedTag` leaves behavioral equivalence literally
identical to `NumberGenesis.BehEq`. -/
theorem preBehEqIffUnitSystemBehEq {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (z : W) (seedTag : I) (x y : W) :
    PreBehEq P x y ↔ BehEq (P.toUnitSystem z seedTag) x y :=
  Iff.rfl

theorem preBehEqNow {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {x y : W} (h : PreBehEq P x y) : ContextEq P.ask x y :=
  (bestSoundFor (syncPreStep P) (fun p => ContextEq P.ask p.1 p.2)).2 (x, y) h

theorem preBehEqStep {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {x y : W} (h : PreBehEq P x y) (op : UnitOp I) :
    PreBehEq P (P.applyOp op x) (P.applyOp op y) :=
  (bestSoundFor (syncPreStep P) (fun p => ContextEq P.ask p.1 p.2)).1 (x, y) h
    (P.applyOp op x, P.applyOp op y) ⟨op, rfl⟩

theorem preBehEqAdd {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {x y : W} (h : PreBehEq P x y) (i : I) :
    PreBehEq P (P.addAct i x) (P.addAct i y) :=
  preBehEqStep h (.add i)

theorem preBehEqDrain {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {x y : W} (h : PreBehEq P x y) :
    PreBehEq P (P.drainAct x) (P.drainAct y) :=
  preBehEqStep h .remove

/-- Coinduction principle for `PreBehEq` directly on state pairs. -/
theorem preBehEqOfClosed {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (R : W → W → Prop)
    (hNow : ∀ x y, R x y → ContextEq P.ask x y)
    (hNext : ∀ x y, R x y → ∀ op, R (P.applyOp op x) (P.applyOp op y))
    {x y : W} (hR : R x y) : PreBehEq P x y :=
  have hSound : SoundFor (syncPreStep P) (fun p => R p.1 p.2)
      (fun p => ContextEq P.ask p.1 p.2) :=
    ⟨fun p hp _ hStep =>
      match hStep with
      | ⟨op, hEq⟩ => Eq.subst (motive := fun r => R r.1 r.2) hEq.symm (hNext p.1 p.2 hp op),
     fun p hp => hNow p.1 p.2 hp⟩
  hSound.withinBest (x, y) hR

theorem preBehEqRefl {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (x : W) : PreBehEq P x x :=
  preBehEqOfClosed P Eq
    (fun _ _ hEq c => Eq.subst (motive := fun z => P.ask c _ ↔ P.ask c z) hEq Iff.rfl)
    (fun _ _ hEq op => congrArg (P.applyOp op) hEq)
    rfl

theorem preBehEqOfEq {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) {x y : W} (h : x = y) : PreBehEq P x y :=
  Eq.subst (motive := fun z => PreBehEq P x z) h (preBehEqRefl P x)

theorem preBehEqSymm {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {x y : W} (h : PreBehEq P x y) : PreBehEq P y x :=
  preBehEqOfClosed P (fun a b => PreBehEq P b a)
    (fun _ _ hab c => (preBehEqNow hab c).symm)
    (fun _ _ hab op => preBehEqStep hab op)
    h

theorem preBehEqTrans {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {x y z : W}
    (h₁ : PreBehEq P x y) (h₂ : PreBehEq P y z) : PreBehEq P x z :=
  preBehEqOfClosed P (fun a c => ∃ b, PreBehEq P a b ∧ PreBehEq P b c)
    (fun _ _ ⟨_, hab, hbc⟩ c => (preBehEqNow hab c).trans (preBehEqNow hbc c))
    (fun _ _ ⟨b, hab, hbc⟩ op => ⟨P.applyOp op b, preBehEqStep hab op, preBehEqStep hbc op⟩)
    ⟨y, h₁, h₂⟩

/-- Whenever both operations respect `ContextEq P.ask`, immediate agreement implies `PreBehEq`. -/
theorem preBehEqOfContextEqClosed {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C)
    (hAdd : ∀ i x y, ContextEq P.ask x y → ContextEq P.ask (P.addAct i x) (P.addAct i y))
    (hDrain : ∀ x y, ContextEq P.ask x y → ContextEq P.ask (P.drainAct x) (P.drainAct y))
    {x y : W} (hCtx : ContextEq P.ask x y) : PreBehEq P x y :=
  preBehEqOfClosed P (ContextEq P.ask)
    (fun _ _ h => h)
    (fun a b h op =>
      match op with
      | .add i => hAdd i a b h
      | .remove => hDrain a b h)
    hCtx

/-- A binary merge respects behavioral equivalence in both arguments. -/
def MergeCongruent {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (merge : W → W → W) : Prop :=
  ∀ x₁ x₂ y₁ y₂, PreBehEq P x₁ x₂ → PreBehEq P y₁ y₂ →
    PreBehEq P (merge x₁ y₁) (merge x₂ y₂)

/-- Two-sided neutral element modulo `PreBehEq`. -/
def IsNeutral {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (merge : W → W → W) (z : W) : Prop :=
  ∀ x, PreBehEq P (merge z x) x ∧ PreBehEq P (merge x z) x

/-- Fixed point of `drainAct` modulo `PreBehEq` (drain stability, not an absorbing bottom). -/
def DrainStable {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (z : W) : Prop :=
  PreBehEq P (P.drainAct z) z

/-- The observation boundary separates at least two states. -/
def NontrivialBoundary {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) : Prop :=
  ∃ c x y, P.ask c x ∧ ¬ P.ask c y

/-- Composite boundary-relative zero: neutral for `merge` and stable under `drainAct`
(intentionally does not include `NontrivialBoundary`). -/
def IsBoundaryZero {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (merge : W → W → W) (z : W) : Prop :=
  IsNeutral P merge z ∧ DrainStable P z

/-- Basic unit uniqueness lemma: any two boundary zeros satisfy `z₁ ~ merge z₁ z₂ ~ z₂`.
This is a standard unit-uniqueness observation, not a genesis proof. -/
theorem boundaryZeroUniqueUpToBehEq {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W} {z₁ z₂ : W}
    (hz₁ : IsBoundaryZero P merge z₁) (hz₂ : IsBoundaryZero P merge z₂) :
    PreBehEq P z₁ (merge z₁ z₂) ∧
    PreBehEq P (merge z₁ z₂) z₂ ∧
    PreBehEq P z₁ z₂ :=
  have h1 : PreBehEq P z₁ (merge z₁ z₂) := preBehEqSymm (hz₂.1 z₁).2
  have h2 : PreBehEq P (merge z₁ z₂) z₂ := (hz₁.1 z₂).1
  ⟨h1, h2, preBehEqTrans h1 h2⟩

/-! ## §2. Operational Generation of Zero from Local Interaction -/

/-- Associativity of `merge` modulo `PreBehEq`. -/
def MergeAssoc {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (merge : W → W → W) : Prop :=
  ∀ x y z, PreBehEq P (merge (merge x y) z) (merge x (merge y z))

/-- Left cancellation of `merge` modulo `PreBehEq`. -/
def MergeLeftCancel {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (merge : W → W → W) : Prop :=
  ∀ a x y, PreBehEq P (merge a x) (merge a y) → PreBehEq P x y

/-- Right cancellation of `merge` modulo `PreBehEq`. -/
def MergeRightCancel {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (merge : W → W → W) : Prop :=
  ∀ a x y, PreBehEq P (merge x a) (merge y a) → PreBehEq P x y

/-- Under congruent, associative, two-sided cancellative merge, any idempotent `e ⋆ e ~ e` is
automatically a global two-sided neutral element. -/
theorem neutralOfCancellativeIdempotent {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W}
    (hCong : MergeCongruent P merge)
    (hAssoc : MergeAssoc P merge)
    (hLC : MergeLeftCancel P merge)
    (hRC : MergeRightCancel P merge)
    {e : W} (hIdem : PreBehEq P (merge e e) e) :
    IsNeutral P merge e :=
  fun x =>
    have hLeft : PreBehEq P (merge e x) x :=
      hLC e (merge e x) x
        (preBehEqTrans
          (preBehEqSymm (hAssoc e e x))
          (hCong (merge e e) e x x hIdem (preBehEqRefl P x)))
    have hRight : PreBehEq P (merge x e) x :=
      hRC e (merge x e) x
        (preBehEqTrans
          (hAssoc x e e)
          (hCong x x (merge e e) e (preBehEqRefl P x) hIdem))
    ⟨hLeft, hRight⟩

/-- Observing a single local right no-effect interaction `p ⋆ e ~ p` under congruent, associative,
cancellative merge forces `e ⋆ e ~ e` and hence global two-sided neutrality. -/
theorem neutralOfLocalNoEffect {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W}
    (hCong : MergeCongruent P merge)
    (hAssoc : MergeAssoc P merge)
    (hLC : MergeLeftCancel P merge)
    (hRC : MergeRightCancel P merge)
    {p e : W} (hNoEff : PreBehEq P (merge p e) p) :
    PreBehEq P (merge e e) e ∧ IsNeutral P merge e :=
  have hIdem : PreBehEq P (merge e e) e :=
    hLC p (merge e e) e
      (preBehEqTrans
        (preBehEqSymm (hAssoc p e e))
        (hCong (merge p e) p e e hNoEff (preBehEqRefl P e)))
  ⟨hIdem, neutralOfCancellativeIdempotent hCong hAssoc hLC hRC hIdem⟩

/-- Symmetric left-handed version: observing `e ⋆ p ~ p` forces `e ⋆ e ~ e` and global
two-sided neutrality. -/
theorem neutralOfLocalNoEffectLeft {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W}
    (hCong : MergeCongruent P merge)
    (hAssoc : MergeAssoc P merge)
    (hLC : MergeLeftCancel P merge)
    (hRC : MergeRightCancel P merge)
    {p e : W} (hNoEff : PreBehEq P (merge e p) p) :
    PreBehEq P (merge e e) e ∧ IsNeutral P merge e :=
  have hIdem : PreBehEq P (merge e e) e :=
    hRC p (merge e e) e
      (preBehEqTrans
        (hAssoc e e p)
        (hCong e e (merge e p) p (preBehEqRefl P e) hNoEff))
  ⟨hIdem, neutralOfCancellativeIdempotent hCong hAssoc hLC hRC hIdem⟩

/-- Strict drain step relation oriented for `Acc` recursion: `y = drainAct x` when `x` is not yet
`DrainStable`. -/
def DrainStep {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (y x : W) : Prop :=
  y = P.drainAct x ∧ ¬ DrainStable P x

/-- Data-level drain stabilization from an `Acc`-accessible starting state using a constructive
stability decision (`Decidable (DrainStable P x)`). -/
def stabilizeFromDrain {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C}
    (decStable : ∀ x : W, Decidable (DrainStable P x))
    (x₀ : W) (hAcc : Acc (DrainStep P) x₀) : { z : W // DrainStable P z } :=
  Acc.rec
    (motive := fun _ _ => { z : W // DrainStable P z })
    (fun w _ ih =>
      match decStable w with
      | isTrue hStab => ⟨w, hStab⟩
      | isFalse hNotStab => ih (P.drainAct w) ⟨rfl, hNotStab⟩)
    hAcc

/-- Data-level construction of a boundary zero from an arbitrary accessible state `x₀` when
drain-stable states are idempotent under a congruent, associative, cancellative merge. -/
def boundaryZeroOfDrainStabilization {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W}
    (hCong : MergeCongruent P merge)
    (hAssoc : MergeAssoc P merge)
    (hLC : MergeLeftCancel P merge)
    (hRC : MergeRightCancel P merge)
    (decStable : ∀ x : W, Decidable (DrainStable P x))
    (hIdemStable : ∀ z, DrainStable P z → PreBehEq P (merge z z) z)
    (x₀ : W) (hAcc : Acc (DrainStep P) x₀) :
    { z : W // IsBoundaryZero P merge z } :=
  let w := stabilizeFromDrain decStable x₀ hAcc
  ⟨w.val, neutralOfCancellativeIdempotent hCong hAssoc hLC hRC (hIdemStable w.val w.property),
    w.property⟩

/-- Variant of `boundaryZeroOfDrainStabilization` driven by a local right no-effect interaction at
drain-stable states instead of assuming idempotence directly. -/
def boundaryZeroOfDrainStabilizationNoEffect {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W}
    (hCong : MergeCongruent P merge)
    (hAssoc : MergeAssoc P merge)
    (hLC : MergeLeftCancel P merge)
    (hRC : MergeRightCancel P merge)
    (decStable : ∀ x : W, Decidable (DrainStable P x))
    (hNoEffStable : ∀ z, DrainStable P z → ∃ p, PreBehEq P (merge p z) p)
    (x₀ : W) (hAcc : Acc (DrainStep P) x₀) :
    { z : W // IsBoundaryZero P merge z } :=
  let w := stabilizeFromDrain decStable x₀ hAcc
  ⟨w.val,
    match hNoEffStable w.val w.property with
    | ⟨_, hNoEff⟩ => (neutralOfLocalNoEffect hCong hAssoc hLC hRC hNoEff).2,
    w.property⟩

private theorem boolTrueNeFalse : true ≠ false :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h trivial

private theorem boolFalseNeTrue : false ≠ true :=
  fun h => boolTrueNeFalse h.symm

/-- Minimal system on `Bool` observing truth directly, with identity `addAct` and `drainAct`. -/
def boolIdSys : PreZeroSystem Bool PUnit.{1} PUnit.{1} where
  addAct := fun _ b => b
  drainAct := fun b => b
  ask := fun _ b => b = true

private theorem boolIdBehEqIffEq (x y : Bool) : PreBehEq boolIdSys x y ↔ x = y :=
  ⟨fun h =>
    match x, y with
    | true, true => rfl
    | false, false => rfl
    | true, false => False.elim (boolFalseNeTrue ((preBehEqNow h PUnit.unit).mp rfl))
    | false, true => False.elim (boolFalseNeTrue ((preBehEqNow h PUnit.unit).mpr rfl)),
   preBehEqOfEq boolIdSys⟩

/-- Countermodel showing cancellation cannot be dropped from `neutralOfCancellativeIdempotent`:
under `Bool.or`, `true` is idempotent and drain-stable, yet fails left cancellation and is not
neutral. -/
theorem boolOrIdempotentNotNeutralWitness :
    MergeCongruent boolIdSys Bool.or ∧
    MergeAssoc boolIdSys Bool.or ∧
    PreBehEq boolIdSys (Bool.or true true) true ∧
    DrainStable boolIdSys true ∧
    ¬ MergeLeftCancel boolIdSys Bool.or ∧
    ¬ IsNeutral boolIdSys Bool.or true :=
  have hCong : MergeCongruent boolIdSys Bool.or :=
    fun x₁ x₂ y₁ y₂ hx hy =>
      (boolIdBehEqIffEq _ _).mpr <|
        Eq.subst (motive := fun a => Bool.or x₁ y₁ = Bool.or a y₂)
          ((boolIdBehEqIffEq x₁ x₂).mp hx)
          (Eq.subst (motive := fun b => Bool.or x₁ y₁ = Bool.or x₁ b)
            ((boolIdBehEqIffEq y₁ y₂).mp hy) rfl)
  have hAssoc : MergeAssoc boolIdSys Bool.or :=
    fun x y z =>
      (boolIdBehEqIffEq _ _).mpr <|
        match x, y, z with
        | false, false, false => rfl
        | false, false, true => rfl
        | false, true, false => rfl
        | false, true, true => rfl
        | true, false, false => rfl
        | true, false, true => rfl
        | true, true, false => rfl
        | true, true, true => rfl
  have hNotLC : ¬ MergeLeftCancel boolIdSys Bool.or :=
    fun hLC =>
      boolTrueNeFalse ((boolIdBehEqIffEq true false).mp (hLC true true false (preBehEqRefl boolIdSys true)))
  have hNotNeut : ¬ IsNeutral boolIdSys Bool.or true :=
    fun hNeut =>
      boolTrueNeFalse ((boolIdBehEqIffEq true false).mp (hNeut false).1)
  ⟨hCong, hAssoc, preBehEqRefl boolIdSys true, preBehEqRefl boolIdSys true, hNotLC, hNotNeut⟩

/-- Strictly positive unary tally (zero `Nat`, zero `List`, zero `Fin`). -/
inductive PosTally : Type where
  | one : PosTally
  | next : PosTally → PosTally

/-- Strictly incrementing associative cancellative merge on `PosTally`. -/
def posAdd : PosTally → PosTally → PosTally
  | .one, y => .next y
  | .next x, y => .next (posAdd x y)

def posIsOne : PosTally → Prop
  | .one => True
  | .next _ => False

def posDrain : PosTally → PosTally
  | .one => .one
  | .next x => x

/-- Operational system on `PosTally` observing minimality (`one`), with incrementing `addAct`
and decrementing `drainAct`. -/
def posStrictSys : PreZeroSystem PosTally PUnit.{1} PUnit.{1} where
  addAct := fun _ x => .next x
  drainAct := posDrain
  ask := fun _ x => posIsOne x

private theorem posAddNeOne (x y : PosTally) : posAdd x y ≠ .one :=
  match x with
  | .one => fun h => Eq.subst (motive := fun t => match t with | .one => True | .next _ => False) h.symm trivial
  | .next _ => fun h => Eq.subst (motive := fun t => match t with | .one => True | .next _ => False) h.symm trivial

private theorem posAddAssoc : ∀ x y z : PosTally, posAdd (posAdd x y) z = posAdd x (posAdd y z)
  | .one, _, _ => rfl
  | .next x, y, z => congrArg PosTally.next (posAddAssoc x y z)

private theorem posNextInj {x y : PosTally} (h : PosTally.next x = PosTally.next y) : x = y :=
  congrArg posDrain h

private theorem posBehEqIffEq : ∀ x y : PosTally, PreBehEq posStrictSys x y → x = y
  | .one, .one, _ => rfl
  | .one, .next _, h => False.elim ((preBehEqNow h PUnit.unit).mp trivial)
  | .next _, .one, h => False.elim ((preBehEqNow h PUnit.unit).mpr trivial)
  | .next x, .next y, h => congrArg PosTally.next (posBehEqIffEq x y (preBehEqDrain h))

private theorem posAddLeftCancel : ∀ a x y : PosTally, posAdd a x = posAdd a y → x = y
  | .one, _, _, h => posNextInj h
  | .next a, x, y, h => posAddLeftCancel a x y (posNextInj h)

private theorem posAddOneRight : ∀ x : PosTally, posAdd x .one = .next x
  | .one => rfl
  | .next x => congrArg PosTally.next (posAddOneRight x)

private theorem posAddNextRight : ∀ x y : PosTally, posAdd x (.next y) = .next (posAdd x y)
  | .one, _ => rfl
  | .next x, y => congrArg PosTally.next (posAddNextRight x y)

private theorem posAddComm : ∀ x y : PosTally, posAdd x y = posAdd y x
  | .one, y => (posAddOneRight y).symm
  | .next x, y => (congrArg PosTally.next (posAddComm x y)).trans (posAddNextRight y x).symm

/-- Countermodel showing idempotence / local no-effect cannot be dropped: `posStrictSys` has an
associative, congruent, two-sided cancellative merge and a `DrainStable` state (`.one`), yet NO
`PreBehEq`-neutral state (and thus NO `IsBoundaryZero`) exists. -/
theorem noBoundaryZeroInStrictMergeWitness :
    MergeCongruent posStrictSys posAdd ∧
    MergeAssoc posStrictSys posAdd ∧
    MergeLeftCancel posStrictSys posAdd ∧
    MergeRightCancel posStrictSys posAdd ∧
    DrainStable posStrictSys .one ∧
    (¬ ∃ z : PosTally, IsNeutral posStrictSys posAdd z) ∧
    (¬ ∃ z : PosTally, IsBoundaryZero posStrictSys posAdd z) :=
  have hCong : MergeCongruent posStrictSys posAdd :=
    fun x₁ x₂ y₁ y₂ hx hy =>
      preBehEqOfEq posStrictSys <|
        Eq.subst (motive := fun a => posAdd x₁ y₁ = posAdd a y₂)
          (posBehEqIffEq x₁ x₂ hx)
          (Eq.subst (motive := fun b => posAdd x₁ y₁ = posAdd x₁ b)
            (posBehEqIffEq y₁ y₂ hy) rfl)
  have hAssoc : MergeAssoc posStrictSys posAdd :=
    fun x y z => preBehEqOfEq posStrictSys (posAddAssoc x y z)
  have hLC : MergeLeftCancel posStrictSys posAdd :=
    fun a x y h => preBehEqOfEq posStrictSys (posAddLeftCancel a x y (posBehEqIffEq _ _ h))
  have hRC : MergeRightCancel posStrictSys posAdd :=
    fun a x y h =>
      preBehEqOfEq posStrictSys <|
        posAddLeftCancel a x y ((posAddComm a x).trans ((posBehEqIffEq _ _ h).trans (posAddComm y a)))
  have hNoNeut : ¬ ∃ z : PosTally, IsNeutral posStrictSys posAdd z :=
    fun ⟨z, hz⟩ =>
      posAddNeOne z .one (posBehEqIffEq (posAdd z .one) .one (hz .one).1)
  have hNoZero : ¬ ∃ z : PosTally, IsBoundaryZero posStrictSys posAdd z :=
    fun ⟨z, hz⟩ => hNoNeut ⟨z, hz.1⟩
  ⟨hCong, hAssoc, hLC, hRC, preBehEqRefl posStrictSys .one, hNoNeut, hNoZero⟩

/-! ## §3. Three-Way Boundary Shift on One `Bool × Bool` World -/

/-- Coordinatewise `Bool.or` merge on a single two-channel physical world `Bool × Bool`. -/
def twoChanMerge (a b : Bool × Bool) : Bool × Bool :=
  (Bool.or a.1 b.1, Bool.or a.2 b.2)

/-- Physical drain clearing channel 2 while preserving channel 1. -/
def twoChanDrain (a : Bool × Bool) : Bool × Bool :=
  (a.1, false)

/-- Query index for observing both channels of `Bool × Bool`. -/
inductive TwoChanQuery : Type where
  | ch1
  | ch2

/-- Boundary `B₁`: observes channel 1 only. -/
def worldB1 : PreZeroSystem (Bool × Bool) PUnit.{1} PUnit.{1} where
  addAct := fun _ p => p
  drainAct := twoChanDrain
  ask := fun _ p => p.1 = true

/-- Boundary `B₂`: observes both channel 1 and channel 2. -/
def worldB2 : PreZeroSystem (Bool × Bool) PUnit.{1} TwoChanQuery where
  addAct := fun _ p => p
  drainAct := twoChanDrain
  ask := fun q p =>
    match q with
    | .ch1 => p.1 = true
    | .ch2 => p.2 = true

/-- Boundary `B₀`: trivial constant query observing neither channel. -/
def worldB0 : PreZeroSystem (Bool × Bool) PUnit.{1} PUnit.{1} where
  addAct := fun _ p => p
  drainAct := twoChanDrain
  ask := fun _ _ => True

private theorem boolEqOfTrueIff {a b : Bool} (h : a = true ↔ b = true) : a = b :=
  match a, b with
  | true, true => rfl
  | false, false => rfl
  | true, false => False.elim (boolFalseNeTrue (h.mp rfl))
  | false, true => False.elim (boolFalseNeTrue (h.mpr rfl))

theorem worldB1BehEqIff (x y : Bool × Bool) : PreBehEq worldB1 x y ↔ x.1 = y.1 :=
  ⟨fun h => boolEqOfTrueIff (preBehEqNow h PUnit.unit),
   fun h1 =>
     preBehEqOfContextEqClosed worldB1
       (fun _ _ _ h => h)
       (fun _ _ h => h)
       (fun _ => Eq.subst (motive := fun b => x.1 = true ↔ b = true) h1 Iff.rfl)⟩

theorem worldB2BehEqIff (x y : Bool × Bool) : PreBehEq worldB2 x y ↔ x = y :=
  ⟨fun h =>
    have h1 : x.1 = y.1 := boolEqOfTrueIff (preBehEqNow h .ch1)
    have h2 : x.2 = y.2 := boolEqOfTrueIff (preBehEqNow h .ch2)
    match x, y, h1, h2 with
    | (x₁, x₂), (_, y₂), h1, h2 =>
      Eq.subst (motive := fun a => (x₁, x₂) = (a, y₂)) h1
        (Eq.subst (motive := fun b => (x₁, x₂) = (x₁, b)) h2 rfl),
   preBehEqOfEq worldB2⟩

theorem worldB0BehEq (x y : Bool × Bool) : PreBehEq worldB0 x y :=
  preBehEqOfContextEqClosed worldB0
    (fun _ _ _ h => h)
    (fun _ _ h => h)
    (fun _ => Iff.rfl)

theorem worldB2RefinesWorldB1 (x y : Bool × Bool) :
    PreBehEq worldB2 x y → PreBehEq worldB1 x y :=
  fun h => (worldB1BehEqIff x y).mpr (congrArg Prod.fst ((worldB2BehEqIff x y).mp h))

private theorem boolOrFalseLeft (b : Bool) : Bool.or false b = b := rfl
private theorem boolOrFalseRight : ∀ b : Bool, Bool.or b false = b
  | false => rfl
  | true => rfl

/-- Zero is relative to the observation boundary: `(false, true)` is a full `IsBoundaryZero`
under `worldB1`, yet fails both `IsNeutral` and `IsBoundaryZero` under `worldB2` (where
`(false, false)` is the boundary zero). -/
theorem zeroIsBoundaryRelative :
    IsBoundaryZero worldB1 twoChanMerge (false, true) ∧
    IsBoundaryZero worldB2 twoChanMerge (false, false) ∧
    ¬ IsNeutral worldB2 twoChanMerge (false, true) ∧
    ¬ IsBoundaryZero worldB2 twoChanMerge (false, true) :=
  have hB1Neut : IsNeutral worldB1 twoChanMerge (false, true) :=
    fun x =>
      ⟨(worldB1BehEqIff _ _).mpr (boolOrFalseLeft x.1),
       (worldB1BehEqIff _ _).mpr (boolOrFalseRight x.1)⟩
  have hB1Drain : DrainStable worldB1 (false, true) :=
    (worldB1BehEqIff _ _).mpr rfl
  have hB2Zero00 : IsBoundaryZero worldB2 twoChanMerge (false, false) :=
    ⟨fun x =>
      ⟨(worldB2BehEqIff _ _).mpr (match x with
          | (a, b) =>
            Eq.subst (motive := fun u => (Bool.or false a, Bool.or false b) = (u, b))
              (boolOrFalseLeft a)
              (Eq.subst (motive := fun v => (Bool.or false a, Bool.or false b) = (Bool.or false a, v))
                (boolOrFalseLeft b) rfl)),
       (worldB2BehEqIff _ _).mpr (match x with
          | (a, b) =>
            Eq.subst (motive := fun u => (Bool.or a false, Bool.or b false) = (u, b))
              (boolOrFalseRight a)
              (Eq.subst (motive := fun v => (Bool.or a false, Bool.or b false) = (Bool.or a false, v))
                (boolOrFalseRight b) rfl))⟩,
     (worldB2BehEqIff _ _).mpr rfl⟩
  have hB2NotNeut : ¬ IsNeutral worldB2 twoChanMerge (false, true) :=
    fun hNeut =>
      boolTrueNeFalse (congrArg Prod.snd ((worldB2BehEqIff _ _).mp (hNeut (false, false)).1))
  ⟨⟨hB1Neut, hB1Drain⟩, hB2Zero00, hB2NotNeut, fun h => hB2NotNeut h.1⟩

/-- Widening the observation boundary from `worldB1` to `worldB2` strictly separates the merged
`worldB1`-zero pair `(false, false)` vs `(false, true)`, via `Observation.wideningRefinesSeparates`. -/
theorem wideningBoundarySplitsZero :
    let ch2Zero : Bool × Bool → Prop := fun p => p.2 = false
    (∀ cert : Bool × Bool → Prop, Closed (PreBehEq worldB1) cert → Closed (PreBehEq worldB2) cert) ∧
    (¬ ∃ cert : Bool × Bool → Prop, Closed (PreBehEq worldB1) cert ∧ ∀ u, cert u ↔ ch2Zero u) ∧
    (¬ PreBehEq worldB2 (false, false) (false, true)) ∧
    (∃ x y, PreBehEq worldB1 x y ∧ ¬ PreBehEq worldB2 x y) :=
  let ch2Zero : Bool × Bool → Prop := fun p => p.2 = false
  have hCoarse : PreBehEq worldB1 (false, false) (false, true) :=
    (worldB1BehEqIff _ _).mpr rfl
  have hWideCert : ∃ cert : Bool × Bool → Prop, Closed (PreBehEq worldB2) cert ∧ ∀ u, cert u ↔ ch2Zero u :=
    ⟨ch2Zero,
     fun x hx y hEq => Eq.subst (motive := ch2Zero) ((worldB2BehEqIff x y).mp hEq) hx,
     fun _ => Iff.rfl⟩
  wideningRefinesSeparates (AgreeCoarse := PreBehEq worldB1) (AgreeWide := PreBehEq worldB2)
    (PropU := ch2Zero) worldB2RefinesWorldB1 hCoarse rfl boolTrueNeFalse hWideCert

/-- Partially shrinking the boundary from `worldB2` to `worldB1` merges the non-zero state
`(false, true)` into the `(false, false)` zero class while preserving `NontrivialBoundary`. -/
theorem partialShrinkMergesNonzeroWithZero :
    (∀ x y, PreBehEq worldB2 x y → PreBehEq worldB1 x y) ∧
    (¬ PreBehEq worldB2 (false, true) (false, false)) ∧
    PreBehEq worldB1 (false, true) (false, false) ∧
    NontrivialBoundary worldB1 :=
  ⟨worldB2RefinesWorldB1,
   fun h => boolTrueNeFalse (congrArg Prod.snd ((worldB2BehEqIff _ _).mp h)),
   (worldB1BehEqIff _ _).mpr rfl,
   ⟨PUnit.unit, (true, false), (false, false), rfl, boolFalseNeTrue⟩⟩

/-- Totally shrinking the boundary to `worldB0` destroys `NontrivialBoundary` and collapses every
state into `IsBoundaryZero`. -/
theorem totalShrinkDestroysNontriviality :
    (∀ x y, PreBehEq worldB1 x y → PreBehEq worldB0 x y) ∧
    ¬ NontrivialBoundary worldB0 ∧
    (∀ z : Bool × Bool, IsBoundaryZero worldB0 twoChanMerge z) :=
  ⟨fun x y _ => worldB0BehEq x y,
   fun ⟨_, _, _, _, hNot⟩ => hNot trivial,
   fun _ => ⟨fun _ => ⟨worldB0BehEq _ _, worldB0BehEq _ _⟩, worldB0BehEq _ _⟩⟩

/-! ## §4. Two Honest Bridges to `NumberGenesis` -/

/-- Bridge 1 (strict `LocalOpLaws` bridge): given a data-level boundary zero, an explicit
`seedTag`, all five `LocalOpLaws` fields on the induced `UnitSystem`, and an emptiness query
`(cEmpty, hObs)`, derives `SameUnit`, `UnitRetrievable`, `EmptySeparated`, and drain-zero
equivalence directly via `NumberGenesis` §1. -/
theorem strictBridgeToNumberGenesis {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W}
    (wz : { z : W // IsBoundaryZero P merge z }) (seedTag : I)
    {isEmpty : W → Prop}
    (hLaws : LocalOpLaws (P.toUnitSystem wz.val seedTag) isEmpty)
    (cEmpty : C) (hObs : ∀ s, P.ask cEmpty s ↔ isEmpty s) :
    let U := P.toUnitSystem wz.val seedTag
    SameUnit U ∧
    UnitRetrievable U ∧
    EmptySeparated U ∧
    BehEq U (U.removeAct U.empty) U.empty :=
  ⟨sameUnitOfLocalOpLaws hLaws,
   unitRetrievableOfLocalOpLaws hLaws,
   emptySeparatedOfLocalOpLaws hLaws cEmpty hObs,
   removeEmptyBehEqOfLocalOpLaws hLaws⟩

/-- Modulo-`PreBehEq` operational laws required for the behavioral bridge to `NumberGenesis`. -/
structure BehOpLaws {W : Type u} {I : Type v} {C : Type w}
    (P : PreZeroSystem W I C) (z : W) : Prop where
  drainAdd : ∀ i x, PreBehEq P (P.drainAct (P.addAct i x)) x
  drainZero : PreBehEq P (P.drainAct z) z
  askFactorsBeh : ∀ c s t, (PreBehEq P s z ↔ PreBehEq P t z) → (P.ask c s ↔ P.ask c t)
  addNotBehZero : ∀ i x, ¬ PreBehEq P (P.addAct i x) z

/-- `BehEq`-saturated closure of `NumberGenesis.SyncGen`, needed when retrieval holds only modulo
behavioral equivalence rather than strict equality. -/
def BehSyncGen {W : Type u} {I : Type v} {C : Type w}
    (U : UnitSystem W I C) (p : W × W) : Prop :=
  ∃ x y, BehEq U p.1 x ∧ SyncGen U (x, y) ∧ BehEq U y p.2

/-- `BehSyncGen U` is `SoundFor` current question agreement under synchronous same-operation steps,
using only modulo-`PreBehEq` laws (`BehOpLaws`). -/
theorem behSyncGenSoundFor {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {z : W} (seedTag : I) (hLaws : BehOpLaws P z) :
    let U := P.toUnitSystem z seedTag
    SoundFor (syncUnitStep U) (BehSyncGen U) (fun p => ContextEq U.ask p.1 p.2) :=
  let U := P.toUnitSystem z seedTag
  ⟨fun _ ⟨x, y, hL, hGen, hR⟩ _ hStep =>
    match hStep with
    | ⟨.add k, hEq⟩ =>
      Eq.subst (motive := BehSyncGen U) hEq.symm
        ⟨U.addAct k x, U.addAct k y,
         behEqAdd hL k, syncGenAdd k k hGen, behEqAdd hR k⟩
    | ⟨.remove, hEq⟩ =>
      Eq.subst (motive := BehSyncGen U) hEq.symm <|
        match lfpPostfixed (syncGenOpMono U) (x, y) hGen with
        | .inl ⟨hx, hy⟩ =>
          ⟨z, z,
           behEqTrans (behEqRemove hL)
             (Eq.subst (motive := fun w => BehEq U (U.removeAct w) z) hx.symm hLaws.drainZero),
           syncGenEmpty U,
           behEqTrans
             (behEqSymm (Eq.subst (motive := fun w => BehEq U (U.removeAct w) z) hy.symm hLaws.drainZero))
             (behEqRemove hR)⟩
        | .inr ⟨i, j, x', y', hxy', hx, hy⟩ =>
          ⟨x', y',
           behEqTrans (behEqRemove hL)
             (Eq.subst (motive := fun w => BehEq U (U.removeAct w) x') hx.symm (hLaws.drainAdd i x')),
           hxy',
           behEqTrans
             (behEqSymm (Eq.subst (motive := fun w => BehEq U (U.removeAct w) y') hy.symm (hLaws.drainAdd j y')))
             (behEqRemove hR)⟩,
   fun _ ⟨x, y, hL, hGen, hR⟩ c =>
    have hMid : U.ask c x ↔ U.ask c y :=
      match lfpPostfixed (syncGenOpMono U) (x, y) hGen with
      | .inl ⟨hx, hy⟩ =>
        hLaws.askFactorsBeh c x y
          ⟨fun _ => Eq.subst (motive := fun w => PreBehEq P w z) hy.symm (preBehEqRefl P z),
           fun _ => Eq.subst (motive := fun w => PreBehEq P w z) hx.symm (preBehEqRefl P z)⟩
      | .inr ⟨i, j, x', y', _, hx, hy⟩ =>
        hLaws.askFactorsBeh c x y
          ⟨fun h => False.elim (hLaws.addNotBehZero i x' (Eq.subst (motive := fun w => PreBehEq P w z) hx h)),
           fun h => False.elim (hLaws.addNotBehZero j y' (Eq.subst (motive := fun w => PreBehEq P w z) hy h))⟩
    (behEqNow hL c).trans (hMid.trans (behEqNow hR c))⟩

theorem sameUnitOfBehOpLaws {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {z : W} (seedTag : I) (hLaws : BehOpLaws P z) :
    SameUnit (P.toUnitSystem z seedTag) :=
  let U := P.toUnitSystem z seedTag
  fun i j x hx =>
    (behSyncGenSoundFor seedTag hLaws).withinBest (U.addAct i x, U.addAct j x)
      ⟨U.addAct i x, U.addAct j x,
       behEqRefl U _,
       syncGenAdd i j (addReachDiagSyncGen hx),
       behEqRefl U _⟩

/-- Bridge 2 (behavioral `BehOpLaws` bridge): assuming only modulo-`PreBehEq` laws (no strict
equality retrieval and no external `isEmpty` predicate), derives `SameUnit`, `UnitRetrievable`,
`EmptySeparated`, and `drain z ~ z` on the induced `UnitSystem`. -/
theorem behavioralBridgeToNumberGenesis {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W}
    (wz : { z : W // IsBoundaryZero P merge z }) (seedTag : I)
    (hLaws : BehOpLaws P wz.val) :
    let U := P.toUnitSystem wz.val seedTag
    SameUnit U ∧
    UnitRetrievable U ∧
    EmptySeparated U ∧
    BehEq U (U.removeAct U.empty) U.empty :=
  ⟨sameUnitOfBehOpLaws seedTag hLaws,
   fun i x _ => hLaws.drainAdd i x,
   fun i x _ => hLaws.addNotBehZero i x,
   wz.property.2⟩

/-- Direct handoff from Bridge 2 (`BehOpLaws`) into `NumberGenesis` §3: `iterAdd` gives an exact
injective correspondence with any `InitialUnfolding N` and covers all `ReachAll` states. -/
theorem behBridgeIterAddBijection {N : Type u} {W : Type u} {I : Type v} {C : Type w}
    {P : PreZeroSystem W I C} {merge : W → W → W}
    (wz : { z : W // IsBoundaryZero P merge z }) (seedTag : I)
    (hLaws : BehOpLaws P wz.val) (init : InitialUnfolding N) :
    let U := P.toUnitSystem wz.val seedTag
    (∀ n₁ n₂ : N, n₁ = n₂ ↔ BehEq U (iterAdd U init seedTag n₁) (iterAdd U init seedTag n₂)) ∧
    (∀ s : W, ReachAll U s → ∃ n : N, BehEq U s (iterAdd U init seedTag n)) :=
  have hB := behavioralBridgeToNumberGenesis wz seedTag hLaws
  ⟨iterAddInjIffBehEq init hB.1 hB.2.1 hB.2.2.1 seedTag,
   fun _ hs => reachAllCoveredByIterAdd init hB.1 hB.2.1 hB.2.2.2 hs⟩

/-- Bridge-failure countermodel 1: `Bool` with `Bool.or`, `z = false`, `add := const true`, and
`drain := const false` yields a valid boundary zero, empty separation, and 1-step drain collapse,
yet fails `UnitRetrievable`. -/
def boolOrCollapseSys : PreZeroSystem Bool PUnit.{1} PUnit.{1} where
  addAct := fun _ _ => true
  drainAct := fun _ => false
  ask := fun _ b => b = true

private theorem boolOrCollapseBehEqIff (x y : Bool) : PreBehEq boolOrCollapseSys x y ↔ x = y :=
  ⟨boolEqOfTrueIff ∘ fun h => preBehEqNow h PUnit.unit,
   preBehEqOfEq boolOrCollapseSys⟩

theorem boolOrDrainCollapseFailsRetrieval :
    let U := boolOrCollapseSys.toUnitSystem false PUnit.unit
    IsBoundaryZero boolOrCollapseSys Bool.or false ∧
    (∀ x : Bool, boolOrCollapseSys.drainAct x = false) ∧
    EmptySeparated U ∧
    ¬ UnitRetrievable U :=
  have hZero : IsBoundaryZero boolOrCollapseSys Bool.or false :=
    ⟨fun x =>
      ⟨(boolOrCollapseBehEqIff _ _).mpr (boolOrFalseLeft x),
       (boolOrCollapseBehEqIff _ _).mpr (boolOrFalseRight x)⟩,
     preBehEqRefl boolOrCollapseSys false⟩
  have hSep : EmptySeparated (boolOrCollapseSys.toUnitSystem false PUnit.unit) :=
    fun _ _ _ hEq => boolTrueNeFalse ((boolOrCollapseBehEqIff true false).mp hEq)
  have hNotRetr : ¬ UnitRetrievable (boolOrCollapseSys.toUnitSystem false PUnit.unit) :=
    fun hRetr =>
      have hOneReach : AddReach (boolOrCollapseSys.toUnitSystem false PUnit.unit) true :=
        addReachAdd PUnit.unit (addReachEmpty (boolOrCollapseSys.toUnitSystem false PUnit.unit))
      boolFalseNeTrue ((boolOrCollapseBehEqIff false true).mp (hRetr PUnit.unit true hOneReach))
  ⟨hZero, fun _ => rfl, hSep, hNotRetr⟩

/-- Bridge-failure countermodel 2: `boolIdSys` (`add := id`, `drain := id`) has a valid boundary
zero and strict exact retrieval, yet fails `EmptySeparated`. -/
theorem idOpsFailEmptySeparation :
    let U := boolIdSys.toUnitSystem false PUnit.unit
    IsBoundaryZero boolIdSys Bool.or false ∧
    (∀ i x, boolIdSys.drainAct (boolIdSys.addAct i x) = x) ∧
    UnitRetrievable U ∧
    ¬ EmptySeparated U :=
  have hZero : IsBoundaryZero boolIdSys Bool.or false :=
    ⟨fun x =>
      ⟨(boolIdBehEqIffEq _ _).mpr (boolOrFalseLeft x),
       (boolIdBehEqIffEq _ _).mpr (boolOrFalseRight x)⟩,
     preBehEqRefl boolIdSys false⟩
  have hRetr : UnitRetrievable (boolIdSys.toUnitSystem false PUnit.unit) :=
    fun _ x _ => preBehEqRefl boolIdSys x
  have hNotSep : ¬ EmptySeparated (boolIdSys.toUnitSystem false PUnit.unit) :=
    fun hSep =>
      hSep PUnit.unit false (addReachEmpty (boolIdSys.toUnitSystem false PUnit.unit))
        (preBehEqRefl boolIdSys false)
  ⟨hZero, fun _ _ => rfl, hRetr, hNotSep⟩

end Dao.Core.Number.ZeroBoundary
