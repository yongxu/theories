import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Number.NumberGenesis
import Dao.Core.Number.StockInitiality
import Dao.Core.Number.ComplexAlgebra

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Quarter-Turn Systems and Gaussian Integers

**Main theorem.** `quadStockBehEqIffCoordEqOfReach`: on states reachable in the coordinate-free four-pocket carrier `quadStockSys`, behavioral equivalence holds exactly when net displacements in `ℤ[i]` coincide.

**Main theorem.** `phaseFourRegimeQuotients`: on `PhaseWalk`, compares the behavioral quotients of four operation regimes (step-only collapse, 2-cycle flip staying 1D without half-inversion, full 4-cycle `ℤ[i]`, and tag/order-query breakage).

## Honest Scope, Assumptions & Boundaries

This module gives a constructive (`Init`-only, without Mathlib, `Quot`, `funext`, `.injEq`, `sorry`, or `omega`) Lean 4
formalization of quarter-turn systems. The laws of §1 take as given a turn whose fourth power is the
identity, a unit step that two turns reverse, and questions that see only the origin. On the
carriers of §2, two states (axis-reduced ones, for `QuadStock`) are behaviorally equal exactly when
their net displacements in `ℤ[i]` are equal, and there the squared turn acts as `-1`
("从理生复数"). On `PhaseWalk` the fourth power of the turn is the identity only up to behavior.
The turn is given; its origin is not explained:

- **§1 (Four-Beat Operational System `PhaseSystem` & Derived `PhaseSameUnit`).**
  Defines `PhaseSystem (S I C)` with `origin`, `step`, `turn`, `ask`, `seedTag` (**no** separate
  `unstep` primitive and **no** separate `stepI` primitive). Derives `turn2`, `turn3`, `stepEast`,
  `stepNorth`, `stepWest`, and `stepSouth` purely by iterating `turn` around `step`. Defines
  zero-`List` coinductive behavioral equivalence `PhaseBehEq` via `Fixpoint.BestSound` on
  synchronous `PhaseOp` steps preserving `Observation.ContextEq ask`. Proves
  `turnSqIsInversionOfTurnFour` from `turnFour` alone (`turn²` intertwines `stepEast` with
  `stepWest`). States transparent local `PhaseOpLaws` (including `originIsOrigin`, `askFactors`,
  `turnOrigin`, `turnFour`, `stepWestSeedCancels`, and `stepEastNorthComm`), explicitly documents
  and proves (`stepEqSeedOfPhaseOpLaws`) that unlike a 1D non-injective stack (`NumberGenesis`),
  strict `turnFour` together with tag-blind `stepWestSeedCancels` actually implies literal step
  equality `step i s = step seedTag s`, derives `sameUnitOfPhaseOpLaws` via an explicit `Lfp`
  relation `PhaseSyncGen` and `SoundFor.withinBest`, proves `derivedAxisSeparation` from an
  origin-separating query plus the
  premise that a west step does not cancel a north step, and exhibits
  `coordPhaseSysSatisfiesPhaseOpLaws`
  on `Quad (Signed CanonicalStock)` for consistency.

- **§2A (Coordinate-Free Heterogeneous Local-Cancellation Carrier `QuadStock TreeTag`).**
  Defines the pure four-pocket tree carrier `QuadStock (Tag : Type u)` (`east`, `north`, `west`,
  `south : Stock Tag`) using **only** `NumberGenesis.Stock`, `stockAdd`, `stockRemove`, and
  `stockIsEmpty`. On `quadStockSys`, `quadStockStep` either adds a tagged tree to `east` (when
  `west` is `.empty`) or calls `stockRemove` on `west` (when `west` is non-empty); `quadStockTurn`
  cyclically permutes `(s, e, n, w)` (`turn⁴ = id` by `rfl`); and `isOriginQuadStock` checks pure
  structural emptiness of all four pockets. **Zero** reference to `Signed`, `Quad`,
  `CanonicalStock`, `ComplexAlgebra`, or `evalWalk` appears inside `quadStockSys` or
  `isOriginQuadStock` (eliminating the `evalWalk` observer shortcut). Proves syntactic heterogeneity
  (`quadStockDistinctTagsDiffer`, `quadStockShapesDiffer`, `quadStockCancelDiffer`) and literal
  non-collapse (`quadStockNotSyntacticCollapse`, contrasting directly with §1's
  `stepEqSeedOfPhaseOpLaws`). Strictly *outside* the system, defines the analysis readout
  `quadStockCoord : QuadStock TreeTag → Quad (Signed CanonicalStock)` via
  `StockInitiality.normalizeStock` and `signedDiff`, proves the reachable axis-reduced invariant
  `quadStockReachAxisReduced`, `isOriginQuadStockIffCoordZeroOfReduced`, `quadStockCoordStep`
  (`step ↦ +1`), `quadStockCoordTurn` (`turn ↦ ×i`), and, on axis-reduced states, the
  equivalence `quadStockBehEqIffCoordEq` (plus `quadStockBehEqIffCoordEqOfReach`). Derives
  `quadStockSameUnit`, `quadStockCommutingAxes` (even literally equal for all raw `q`),
  `quadStockDerivedInversion` (on `AxisReduced` states), `quadStockQuarterTurnSquaredIsNeg`,
  `quadStockOrthogonalAxisSeparated`, and surjective `encodeQuadStock` with reachability and
  intertwining.

- **§2B (Free Path-History Carrier `PhaseWalk TreeTag` & Bridge to `QuadStock`).**
  Keeps the free inductive carrier `PhaseWalk (Tag : Type u)` (`origin | move tag w | rot w`) as
  a path-history witness where `phaseWalkDistinctTagsDiffer`, `phaseWalkOrderDiffer`, and
  `phaseWalkCancelDiffer` all fail syntactically, providing the order-query breakage witness in
  §3 (`phaseOrderQueryBreaksCommutativity`). Note honestly that `isOriginWalk` on `PhaseWalk`
  reads the net-displacement evaluator `evalWalk : PhaseWalk Tag → Quad (Signed CanonicalStock)`,
  unlike §2A's pure local-emptiness observer `isOriginQuadStock`. Proves `phaseWalkBehEqIffEvalEq`,
  `phaseWalkSameUnit`, `phaseWalkCommutingAxes`, `phaseWalkDerivedInversion`,
  `phaseWalkQuarterTurnSquaredIsNeg`, `phaseWalkOrthogonalAxisSeparated`, surjective `encodeCoord`
  with intertwining, and `quadStockBehEqBridgeToPhaseWalk` proving that coordinate-free `quadStockSys`
  and `phaseWalkSys` generate the exact same `ℤ[i]` behavioral quotient.

- **§3 (Four Example Regimes of Operations, `phaseFourRegimeQuotients`).**
  All four run on the *same* carrier `PhaseWalk TreeTag`. That no other regime exists is not stated:
  1. **Drop `turn`** (`step` + `isOrigin` only): collapses on `StepReach` to 2 states
     `{origin, away}` (`stepOnlyCollapsesToTwoStates`).
  2. **Replace 4-cycle `turn` with 2-cycle `flip := turn2`** (`(a, b) ↦ (-a, -b)`): reachable
     states stay strictly on the 1D real axis (`im = 0`), quotienting to `ℤ`
     (`flipRegimeStaysOneDimensional`), and via `ComplexAlgebra.noHalfInversionOnSigned` neither a
     scalar square root of `-1` nor an additive half-inversion `J² = -I` exists inside that 1D
     quotient (`flipRegimeAdmitsNoHalfInversion`; both `.1` and `.2` are bundled in
     `phaseFourRegimeQuotients`).
  3. **Full 4-cycle `turn`** + `step` + `isOrigin`: full 2D Gaussian integer quotient `ℤ[i]`
     (`phaseWalkBehEqIffEvalEq`, `encodeCoord`).
  4. **Tag / order query breaks quotient**: `phaseTagQueryBreaksSameUnit` (single tag-reading
     question breaks `PhaseSameUnit`) and `phaseOrderQueryBreaksCommutativity` (single path-order
     question `lastWasRot` separates `stepNorth (stepEast .origin)` from
     `stepEast (stepNorth .origin)` despite identical net displacement).

**Zero `Nat` / `Int` / `Rat` / `List` / `Fin` / `sizeOf` discipline:**
All handwritten definitions, theorem statements, and proof terms in this module avoid `Nat`, `Int`,
`Rat`, `List`, `Fin`, `sizeOf`, and numeric literals (including no `Nat` substring in code
identifiers after aligning with `ComplexAlgebra.signedOfInitial` / `signedNegOfInitial`). Note
honestly that (a) imported modules (`Observation`, `Fixpoint`, `NumberGenesis` §5) contain
`Nat`/`List` in their own unrelated sections, and (b) `genSizeOf`/`genSizeOfSpec` remain at Lean
defaults (`true`), so compiler-generated `SizeOf` declarations exist for data inductives, and
`collectAxioms` does not exclude those.

**Assumed / Not Proved:**
- The inductive carriers `Stock TreeTag` / `QuadStock TreeTag` / `PhaseWalk TreeTag`, explicit
  `origin`, `step`, `turn` signature, and tag-blind emptiness observation policy are formal
  mathematical inputs; they do not derive physical space, chirality, or quarter-turn symmetry from
  a continuous or pre-geometric substrate.
- No continuum completion (`ℚ → ℝ` or `ℝ → ℂ`), no algebraic closure, and no physical quantum
  mechanics claims are made.
- In `§1`, `stepWestSeedCancels` together with strict `turnFour` implies literal equality
  `P.step i s = P.step P.seedTag s` (`stepEqSeedOfPhaseOpLaws`). It is explicitly stated and
  contrasted with the genuinely heterogeneous syntactic carriers `QuadStock TreeTag` (`§2A`, where
  `turnFour` holds syntactically yet `stepWestSeedCancels` fails syntactically, proving
  `quadStockNotSyntacticCollapse`) and `PhaseWalk TreeTag` (`§2B`, where all four laws fail
  syntactically). On both carriers, `PhaseSameUnit`, `turn² = -I`, and axis commutativity hold at
  the behavioral quotient level `PhaseBehEq`.
- **Open (`Q14`):** How discrete unit boundaries, quarter-turn orientation dynamics, invertible
  cancellation, and tag-blind origin policies arise dynamically under noise, partial
  observability, and finite resources remains open.
-/

namespace Dao.Core.Number.ComplexGenesis

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Number.NumberGenesis
open Dao.Core.Number.StockInitiality
open Dao.Core.Number.ComplexAlgebra
open Dao.Core.WenSemantics.DifferentialRing

universe u v w

/-! ## §0. Generic Constructive Helpers -/

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem congr2 {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

/-- Canonical commutative ring on `Signed CanonicalStock`. -/
private abbrev csRing : CommRingData (Signed CanonicalStock) := canonicalStockSignedCommRing

/-- Canonical complex commutative ring `ℤ[i]` on `Quad (Signed CanonicalStock)`. -/
private abbrev ziRing : CommRingData (Quad (Signed CanonicalStock)) :=
  quadCommRing csRing (csRing.neg csRing.one)

/-- Quarter-turn multiplication `z ↦ i * z = (-z.im, z.re)` on `Quad R`. -/
def mulI {R : Type u} (rc : CommRingData R) (z : Quad R) : Quad R :=
  ⟨rc.neg z.im, z.re⟩

theorem mulIEqQuadMulAxis {R : Type u} (rc : CommRingData R) (z : Quad R) :
    mulI rc z = quadMul rc (rc.neg rc.one) (quadAxis rc) z :=
  Quad.ext
    ((congr2 rc.add (rc.zeroMul z.re)
      (congrArg (rc.mul (rc.neg rc.one)) (rc.oneMul z.im) |>.trans (crNegOneMul rc z.im))).trans
      (rc.zeroAdd (rc.neg z.im))).symm
    ((congr2 rc.add (rc.zeroMul z.im) (rc.oneMul z.re)).trans (rc.zeroAdd z.re)).symm

theorem mulISq {R : Type u} (rc : CommRingData R) (z : Quad R) :
    mulI rc (mulI rc z) = quadNeg rc z :=
  Quad.ext rfl rfl

theorem mulIFour {R : Type u} (rc : CommRingData R) (z : Quad R) :
    mulI rc (mulI rc (mulI rc (mulI rc z))) = z :=
  Quad.ext (crNegNeg rc z.re) (crNegNeg rc z.im)

theorem mulIZero {R : Type u} (rc : CommRingData R) :
    mulI rc (quadZero rc) = quadZero rc :=
  Quad.ext (crNegZero rc) rfl

theorem mulIAdd {R : Type u} (rc : CommRingData R) (z w : Quad R) :
    mulI rc (quadAdd rc z w) = quadAdd rc (mulI rc z) (mulI rc w) :=
  Quad.ext (crNegAdd rc z.im w.im) rfl

theorem mulIEqZeroIff {R : Type u} (rc : CommRingData R) (z : Quad R) :
    mulI rc z = quadZero rc ↔ z = quadZero rc :=
  ⟨fun h =>
    Quad.ext (congrArg Quad.im h)
      ((crNegNeg rc z.im).symm.trans ((congrArg rc.neg (congrArg Quad.re h)).trans (crNegZero rc))),
   fun h => (congrArg (mulI rc) h).trans (mulIZero rc)⟩

/-! ## §1. Four-Beat Operational System (`PhaseSystem`) & Derived `PhaseSameUnit` -/

/-- Minimal four-beat operational signature: `origin`, tagged unit `step`, quarter-turn `turn`,
observation family `ask`, and explicit `seedTag`. There is **no** separate `unstep` primitive and
**no** separate `stepI` primitive. -/
structure PhaseSystem (S : Type u) (I : Type v) (C : Type w) where
  origin : S
  step : I → S → S
  turn : S → S
  ask : C → S → Prop
  seedTag : I

/-- Half-turn (`turn²`), derived purely by iterating `turn`. -/
def turn2 {S : Type u} {I : Type v} {C : Type w} (P : PhaseSystem S I C) (s : S) : S :=
  P.turn (P.turn s)

/-- Three-quarter turn (`turn³`), derived purely by iterating `turn`. -/
def turn3 {S : Type u} {I : Type v} {C : Type w} (P : PhaseSystem S I C) (s : S) : S :=
  P.turn (turn2 P s)

/-- Derived East step (`+1`). -/
def stepEast {S : Type u} {I : Type v} {C : Type w} (P : PhaseSystem S I C) (i : I) (s : S) : S :=
  P.step i s

/-- Derived North step (`+i`), conjugated from `step` by `turn`. -/
def stepNorth {S : Type u} {I : Type v} {C : Type w} (P : PhaseSystem S I C) (i : I) (s : S) : S :=
  P.turn (P.step i (turn3 P s))

/-- Derived West step (`-1`), conjugated from `step` by `turn²`. -/
def stepWest {S : Type u} {I : Type v} {C : Type w} (P : PhaseSystem S I C) (i : I) (s : S) : S :=
  turn2 P (P.step i (turn2 P s))

/-- Derived South step (`-i`), conjugated from `step` by `turn³`. -/
def stepSouth {S : Type u} {I : Type v} {C : Type w} (P : PhaseSystem S I C) (i : I) (s : S) : S :=
  turn3 P (P.step i (P.turn s))

/-- Single external operation offered synchronously to both sides of a behavioral comparison. -/
inductive PhaseOp (I : Type v) : Type v where
  | step (tag : I) : PhaseOp I
  | turn : PhaseOp I

/-- Apply an external operation to a state of a `PhaseSystem`. -/
def PhaseSystem.applyOp {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) : PhaseOp I → S → S
  | .step i, s => P.step i s
  | .turn, s => P.turn s

/-- Synchronous step applying the *same* external operation to both components. -/
def syncPhaseStep {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) (p q : S × S) : Prop :=
  ∃ op : PhaseOp I, q = (P.applyOp op p.1, P.applyOp op p.2)

/-- Zero-`List` coinductive behavioral equivalence via `Fixpoint.BestSound`. -/
def PhaseBehEq {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) (s t : S) : Prop :=
  BestSound (syncPhaseStep P) (fun p => ContextEq P.ask p.1 p.2) (s, t)

theorem phaseBehEqNow {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) : ContextEq P.ask s t :=
  (bestSoundFor (syncPhaseStep P) (fun p => ContextEq P.ask p.1 p.2)).2 (s, t) h

theorem phaseBehEqOp {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) (op : PhaseOp I) :
    PhaseBehEq P (P.applyOp op s) (P.applyOp op t) :=
  (bestSoundFor (syncPhaseStep P) (fun p => ContextEq P.ask p.1 p.2)).1 (s, t) h
    (P.applyOp op s, P.applyOp op t) ⟨op, rfl⟩

theorem phaseBehEqStep {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) (i : I) :
    PhaseBehEq P (P.step i s) (P.step i t) :=
  phaseBehEqOp h (.step i)

theorem phaseBehEqTurn {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) :
    PhaseBehEq P (P.turn s) (P.turn t) :=
  phaseBehEqOp h .turn

theorem phaseBehEqTurn2 {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) :
    PhaseBehEq P (turn2 P s) (turn2 P t) :=
  phaseBehEqTurn (phaseBehEqTurn h)

theorem phaseBehEqTurn3 {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) :
    PhaseBehEq P (turn3 P s) (turn3 P t) :=
  phaseBehEqTurn (phaseBehEqTurn2 h)

theorem phaseBehEqStepNorth {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) (i : I) :
    PhaseBehEq P (stepNorth P i s) (stepNorth P i t) :=
  phaseBehEqTurn (phaseBehEqStep (phaseBehEqTurn3 h) i)

theorem phaseBehEqStepWest {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) (i : I) :
    PhaseBehEq P (stepWest P i s) (stepWest P i t) :=
  phaseBehEqTurn2 (phaseBehEqStep (phaseBehEqTurn2 h) i)

theorem phaseBehEqStepSouth {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) (i : I) :
    PhaseBehEq P (stepSouth P i s) (stepSouth P i t) :=
  phaseBehEqTurn3 (phaseBehEqStep (phaseBehEqTurn h) i)

/-- Coinduction principle for `PhaseBehEq` directly on state pairs. -/
theorem phaseBehEqOfClosed {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) (R : S → S → Prop)
    (hNow : ∀ x y, R x y → ContextEq P.ask x y)
    (hNext : ∀ x y, R x y → ∀ op, R (P.applyOp op x) (P.applyOp op y))
    {s t : S} (hR : R s t) : PhaseBehEq P s t :=
  have hSound : SoundFor (syncPhaseStep P) (fun p => R p.1 p.2)
      (fun p => ContextEq P.ask p.1 p.2) :=
    ⟨fun p hp _ hStep =>
      match hStep with
      | ⟨op, hEq⟩ => Eq.subst (motive := fun r => R r.1 r.2) hEq.symm (hNext p.1 p.2 hp op),
     fun p hp => hNow p.1 p.2 hp⟩
  hSound.withinBest (s, t) hR

theorem phaseBehEqRefl {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) (s : S) : PhaseBehEq P s s :=
  phaseBehEqOfClosed P Eq
    (fun _ _ hEq c => Eq.subst (motive := fun z => P.ask c _ ↔ P.ask c z) hEq Iff.rfl)
    (fun _ _ hEq op => congrArg (P.applyOp op) hEq)
    rfl

theorem phaseBehEqOfEq {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) {s t : S} (h : s = t) : PhaseBehEq P s t :=
  Eq.subst (motive := fun z => PhaseBehEq P s z) h (phaseBehEqRefl P s)

theorem phaseBehEqSymm {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t : S} (h : PhaseBehEq P s t) : PhaseBehEq P t s :=
  phaseBehEqOfClosed P (fun x y => PhaseBehEq P y x)
    (fun _ _ hxy c => (phaseBehEqNow hxy c).symm)
    (fun _ _ hxy op => phaseBehEqOp hxy op)
    h

theorem phaseBehEqTrans {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {s t r : S}
    (h₁ : PhaseBehEq P s t) (h₂ : PhaseBehEq P t r) : PhaseBehEq P s r :=
  phaseBehEqOfClosed P (fun x z => ∃ y, PhaseBehEq P x y ∧ PhaseBehEq P y z)
    (fun _ _ ⟨_, hxy, hyz⟩ c => (phaseBehEqNow hxy c).trans (phaseBehEqNow hyz c))
    (fun _ _ ⟨y, hxy, hyz⟩ op => ⟨P.applyOp op y, phaseBehEqOp hxy op, phaseBehEqOp hyz op⟩)
    ⟨t, h₁, h₂⟩

/-- One-step operator for states reachable from `origin` via `step` and `turn`. -/
def phaseReachOp {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) (K : S → Prop) (s : S) : Prop :=
  s = P.origin ∨ (∃ i x, K x ∧ s = P.step i x) ∨ (∃ x, K x ∧ s = P.turn x)

theorem phaseReachOpMono {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) : MonotoneOp (phaseReachOp P) :=
  fun _ _ hSub _ h =>
    match h with
    | .inl h0 => .inl h0
    | .inr (.inl ⟨i, x, hx, hEq⟩) => .inr (.inl ⟨i, x, hSub x hx, hEq⟩)
    | .inr (.inr ⟨x, hx, hEq⟩) => .inr (.inr ⟨x, hSub x hx, hEq⟩)

/-- Least fixed-point reachability from `origin` under `step` and `turn`. -/
def PhaseReach {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) : S → Prop :=
  Lfp (phaseReachOp P)

theorem phaseReachOrigin {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) : PhaseReach P P.origin :=
  lfpPrefixed (phaseReachOpMono P) P.origin (.inl rfl)

theorem phaseReachStep {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} (i : I) {x : S} (hx : PhaseReach P x) :
    PhaseReach P (P.step i x) :=
  lfpPrefixed (phaseReachOpMono P) (P.step i x) (.inr (.inl ⟨i, x, hx, rfl⟩))

theorem phaseReachTurn {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {x : S} (hx : PhaseReach P x) :
    PhaseReach P (P.turn x) :=
  lfpPrefixed (phaseReachOpMono P) (P.turn x) (.inr (.inr ⟨x, hx, rfl⟩))

/-- Derived operational property: all tags yield behaviorally identical unit steps on reachable states. -/
def PhaseSameUnit {S : Type u} {I : Type v} {C : Type w} (P : PhaseSystem S I C) : Prop :=
  ∀ i j s, PhaseReach P s → PhaseBehEq P (P.step i s) (P.step j s)

/-- From `turn⁴ = id` alone (without any cancellation law), `turn²` intertwines `stepEast`
with `stepWest` and `turn⁴` acts as the behavioral identity. -/
theorem turnSqIsInversionOfTurnFour {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) (hFour : ∀ s, P.turn (P.turn (P.turn (P.turn s))) = s) :
    (∀ i s, turn2 P (P.step i s) = stepWest P i (turn2 P s)) ∧
    (∀ i s, PhaseBehEq P (turn2 P (P.step i s)) (stepWest P i (turn2 P s))) ∧
    (∀ s, PhaseBehEq P (turn2 P (turn2 P s)) s) :=
  have hIntertwine : ∀ i s, turn2 P (P.step i s) = stepWest P i (turn2 P s) :=
    fun i s => (congrArg (fun z => turn2 P (P.step i z)) (hFour s)).symm
  ⟨hIntertwine,
   fun i s => phaseBehEqOfEq P (hIntertwine i s),
   fun s => phaseBehEqOfEq P (hFour s)⟩

/-- Local operational laws for a reduced oriented 2D displacement system.

**Honesty disclosure (contrasting with `NumberGenesis.LocalOpLaws`):**
`stepWestSeedCancels` is the exact tag-blind 2D analogue of `NumberGenesis.removeAdd`
(`∀ i x, removeAct (addAct i x) = x`): a single reference opposite step `stepWest P.seedTag`
undoes any tagged `step i`. Unlike a 1D non-injective stack, however, combining
`stepWestSeedCancels` with strict `turnFour` (`turn⁴ = id`) forces literal equality
`P.step i s = P.step P.seedTag s` (proved explicitly in `stepEqSeedOfPhaseOpLaws` below).
In contrast, the free heterogeneous carrier `PhaseWalk TreeTag` in `§2` violates all four
syntactic equalities (`turnFour`, `turnOrigin`, `stepWestSeedCancels`, `stepEastNorthComm`),
and achieves `PhaseSameUnit`, `turn² = -I`, and axis commutativity strictly modulo `PhaseBehEq`. -/
structure PhaseOpLaws {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) (isOrigin : S → Prop) : Prop where
  originIsOrigin : isOrigin P.origin
  askFactors : ∀ c s t, (isOrigin s ↔ isOrigin t) → (P.ask c s ↔ P.ask c t)
  turnOrigin : P.turn P.origin = P.origin
  turnFour : ∀ s, P.turn (P.turn (P.turn (P.turn s))) = s
  stepWestSeedCancels : ∀ i s, stepWest P P.seedTag (stepEast P i s) = s
  stepEastNorthComm : ∀ i j s, stepNorth P i (stepEast P j s) = stepEast P j (stepNorth P i s)

/-- Explicit transparency lemma: on a strict-`turnFour` carrier, tag-blind opposite cancellation
`stepWestSeedCancels` implies `stepEastSeed` cancels `stepWestSeed` on the right and collapses
every tagged step to `P.step P.seedTag`. -/
theorem stepEqSeedOfPhaseOpLaws {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {isOrigin : S → Prop} (hLaws : PhaseOpLaws P isOrigin) :
    (∀ s, stepEast P P.seedTag (stepWest P P.seedTag s) = s) ∧
    (∀ i s, P.step i s = P.step P.seedTag s) :=
  have hRight : ∀ s, stepEast P P.seedTag (stepWest P P.seedTag s) = s := fun s =>
    calc stepEast P P.seedTag (stepWest P P.seedTag s)
        = P.step P.seedTag (turn2 P (P.step P.seedTag (turn2 P s))) := rfl
      _ = turn2 P (turn2 P (P.step P.seedTag (turn2 P (P.step P.seedTag (turn2 P s))))) :=
            (hLaws.turnFour _).symm
      _ = turn2 P (stepWest P P.seedTag (stepEast P P.seedTag (turn2 P s))) := rfl
      _ = turn2 P (turn2 P s) := congrArg (turn2 P) (hLaws.stepWestSeedCancels P.seedTag (turn2 P s))
      _ = s := hLaws.turnFour s
  ⟨hRight, fun i s =>
    calc P.step i s
        = stepEast P P.seedTag (stepWest P P.seedTag (stepEast P i s)) := (hRight (P.step i s)).symm
      _ = P.step P.seedTag s := congrArg (stepEast P P.seedTag) (hLaws.stepWestSeedCancels i s)⟩

/-- Synchronous generative pair operator allowing independent tags on left and right steps. -/
def phaseSyncGenOp {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) (K : S × S → Prop) (p : S × S) : Prop :=
  (p.1 = P.origin ∧ p.2 = P.origin) ∨
  (∃ i j x y, K (x, y) ∧ p.1 = P.step i x ∧ p.2 = P.step j y) ∨
  (∃ x y, K (x, y) ∧ p.1 = P.turn x ∧ p.2 = P.turn y)

theorem phaseSyncGenOpMono {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) : MonotoneOp (phaseSyncGenOp P) :=
  fun _ _ hSub _ h =>
    match h with
    | .inl h0 => .inl h0
    | .inr (.inl ⟨i, j, x, y, hxy, h1, h2⟩) => .inr (.inl ⟨i, j, x, y, hSub (x, y) hxy, h1, h2⟩)
    | .inr (.inr ⟨x, y, hxy, h1, h2⟩) => .inr (.inr ⟨x, y, hSub (x, y) hxy, h1, h2⟩)

/-- Least synchronous generative pair relation allowing independent tags on the two sides. -/
def PhaseSyncGen {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) : S × S → Prop :=
  Lfp (phaseSyncGenOp P)

theorem phaseSyncGenOrigin {S : Type u} {I : Type v} {C : Type w}
    (P : PhaseSystem S I C) : PhaseSyncGen P (P.origin, P.origin) :=
  lfpPrefixed (phaseSyncGenOpMono P) (P.origin, P.origin) (.inl ⟨rfl, rfl⟩)

theorem phaseSyncGenStep {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} (i j : I) {x y : S} (h : PhaseSyncGen P (x, y)) :
    PhaseSyncGen P (P.step i x, P.step j y) :=
  lfpPrefixed (phaseSyncGenOpMono P) (P.step i x, P.step j y) (.inr (.inl ⟨i, j, x, y, h, rfl, rfl⟩))

theorem phaseSyncGenTurn {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {x y : S} (h : PhaseSyncGen P (x, y)) :
    PhaseSyncGen P (P.turn x, P.turn y) :=
  lfpPrefixed (phaseSyncGenOpMono P) (P.turn x, P.turn y) (.inr (.inr ⟨x, y, h, rfl, rfl⟩))

theorem phaseReachDiagSyncGen {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {x : S} (hx : PhaseReach P x) : PhaseSyncGen P (x, x) :=
  lfpLeast (fun _ h =>
    match h with
    | .inl h0 => Eq.subst (motive := fun z => PhaseSyncGen P (z, z)) h0.symm (phaseSyncGenOrigin P)
    | .inr (.inl ⟨i, _, hy, hEq⟩) =>
      Eq.subst (motive := fun z => PhaseSyncGen P (z, z)) hEq.symm (phaseSyncGenStep i i hy)
    | .inr (.inr ⟨_, hy, hEq⟩) =>
      Eq.subst (motive := fun z => PhaseSyncGen P (z, z)) hEq.symm (phaseSyncGenTurn hy))
    x hx

/-- `PhaseSyncGen P` is `SoundFor` current question agreement under synchronous operations. -/
theorem phaseSyncGenSoundFor {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {isOrigin : S → Prop} (hLaws : PhaseOpLaws P isOrigin) :
    SoundFor (syncPhaseStep P) (PhaseSyncGen P) (fun p => ContextEq P.ask p.1 p.2) :=
  have hEqSeed := (stepEqSeedOfPhaseOpLaws hLaws).2
  have hDiag : ∀ p, PhaseSyncGen P p → p.1 = p.2 :=
    lfpLeast (fun _ hp =>
      match hp with
      | .inl ⟨h1, h2⟩ => h1.trans h2.symm
      | .inr (.inl ⟨i, j, x, y, hxy, h1, h2⟩) =>
        h1.trans ((hEqSeed i x).trans ((congrArg (P.step P.seedTag) hxy).trans ((hEqSeed j y).symm.trans h2.symm)))
      | .inr (.inr ⟨_, _, hxy, h1, h2⟩) =>
        h1.trans ((congrArg P.turn hxy).trans h2.symm))
  ⟨fun _ hp _ hStep =>
    match hStep with
    | ⟨.step k, hEq⟩ => Eq.subst (motive := PhaseSyncGen P) hEq.symm (phaseSyncGenStep k k hp)
    | ⟨.turn, hEq⟩ => Eq.subst (motive := PhaseSyncGen P) hEq.symm (phaseSyncGenTurn hp),
   fun p hp c =>
    have hEq := hDiag p hp
    hLaws.askFactors c p.1 p.2 (Eq.subst (motive := fun z => isOrigin p.1 ↔ isOrigin z) hEq Iff.rfl)⟩

/-- **Derived `PhaseSameUnit` (§1):** proved via `PhaseSyncGen` (`Lfp`) and `SoundFor.withinBest`. -/
theorem sameUnitOfPhaseOpLaws {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {isOrigin : S → Prop} (hLaws : PhaseOpLaws P isOrigin) :
    PhaseSameUnit P :=
  fun i j s hs =>
    (phaseSyncGenSoundFor hLaws).withinBest (P.step i s, P.step j s)
      (phaseSyncGenStep i j (phaseReachDiagSyncGen hs))

/-- Behavioral `turn²` inversion corollary of `PhaseOpLaws`. -/
theorem turnSqIsInversion {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {isOrigin : S → Prop} (hLaws : PhaseOpLaws P isOrigin) :
    (∀ i s, PhaseBehEq P (turn2 P (P.step i s)) (stepWest P i (turn2 P s))) ∧
    (∀ s, PhaseBehEq P (P.turn (P.turn (P.turn (P.turn s)))) s) :=
  let h := turnSqIsInversionOfTurnFour P hLaws.turnFour
  ⟨h.2.1, h.2.2⟩

/-- Behavioral axis commutativity corollary of `PhaseOpLaws`. -/
theorem commutingAxesOfPhaseOpLaws {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {isOrigin : S → Prop} (hLaws : PhaseOpLaws P isOrigin) :
    ∀ i j s, PhaseBehEq P (stepNorth P i (stepEast P j s)) (stepEast P j (stepNorth P i s)) :=
  fun i j s => phaseBehEqOfEq P (hLaws.stepEastNorthComm i j s)

/-- Axis separation: with an origin-separating query and non-cancelling orthogonal steps
(`¬ isOrigin (stepWest i (stepNorth i origin))`), `step i origin` and `turn (step i origin)` are
behaviorally separated. Note: a 2-cycle `flip` (`turn² = id`) violates `hOrth` because
`stepWest i (stepNorth i origin) = origin`. -/
theorem derivedAxisSeparation {S : Type u} {I : Type v} {C : Type w}
    {P : PhaseSystem S I C} {isOrigin : S → Prop} (hLaws : PhaseOpLaws P isOrigin)
    (cOrigin : C) (hObs : ∀ s, P.ask cOrigin s ↔ isOrigin s)
    (i : I) (hOrth : ¬ isOrigin (stepWest P i (stepNorth P i P.origin))) :
    ¬ PhaseBehEq P (P.step i P.origin) (P.turn (P.step i P.origin)) :=
  fun hEq =>
    have hWestEq : PhaseBehEq P (stepWest P i (P.step i P.origin))
        (stepWest P i (P.turn (P.step i P.origin))) :=
      phaseBehEqStepWest hEq i
    have hL : stepWest P i (P.step i P.origin) = P.origin :=
      have hStep := (stepEqSeedOfPhaseOpLaws hLaws).2 i
      calc stepWest P i (P.step i P.origin)
          = turn2 P (P.step i (turn2 P (P.step i P.origin))) := rfl
        _ = turn2 P (P.step P.seedTag (turn2 P (P.step i P.origin))) :=
              congrArg (turn2 P) (hStep _)
        _ = P.origin := hLaws.stepWestSeedCancels i P.origin
    have hTurn3Origin : turn3 P P.origin = P.origin :=
      (congrArg P.turn ((congrArg P.turn hLaws.turnOrigin).trans hLaws.turnOrigin)).trans hLaws.turnOrigin
    have hR : P.turn (P.step i P.origin) = stepNorth P i P.origin :=
      congrArg (fun z => P.turn (P.step i z)) hTurn3Origin.symm
    have hIsO : isOrigin (stepWest P i (stepNorth P i P.origin)) :=
      (hObs _).mp <|
        (phaseBehEqNow (Eq.subst (motive := fun z => PhaseBehEq P _ (stepWest P i z)) hR hWestEq) cOrigin).mp <|
          (hObs _).mpr (Eq.subst (motive := isOrigin) hL.symm hLaws.originIsOrigin)
    hOrth hIsO

/-- Consistency witness: the canonical coordinate system on `Quad (Signed CanonicalStock)` satisfies
`PhaseOpLaws`. -/
def coordPhaseSys : PhaseSystem (Quad (Signed CanonicalStock)) TreeTag PUnit.{1} where
  origin := quadZero csRing
  step := fun _ z => quadAdd csRing z (quadOne csRing)
  turn := mulI csRing
  ask := fun _ z => z = quadZero csRing
  seedTag := .leftAttach

theorem coordPhaseSysSatisfiesPhaseOpLaws :
    PhaseOpLaws coordPhaseSys (fun z => z = quadZero csRing) where
  originIsOrigin := rfl
  askFactors := fun _ _ _ h => h
  turnOrigin := mulIZero csRing
  turnFour := mulIFour csRing
  stepWestSeedCancels := fun _ z =>
    calc mulI csRing (mulI csRing (quadAdd csRing (mulI csRing (mulI csRing (quadAdd csRing z (quadOne csRing)))) (quadOne csRing)))
        = mulI csRing (mulI csRing (quadAdd csRing (quadNeg csRing (quadAdd csRing z (quadOne csRing))) (quadOne csRing))) :=
            congrArg (fun w => mulI csRing (mulI csRing (quadAdd csRing w (quadOne csRing)))) (mulISq csRing _)
      _ = quadNeg csRing (quadAdd csRing (quadNeg csRing (quadAdd csRing z (quadOne csRing))) (quadOne csRing)) :=
            mulISq csRing _
      _ = quadAdd csRing (quadAdd csRing z (quadOne csRing)) (quadNeg csRing (quadOne csRing)) :=
            (crNegAdd ziRing _ _).trans (congrArg (fun w => quadAdd csRing w (quadNeg csRing (quadOne csRing))) (crNegNeg ziRing _))
      _ = quadAdd csRing z (quadAdd csRing (quadOne csRing) (quadNeg csRing (quadOne csRing))) :=
            ziRing.addAssoc z (quadOne csRing) (quadNeg csRing (quadOne csRing))
      _ = quadAdd csRing z (quadZero csRing) :=
            congrArg (quadAdd csRing z) (ziRing.addRightNeg (quadOne csRing))
      _ = z := ziRing.addZero z
  stepEastNorthComm := fun _ _ z =>
    have hTurn3Step : ∀ w, mulI csRing (quadAdd csRing (mulI csRing (mulI csRing (mulI csRing w))) (quadOne csRing)) =
        quadAdd csRing w (mulI csRing (quadOne csRing)) := fun w =>
      (mulIAdd csRing _ (quadOne csRing)).trans
        (congrArg (fun u => quadAdd csRing u (mulI csRing (quadOne csRing))) (mulIFour csRing w))
    (hTurn3Step (quadAdd csRing z (quadOne csRing))).trans
      ((ziRing.addAssoc z (quadOne csRing) (mulI csRing (quadOne csRing))).trans
        ((congrArg (quadAdd csRing z) (ziRing.addComm (quadOne csRing) (mulI csRing (quadOne csRing)))).trans
          ((ziRing.addAssoc z (mulI csRing (quadOne csRing)) (quadOne csRing)).symm.trans
            (congrArg (fun u => quadAdd csRing u (quadOne csRing)) (hTurn3Step z).symm))))

/-! ## §2A. Coordinate-Free Heterogeneous Carrier `QuadStock TreeTag` -/

/-- `Prop`-level tag identity on `TreeTag` (avoids `.injEq` / `propext`). -/
private def sameTreeTagProp : TreeTag → TreeTag → Prop
  | .leftAttach, .leftAttach => True
  | .rightAttach, .rightAttach => True
  | .rootRebalance, .rootRebalance => True
  | _, _ => False

/-- Predicate observing the root insertion tag of a `Stock TreeTag`. -/
private def stockHasRootTag (t : TreeTag) : Stock TreeTag → Prop
  | .empty => False
  | .node _ a _ => sameTreeTagProp t a

/-- Coordinate-free four-pocket heterogeneous tree carrier. It uses **only**
`NumberGenesis.Stock` with zero reference to `Signed`, `Quad`, `CanonicalStock`, or `evalWalk`. -/
structure QuadStock (Tag : Type u) : Type u where
  east : Stock Tag
  north : Stock Tag
  west : Stock Tag
  south : Stock Tag

/-- Empty four-pocket origin state. -/
def quadStockOrigin {Tag : Type u} : QuadStock Tag :=
  ⟨.empty, .empty, .empty, .empty⟩

/-- Local heterogeneous step along East: if `west` is `.empty`, insert `t` into `east`;
if `west` is non-empty, peel one node from `west` using `stockRemove`, leaving `east` unchanged.
Pure local tree operation with zero reference to coordinates. -/
def quadStockStep (t : TreeTag) (q : QuadStock TreeTag) : QuadStock TreeTag :=
  match q.west with
  | .empty => ⟨stockAdd t q.east, q.north, .empty, q.south⟩
  | .node l a r => ⟨q.east, q.north, stockRemove (.node l a r), q.south⟩

/-- Cyclic quarter-turn permutation `(e, n, w, s) ↦ (s, e, n, w)` (`turn⁴ = id` by `rfl`). -/
def quadStockTurn {Tag : Type u} (q : QuadStock Tag) : QuadStock Tag :=
  ⟨q.south, q.east, q.north, q.west⟩

/-- Pure local structural emptiness observer on all four pockets.
Zero reference to `Signed`, `Quad`, `CanonicalStock`, or `evalWalk`. -/
def isOriginQuadStock {Tag : Type u} (q : QuadStock Tag) : Prop :=
  stockIsEmpty q.east ∧ stockIsEmpty q.north ∧ stockIsEmpty q.west ∧ stockIsEmpty q.south

/-- Coordinate-free four-beat `PhaseSystem` on `QuadStock TreeTag` with pure structural emptiness
observation (zero reference to `ComplexAlgebra`, `CanonicalStock`, or `evalWalk`). -/
def quadStockSys : PhaseSystem (QuadStock TreeTag) TreeTag PUnit.{1} where
  origin := quadStockOrigin
  step := quadStockStep
  turn := quadStockTurn
  ask := fun _ q => isOriginQuadStock q
  seedTag := .leftAttach

theorem quadStockTurnOrigin {Tag : Type u} :
    quadStockTurn (quadStockOrigin : QuadStock Tag) = quadStockOrigin := rfl

theorem quadStockTurnFour {Tag : Type u} (q : QuadStock Tag) :
    quadStockTurn (quadStockTurn (quadStockTurn (quadStockTurn q))) = q := rfl

/-- Syntactic heterogeneity 1: distinct tags produce distinct raw `QuadStock` states. -/
theorem quadStockDistinctTagsDiffer :
    quadStockStep .leftAttach quadStockOrigin ≠ quadStockStep .rightAttach quadStockOrigin :=
  fun h => Eq.subst (motive := fun (q : QuadStock TreeTag) => stockHasRootTag .leftAttach q.east) h trivial

/-- Syntactic heterogeneity 2: `.leftAttach`, `.rightAttach`, and `.rootRebalance` produce three
pairwise distinct unlabeled tree shapes in the `east` pocket, with `.rootRebalance` creating both
non-empty left and right subtrees (reusing `NumberGenesis.stockHeterogeneousShapesDiffer`). -/
theorem quadStockShapesDiffer :
    let base : QuadStock TreeTag := quadStockStep .rightAttach (quadStockStep .leftAttach quadStockOrigin)
    let sL := quadStockStep .leftAttach base
    let sR := quadStockStep .rightAttach base
    let sB := quadStockStep .rootRebalance base
    sL ≠ sR ∧ sL ≠ sB ∧ sR ≠ sB ∧
    (∃ l a r, sB.east = .node l a r ∧ ¬ stockIsEmpty l ∧ ¬ stockIsEmpty r) :=
  have h := stockHeterogeneousShapesDiffer
  ⟨fun hEq => h.1 (congrArg QuadStock.east hEq),
   fun hEq => h.2.1 (congrArg QuadStock.east hEq),
   fun hEq => h.2.2.1 (congrArg QuadStock.east hEq),
   h.2.2.2⟩

/-- Non-collapse: unlike §1's `stepEqSeedOfPhaseOpLaws`, `quadStockSys.step` does **not** collapse
syntactically to `quadStockSys.step quadStockSys.seedTag`. -/
theorem quadStockNotSyntacticCollapse :
    ¬ (∀ i q, quadStockSys.step i q = quadStockSys.step quadStockSys.seedTag q) :=
  fun h => quadStockDistinctTagsDiffer (h .rightAttach quadStockOrigin).symm

/-- Contrast with §1: even on a `PhaseReach quadStockSys` state, `stepWestSeedCancels` fails
syntactically because cancelling a `.rightAttach` node in `west` and stepping West inserts
`.leftAttach` instead. -/
theorem quadStockCancelDiffer :
    let q : QuadStock TreeTag := stepWest quadStockSys .rightAttach quadStockOrigin
    PhaseReach quadStockSys q ∧
    stepWest quadStockSys .leftAttach (stepEast quadStockSys .leftAttach q) ≠ q :=
  ⟨phaseReachTurn (phaseReachTurn (phaseReachStep .rightAttach (phaseReachTurn (phaseReachTurn (phaseReachOrigin quadStockSys))))),
   fun hEq => Eq.subst (motive := fun (r : QuadStock TreeTag) => stockHasRootTag .leftAttach r.west) hEq trivial⟩

/-- Literal axis commutativity on `QuadStock TreeTag`: `stepNorth` touches `(north, south)` and
`stepEast` touches `(east, west)`. -/
private theorem quadStockStepEastNorthCommEq (i j : TreeTag) (q : QuadStock TreeTag) :
    stepNorth quadStockSys i (stepEast quadStockSys j q) =
    stepEast quadStockSys j (stepNorth quadStockSys i q) :=
  match q with
  | ⟨_, _, .empty, .empty⟩ => rfl
  | ⟨_, _, .empty, .node _ _ _⟩ => rfl
  | ⟨_, _, .node _ _ _, .empty⟩ => rfl
  | ⟨_, _, .node _ _ _, .node _ _ _⟩ => rfl

/-! ### External Coordinate Readout & Axis-Reduced Invariant (strictly outside `quadStockSys`) -/

/-- External analysis readout mapping `QuadStock TreeTag` to `ℤ[i] = Quad (Signed CanonicalStock)`
via `StockInitiality.normalizeStock` and `ComplexAlgebra.signedDiff`. -/
def quadStockCoord (q : QuadStock TreeTag) : Quad (Signed CanonicalStock) :=
  ⟨signedDiff canonicalStockInitial (normalizeStock q.east) (normalizeStock q.west),
   signedDiff canonicalStockInitial (normalizeStock q.north) (normalizeStock q.south)⟩

/-- Axis-reduced invariant: on each opposite pair of pockets, at least one pocket is empty. -/
def AxisReduced {Tag : Type u} (q : QuadStock Tag) : Prop :=
  (stockIsEmpty q.east ∨ stockIsEmpty q.west) ∧
  (stockIsEmpty q.north ∨ stockIsEmpty q.south)

theorem axisReducedOrigin {Tag : Type u} : AxisReduced (quadStockOrigin : QuadStock Tag) :=
  ⟨.inl trivial, .inl trivial⟩

theorem axisReducedStep (t : TreeTag) {q : QuadStock TreeTag} (h : AxisReduced q) :
    AxisReduced (quadStockStep t q) :=
  match q, h with
  | ⟨_, _, .empty, _⟩, ⟨_, hNS⟩ => ⟨.inr trivial, hNS⟩
  | ⟨_, _, .node _ _ _, _⟩, ⟨hEW, hNS⟩ =>
    match hEW with
    | .inl hE => ⟨.inl hE, hNS⟩
    | .inr hW => False.elim hW

theorem axisReducedTurn {Tag : Type u} {q : QuadStock Tag} (h : AxisReduced q) :
    AxisReduced (quadStockTurn q) :=
  ⟨match h.2 with | .inl hn => .inr hn | .inr hs => .inl hs, h.1⟩

/-- Every state reachable from `quadStockOrigin` under `step` and `turn` is `AxisReduced`. -/
theorem quadStockReachAxisReduced {q : QuadStock TreeTag} (hq : PhaseReach quadStockSys q) :
    AxisReduced q :=
  lfpLeast (fun _ h =>
    match h with
    | .inl h0 => Eq.subst (motive := AxisReduced) h0.symm axisReducedOrigin
    | .inr (.inl ⟨t, _, hx, hEq⟩) => Eq.subst (motive := AxisReduced) hEq.symm (axisReducedStep t hx)
    | .inr (.inr ⟨_, hx, hEq⟩) => Eq.subst (motive := AxisReduced) hEq.symm (axisReducedTurn hx))
    q hq

private theorem normalizeStockIsZeroIff (x : Stock TreeTag) :
    normalizeStock x = canonicalStockInitial.zero ↔ stockIsEmpty x :=
  match x with
  | .empty => ⟨fun _ => trivial, fun _ => normalizeStockEmpty⟩
  | .node l a r =>
    ⟨fun h => False.elim (canonicalStockInitial.stepNeZero (normalizeStock (stockJoin l r))
      ((normalizeStockNode l a r).symm.trans h)),
     fun h => False.elim h⟩

private theorem signedDiffZeroIff (p n : CanonicalStock) :
    signedDiff canonicalStockInitial p n = .zero ↔ p = n :=
  let N := canonicalStockInitial
  have hZero : signedDiff N N.zero N.zero = .zero := signedDiffParts N .zero
  ⟨fun h =>
    have hEq := (signedDiffEqIff N p n N.zero N.zero).mp (h.trans hZero.symm)
    (N.addZeroRight p).symm.trans (hEq.trans (N.addZeroLeft n)),
   fun h =>
    ((signedDiffEqIff N p n N.zero N.zero).mpr
      ((N.addZeroRight p).trans (h.trans (N.addZeroLeft n).symm))).trans hZero⟩

/-- On `AxisReduced` states, pure structural emptiness agrees exactly with coordinate zero. -/
theorem isOriginQuadStockIffCoordZeroOfReduced {q : QuadStock TreeTag} (hRed : AxisReduced q) :
    isOriginQuadStock q ↔ quadStockCoord q = quadZero csRing :=
  ⟨fun ⟨hE, hN, hW, hS⟩ =>
    Quad.ext
      ((signedDiffZeroIff _ _).mpr
        (((normalizeStockIsZeroIff q.east).mpr hE).trans ((normalizeStockIsZeroIff q.west).mpr hW).symm))
      ((signedDiffZeroIff _ _).mpr
        (((normalizeStockIsZeroIff q.north).mpr hN).trans ((normalizeStockIsZeroIff q.south).mpr hS).symm)),
   fun hZ =>
    have hEW : normalizeStock q.east = normalizeStock q.west :=
      (signedDiffZeroIff _ _).mp (congrArg Quad.re hZ)
    have hNS : normalizeStock q.north = normalizeStock q.south :=
      (signedDiffZeroIff _ _).mp (congrArg Quad.im hZ)
    let pairEmpty : ∀ {x y : Stock TreeTag},
        normalizeStock x = normalizeStock y →
        (stockIsEmpty x ∨ stockIsEmpty y) →
        stockIsEmpty x ∧ stockIsEmpty y := fun hEq hOr =>
      match hOr with
      | .inl hx => ⟨hx, (normalizeStockIsZeroIff _).mp (hEq.symm.trans ((normalizeStockIsZeroIff _).mpr hx))⟩
      | .inr hy => ⟨(normalizeStockIsZeroIff _).mp (hEq.trans ((normalizeStockIsZeroIff _).mpr hy)), hy⟩
    let ew := pairEmpty hEW hRed.1
    let ns := pairEmpty hNS hRed.2
    ⟨ew.1, ns.1, ew.2, ns.2⟩⟩

/-- For all raw `q` (without requiring `AxisReduced`), `quadStockStep` acts as `+1` on coordinates. -/
theorem quadStockCoordStep (t : TreeTag) (q : QuadStock TreeTag) :
    quadStockCoord (quadStockStep t q) = quadAdd csRing (quadStockCoord q) (quadOne csRing) :=
  let N := canonicalStockInitial
  have hAddOne : ∀ p n : CanonicalStock,
      signedAdd N (signedDiff N p n) (signedOne N) = signedDiff N (N.step p) n := fun p n =>
    (congrArg (signedAdd N (signedDiff N p n)) (signedDiffParts N (signedOne N)).symm).trans
      ((signedAddDiff N p n N.one N.zero).trans
        (congr2 (signedDiff N)
          ((N.addStepRight p N.zero).trans (congrArg N.step (N.addZeroRight p)))
          (N.addZeroRight n)))
  have hRe : (quadStockCoord (quadStockStep t q)).re =
      csRing.add (quadStockCoord q).re csRing.one :=
    match q with
    | ⟨e, _, .empty, _⟩ =>
      (congr2 (signedDiff N) (normalizeAdd t e) rfl).trans
        (hAddOne (normalizeStock e) (normalizeStock .empty)).symm
    | ⟨e, _, .node l a r, _⟩ =>
      have hSwap : signedDiff N (normalizeStock e) (normalizeStock (stockJoin l r)) =
          signedDiff N (N.step (normalizeStock e)) (normalizeStock (.node l a r)) :=
        (signedDiffEqIff N _ _ _ _).mpr <|
          (congrArg (N.add (normalizeStock e)) (normalizeStockNode l a r)).trans
            ((N.addStepRight (normalizeStock e) (normalizeStock (stockJoin l r))).trans
              (N.addStepLeft (normalizeStock e) (normalizeStock (stockJoin l r))).symm)
      hSwap.trans (hAddOne (normalizeStock e) (normalizeStock (.node l a r))).symm
  have hIm : (quadStockCoord (quadStockStep t q)).im =
      csRing.add (quadStockCoord q).im csRing.zero :=
    match q with
    | ⟨_, _, .empty, _⟩ => (csRing.addZero _).symm
    | ⟨_, _, .node _ _ _, _⟩ => (csRing.addZero _).symm
  Quad.ext hRe hIm

/-- For all raw `q`, `quadStockTurn` acts as `×i` on coordinates. -/
theorem quadStockCoordTurn (q : QuadStock TreeTag) :
    quadStockCoord (quadStockTurn q) = mulI csRing (quadStockCoord q) :=
  Quad.ext
    (signedNegDiff canonicalStockInitial (normalizeStock q.north) (normalizeStock q.south)).symm
    rfl

private theorem signedAddOfInitialOne (a : CanonicalStock) :
    let N := canonicalStockInitial
    signedAdd N (signedOfInitial N a) (signedOne N) = signedOfInitial N (N.step a) :=
  let N := canonicalStockInitial
  have hL : signedDiff N a N.zero = signedOfInitial N a := by
    have hLe : NumberArithmetic.leDec N N.zero a = true :=
      (NumberArithmetic.leDecTrueIff N N.zero a).mpr (NumberArithmetic.zeroLe N a)
    exact (congrArg (fun b => match b with
      | true => signedOfInitial N (NumberArithmetic.sub N a N.zero)
      | false => signedNegOfInitial N (NumberArithmetic.sub N N.zero a)) hLe).trans
      (congrArg (signedOfInitial N) (NumberArithmetic.subZeroRight N a))
  have hStep : N.add a N.one = N.step a :=
    (N.addStepRight a N.zero).trans (congrArg N.step (N.addZeroRight a))
  have hR : signedDiff N (N.step a) N.zero = signedOfInitial N (N.step a) := by
    have hLe : NumberArithmetic.leDec N N.zero (N.step a) = true :=
      (NumberArithmetic.leDecTrueIff N N.zero (N.step a)).mpr (NumberArithmetic.zeroLe N (N.step a))
    exact (congrArg (fun b => match b with
      | true => signedOfInitial N (NumberArithmetic.sub N (N.step a) N.zero)
      | false => signedNegOfInitial N (NumberArithmetic.sub N N.zero (N.step a))) hLe).trans
      (congrArg (signedOfInitial N) (NumberArithmetic.subZeroRight N (N.step a)))
  calc signedAdd N (signedOfInitial N a) (signedOne N)
      = signedAdd N (signedDiff N a N.zero) (signedDiff N N.one N.zero) :=
          congr2 (signedAdd N) hL.symm (signedDiffParts N (signedOne N)).symm
    _ = signedDiff N (N.add a N.one) (N.add N.zero N.zero) :=
          signedAddDiff N a N.zero N.one N.zero
    _ = signedDiff N (N.step a) N.zero :=
          congr2 (signedDiff N) hStep (N.addZeroRight N.zero)
    _ = signedOfInitial N (N.step a) := hR

/-- Iterated `quadStockStep .leftAttach` built via `canonicalStockInitial.fold`. -/
def qsApplyStepN (k : CanonicalStock) (q : QuadStock TreeTag) : QuadStock TreeTag :=
  canonicalStockInitial.fold q (quadStockStep .leftAttach) k

theorem quadStockCoordApplyStepN (k : CanonicalStock) (q : QuadStock TreeTag) :
    quadStockCoord (qsApplyStepN k q) =
      quadAdd csRing (quadStockCoord q) (quadEmbed csRing (signedOfInitial canonicalStockInitial k)) :=
  let N := canonicalStockInitial
  N.induct
    (fun a => quadStockCoord (qsApplyStepN a q) =
      quadAdd csRing (quadStockCoord q) (quadEmbed csRing (signedOfInitial N a)))
    ((congrArg quadStockCoord (N.foldZero q (quadStockStep .leftAttach))).trans
      ((ziRing.addZero (quadStockCoord q)).symm.trans
        (congrArg (fun u => quadAdd csRing (quadStockCoord q) (quadEmbed csRing u)) (signedOfInitialZero N).symm)))
    (fun a ih =>
      calc quadStockCoord (qsApplyStepN (N.step a) q)
          = quadStockCoord (quadStockStep .leftAttach (qsApplyStepN a q)) :=
              congrArg quadStockCoord (N.foldStep q (quadStockStep .leftAttach) a)
        _ = quadAdd csRing (quadStockCoord (qsApplyStepN a q)) (quadOne csRing) :=
              quadStockCoordStep .leftAttach (qsApplyStepN a q)
        _ = quadAdd csRing (quadAdd csRing (quadStockCoord q) (quadEmbed csRing (signedOfInitial N a))) (quadOne csRing) :=
              congrArg (fun z => quadAdd csRing z (quadOne csRing)) ih
        _ = quadAdd csRing (quadStockCoord q) (quadAdd csRing (quadEmbed csRing (signedOfInitial N a)) (quadOne csRing)) :=
              ziRing.addAssoc _ _ _
        _ = quadAdd csRing (quadStockCoord q) (quadEmbed csRing (signedOfInitial N (N.step a))) :=
              congrArg (quadAdd csRing (quadStockCoord q))
                (Quad.ext (signedAddOfInitialOne a) (csRing.addZero csRing.zero)))
    k

private theorem axisReducedApplyStepN (k : CanonicalStock) {q : QuadStock TreeTag}
    (h : AxisReduced q) : AxisReduced (qsApplyStepN k q) :=
  canonicalStockInitial.induct
    (fun a => AxisReduced (qsApplyStepN a q))
    (Eq.subst (motive := AxisReduced) (canonicalStockInitial.foldZero q (quadStockStep .leftAttach)).symm h)
    (fun a ih => Eq.subst (motive := AxisReduced)
      (canonicalStockInitial.foldStep q (quadStockStep .leftAttach) a).symm
      (axisReducedStep .leftAttach ih))
    k

/-- Apply a signed integer shift `(x, 0)` along the East/West axis on `QuadStock TreeTag`. -/
def qsShiftReal (x : Signed CanonicalStock) (q : QuadStock TreeTag) : QuadStock TreeTag :=
  match x with
  | .zero => q
  | .pos p => qsApplyStepN (canonicalStockInitial.step p) q
  | .neg p => turn2 quadStockSys (qsApplyStepN (canonicalStockInitial.step p) (turn2 quadStockSys q))

theorem quadStockCoordShiftReal (x : Signed CanonicalStock) (q : QuadStock TreeTag) :
    quadStockCoord (qsShiftReal x q) = quadAdd csRing (quadStockCoord q) (quadEmbed csRing x) :=
  let N := canonicalStockInitial
  match x with
  | .zero => (ziRing.addZero (quadStockCoord q)).symm
  | .pos p =>
    (quadStockCoordApplyStepN (N.step p) q).trans
      (congrArg (fun u => quadAdd csRing (quadStockCoord q) (quadEmbed csRing u)) (signedOfInitialStep N p))
  | .neg p =>
    let k := signedOfInitial N (N.step p)
    have hNegK : quadNeg csRing (quadEmbed csRing k) = quadEmbed csRing (.neg p) :=
      Quad.ext (congrArg signedNeg (signedOfInitialStep N p)) (crNegZero csRing)
    have hTurn2Coord : ∀ r, quadStockCoord (turn2 quadStockSys r) = mulI csRing (mulI csRing (quadStockCoord r)) :=
      fun r => (quadStockCoordTurn (quadStockTurn r)).trans (congrArg (mulI csRing) (quadStockCoordTurn r))
    calc quadStockCoord (turn2 quadStockSys (qsApplyStepN (N.step p) (turn2 quadStockSys q)))
        = mulI csRing (mulI csRing (quadStockCoord (qsApplyStepN (N.step p) (turn2 quadStockSys q)))) := hTurn2Coord _
      _ = quadNeg csRing (quadStockCoord (qsApplyStepN (N.step p) (turn2 quadStockSys q))) := mulISq csRing _
      _ = quadNeg csRing (quadAdd csRing (quadStockCoord (turn2 quadStockSys q)) (quadEmbed csRing k)) :=
            congrArg (quadNeg csRing) (quadStockCoordApplyStepN (N.step p) (turn2 quadStockSys q))
      _ = quadNeg csRing (quadAdd csRing (quadNeg csRing (quadStockCoord q)) (quadEmbed csRing k)) :=
            congrArg (fun z => quadNeg csRing (quadAdd csRing z (quadEmbed csRing k)))
              ((hTurn2Coord q).trans (mulISq csRing _))
      _ = quadAdd csRing (quadNeg csRing (quadNeg csRing (quadStockCoord q))) (quadNeg csRing (quadEmbed csRing k)) :=
            crNegAdd ziRing _ _
      _ = quadAdd csRing (quadStockCoord q) (quadEmbed csRing (.neg p)) :=
            congr2 (quadAdd csRing) (crNegNeg ziRing _) hNegK

private theorem axisReducedShiftReal (x : Signed CanonicalStock) {q : QuadStock TreeTag}
    (h : AxisReduced q) : AxisReduced (qsShiftReal x q) :=
  match x with
  | .zero => h
  | .pos p => axisReducedApplyStepN (canonicalStockInitial.step p) h
  | .neg p => axisReducedTurn (axisReducedTurn (axisReducedApplyStepN (canonicalStockInitial.step p) (axisReducedTurn (axisReducedTurn h))))

/-- Constructive sequence of `step` and `turn` operations translating `QuadStock` by any `z ∈ ℤ[i]`. -/
def qsTranslate (z : Quad (Signed CanonicalStock)) (q : QuadStock TreeTag) : QuadStock TreeTag :=
  qsShiftReal z.re (quadStockSys.turn (qsShiftReal z.im (turn3 quadStockSys q)))

theorem quadStockCoordTranslate (z : Quad (Signed CanonicalStock)) (q : QuadStock TreeTag) :
    quadStockCoord (qsTranslate z q) = quadAdd csRing (quadStockCoord q) z :=
  have hTurn3Coord : quadStockCoord (turn3 quadStockSys q) =
      mulI csRing (mulI csRing (mulI csRing (quadStockCoord q))) :=
    (quadStockCoordTurn (turn2 quadStockSys q)).trans
      (congrArg (mulI csRing) ((quadStockCoordTurn (quadStockTurn q)).trans
        (congrArg (mulI csRing) (quadStockCoordTurn q))))
  have hIm : quadStockCoord (quadStockSys.turn (qsShiftReal z.im (turn3 quadStockSys q))) =
      quadAdd csRing (quadStockCoord q) ⟨csRing.zero, z.im⟩ :=
    calc quadStockCoord (quadStockSys.turn (qsShiftReal z.im (turn3 quadStockSys q)))
        = mulI csRing (quadStockCoord (qsShiftReal z.im (turn3 quadStockSys q))) :=
            quadStockCoordTurn _
      _ = mulI csRing (quadAdd csRing (quadStockCoord (turn3 quadStockSys q)) (quadEmbed csRing z.im)) :=
            congrArg (mulI csRing) (quadStockCoordShiftReal z.im (turn3 quadStockSys q))
      _ = mulI csRing (quadAdd csRing (mulI csRing (mulI csRing (mulI csRing (quadStockCoord q)))) (quadEmbed csRing z.im)) :=
            congrArg (fun u => mulI csRing (quadAdd csRing u (quadEmbed csRing z.im))) hTurn3Coord
      _ = quadAdd csRing (mulI csRing (mulI csRing (mulI csRing (mulI csRing (quadStockCoord q)))))
                         (mulI csRing (quadEmbed csRing z.im)) :=
            mulIAdd csRing _ _
      _ = quadAdd csRing (quadStockCoord q) ⟨csRing.zero, z.im⟩ :=
            congr2 (quadAdd csRing) (mulIFour csRing (quadStockCoord q)) (Quad.ext (crNegZero csRing) rfl)
  calc quadStockCoord (qsTranslate z q)
      = quadAdd csRing (quadStockCoord (quadStockSys.turn (qsShiftReal z.im (turn3 quadStockSys q)))) (quadEmbed csRing z.re) :=
          quadStockCoordShiftReal z.re _
    _ = quadAdd csRing (quadAdd csRing (quadStockCoord q) ⟨csRing.zero, z.im⟩) ⟨z.re, csRing.zero⟩ :=
          congrArg (fun u => quadAdd csRing u ⟨z.re, csRing.zero⟩) hIm
    _ = quadAdd csRing (quadStockCoord q) (quadAdd csRing ⟨csRing.zero, z.im⟩ ⟨z.re, csRing.zero⟩) :=
          ziRing.addAssoc _ _ _
    _ = quadAdd csRing (quadStockCoord q) z :=
          congrArg (quadAdd csRing (quadStockCoord q))
            (Quad.ext (csRing.zeroAdd z.re) (csRing.addZero z.im))

private theorem axisReducedTranslate (z : Quad (Signed CanonicalStock)) {q : QuadStock TreeTag}
    (h : AxisReduced q) : AxisReduced (qsTranslate z q) :=
  axisReducedShiftReal z.re
    (axisReducedTurn
      (axisReducedShiftReal z.im
        (axisReducedTurn (axisReducedTurn (axisReducedTurn h)))))

theorem phaseBehEqQsTranslate (z : Quad (Signed CanonicalStock))
    {q₁ q₂ : QuadStock TreeTag} (h : PhaseBehEq quadStockSys q₁ q₂) :
    PhaseBehEq quadStockSys (qsTranslate z q₁) (qsTranslate z q₂) :=
  have hStepN : ∀ (k : CanonicalStock) {u v : QuadStock TreeTag},
      PhaseBehEq quadStockSys u v → PhaseBehEq quadStockSys (qsApplyStepN k u) (qsApplyStepN k v) :=
    fun k =>
      canonicalStockInitial.induct
        (fun a => ∀ {u v : QuadStock TreeTag},
          PhaseBehEq quadStockSys u v → PhaseBehEq quadStockSys (qsApplyStepN a u) (qsApplyStepN a v))
        (fun {u v} huv =>
          Eq.subst (motive := fun x => PhaseBehEq quadStockSys x (qsApplyStepN canonicalStockInitial.zero v))
            (canonicalStockInitial.foldZero u (quadStockStep .leftAttach)).symm
            (Eq.subst (motive := fun y => PhaseBehEq quadStockSys u y)
              (canonicalStockInitial.foldZero v (quadStockStep .leftAttach)).symm huv))
        (fun a ih {u v} huv =>
          Eq.subst (motive := fun x => PhaseBehEq quadStockSys x (qsApplyStepN (canonicalStockInitial.step a) v))
            (canonicalStockInitial.foldStep u (quadStockStep .leftAttach) a).symm
            (Eq.subst (motive := fun y => PhaseBehEq quadStockSys (quadStockStep .leftAttach (qsApplyStepN a u)) y)
              (canonicalStockInitial.foldStep v (quadStockStep .leftAttach) a).symm
              (phaseBehEqStep (ih huv) .leftAttach)))
        k
  have hShift : ∀ (x : Signed CanonicalStock) {u v : QuadStock TreeTag},
      PhaseBehEq quadStockSys u v → PhaseBehEq quadStockSys (qsShiftReal x u) (qsShiftReal x v) :=
    fun x {_ _} huv =>
      match x with
      | .zero => huv
      | .pos p => hStepN (canonicalStockInitial.step p) huv
      | .neg p => phaseBehEqTurn2 (hStepN (canonicalStockInitial.step p) (phaseBehEqTurn2 huv))
  hShift z.re (phaseBehEqTurn (hShift z.im (phaseBehEqTurn3 h)))

/-- **Behavioral Equality Is Equal Displacement (§2A):** on `AxisReduced` states of the
coordinate-free heterogeneous system `quadStockSys` (with pure structural emptiness observation),
behavioral equivalence coincides *exactly* with equality of net displacement in `ℤ[i]`. -/
theorem quadStockBehEqIffCoordEq {q₁ q₂ : QuadStock TreeTag}
    (h1 : AxisReduced q₁) (h2 : AxisReduced q₂) :
    PhaseBehEq quadStockSys q₁ q₂ ↔ quadStockCoord q₁ = quadStockCoord q₂ :=
  ⟨fun hBeh =>
    let z := quadNeg csRing (quadStockCoord q₁)
    have hTrans := phaseBehEqQsTranslate z hBeh
    have hOrig1 : isOriginQuadStock (qsTranslate z q₁) :=
      (isOriginQuadStockIffCoordZeroOfReduced (axisReducedTranslate z h1)).mpr
        ((quadStockCoordTranslate z q₁).trans (ziRing.addRightNeg (quadStockCoord q₁)))
    have hOrig2 : isOriginQuadStock (qsTranslate z q₂) :=
      (phaseBehEqNow hTrans PUnit.unit).mp hOrig1
    have hSub : quadAdd csRing (quadStockCoord q₂) (quadNeg csRing (quadStockCoord q₁)) = quadZero csRing :=
      (quadStockCoordTranslate z q₂).symm.trans
        ((isOriginQuadStockIffCoordZeroOfReduced (axisReducedTranslate z h2)).mp hOrig2)
    ((crSubEqZeroIff ziRing (quadStockCoord q₂) (quadStockCoord q₁)).mp hSub).symm,
   fun hEq =>
    phaseBehEqOfClosed quadStockSys
      (fun u v => AxisReduced u ∧ AxisReduced v ∧ quadStockCoord u = quadStockCoord v)
      (fun _ _ ⟨hu, hv, huv⟩ _ =>
        ⟨fun hO => (isOriginQuadStockIffCoordZeroOfReduced hv).mpr
            (huv.symm.trans ((isOriginQuadStockIffCoordZeroOfReduced hu).mp hO)),
         fun hO => (isOriginQuadStockIffCoordZeroOfReduced hu).mpr
            (huv.trans ((isOriginQuadStockIffCoordZeroOfReduced hv).mp hO))⟩)
      (fun _ _ ⟨hu, hv, huv⟩ op =>
        match op with
        | .step t =>
          ⟨axisReducedStep t hu, axisReducedStep t hv,
           (quadStockCoordStep t _).trans
             ((congrArg (fun z => quadAdd csRing z (quadOne csRing)) huv).trans
               (quadStockCoordStep t _).symm)⟩
        | .turn =>
          ⟨axisReducedTurn hu, axisReducedTurn hv,
           (quadStockCoordTurn _).trans ((congrArg (mulI csRing) huv).trans (quadStockCoordTurn _).symm)⟩)
      ⟨h1, h2, hEq⟩⟩

/-- Reachability corollary of `quadStockBehEqIffCoordEq`. -/
theorem quadStockBehEqIffCoordEqOfReach {q₁ q₂ : QuadStock TreeTag}
    (h1 : PhaseReach quadStockSys q₁) (h2 : PhaseReach quadStockSys q₂) :
    PhaseBehEq quadStockSys q₁ q₂ ↔ quadStockCoord q₁ = quadStockCoord q₂ :=
  quadStockBehEqIffCoordEq (quadStockReachAxisReduced h1) (quadStockReachAxisReduced h2)

/-- `PhaseSameUnit` derived on the coordinate-free heterogeneous `quadStockSys`. -/
theorem quadStockSameUnit : PhaseSameUnit quadStockSys :=
  fun i j q hq =>
    have hRed := quadStockReachAxisReduced hq
    (quadStockBehEqIffCoordEq (axisReducedStep i hRed) (axisReducedStep j hRed)).mpr
      ((quadStockCoordStep i q).trans (quadStockCoordStep j q).symm)

/-- Derived East and North unit steps commute modulo `PhaseBehEq` (in fact literally equal for all
raw `q : QuadStock TreeTag`). -/
theorem quadStockCommutingAxes (i j : TreeTag) (q : QuadStock TreeTag) :
    PhaseBehEq quadStockSys
      (stepNorth quadStockSys i (stepEast quadStockSys j q))
      (stepEast quadStockSys j (stepNorth quadStockSys i q)) :=
  phaseBehEqOfEq quadStockSys (quadStockStepEastNorthCommEq i j q)

/-- Derived West-after-East cancels back to `q` modulo `PhaseBehEq` on all `AxisReduced` states
(note `AxisReduced` is genuinely needed: a non-reduced state `⟨1, 0, 1, 0⟩` cancels to origin
despite not being structurally empty). -/
theorem quadStockDerivedInversion (i j : TreeTag) {q : QuadStock TreeTag} (hq : AxisReduced q) :
    PhaseBehEq quadStockSys
      (stepWest quadStockSys i (stepEast quadStockSys j q)) q :=
  have hStep : AxisReduced (stepEast quadStockSys j q) := axisReducedStep j hq
  have hWest : AxisReduced (stepWest quadStockSys i (stepEast quadStockSys j q)) :=
    axisReducedTurn (axisReducedTurn (axisReducedStep i (axisReducedTurn (axisReducedTurn hStep))))
  have hTurn2Coord : ∀ r, quadStockCoord (turn2 quadStockSys r) = mulI csRing (mulI csRing (quadStockCoord r)) :=
    fun r => (quadStockCoordTurn (quadStockTurn r)).trans (congrArg (mulI csRing) (quadStockCoordTurn r))
  (quadStockBehEqIffCoordEq hWest hq).mpr <|
    calc quadStockCoord (stepWest quadStockSys i (stepEast quadStockSys j q))
        = mulI csRing (mulI csRing (quadStockCoord (quadStockStep i (turn2 quadStockSys (quadStockStep j q))))) := hTurn2Coord _
      _ = mulI csRing (mulI csRing (quadAdd csRing (quadStockCoord (turn2 quadStockSys (quadStockStep j q))) (quadOne csRing))) :=
            congrArg (fun z => mulI csRing (mulI csRing z)) (quadStockCoordStep i _)
      _ = mulI csRing (mulI csRing (quadAdd csRing (mulI csRing (mulI csRing (quadAdd csRing (quadStockCoord q) (quadOne csRing)))) (quadOne csRing))) :=
            congrArg (fun z => mulI csRing (mulI csRing (quadAdd csRing z (quadOne csRing))))
              ((hTurn2Coord _).trans (congrArg (fun u => mulI csRing (mulI csRing u)) (quadStockCoordStep j q)))
      _ = quadStockCoord q := coordPhaseSysSatisfiesPhaseOpLaws.stepWestSeedCancels i (quadStockCoord q)

private theorem quadStockCoordOrigin :
    quadStockCoord quadStockOrigin = quadZero csRing :=
  Quad.ext ((signedDiffZeroIff _ _).mpr rfl) ((signedDiffZeroIff _ _).mpr rfl)

/-- `turn²` behaves as `-I` (`J² = -I`) and `turn⁴` behaves as `I` on all raw `QuadStock` states. -/
theorem quadStockQuarterTurnSquaredIsNeg (q : QuadStock TreeTag) :
    quadStockCoord (turn2 quadStockSys q) = quadNeg csRing (quadStockCoord q) ∧
    (∀ i, PhaseBehEq quadStockSys (turn2 quadStockSys (quadStockSys.step i q))
      (stepWest quadStockSys i (turn2 quadStockSys q))) ∧
    PhaseBehEq quadStockSys (turn2 quadStockSys (turn2 quadStockSys q)) q :=
  let h := turnSqIsInversionOfTurnFour quadStockSys quadStockTurnFour
  ⟨((quadStockCoordTurn (quadStockTurn q)).trans (congrArg (mulI csRing) (quadStockCoordTurn q))).trans
      (mulISq csRing (quadStockCoord q)),
   fun i => h.2.1 i q,
   h.2.2 q⟩

/-- Orthogonal axis separation on `quadStockSys`: East (`+1`) vs. North (`+i`) and North (`+i`)
vs. West (`-1`) are strictly separated by `PhaseBehEq`. -/
theorem quadStockOrthogonalAxisSeparated (i : TreeTag) :
    ¬ PhaseBehEq quadStockSys (stepEast quadStockSys i quadStockOrigin) (stepNorth quadStockSys i quadStockOrigin) ∧
    ¬ PhaseBehEq quadStockSys (stepNorth quadStockSys i quadStockOrigin) (stepWest quadStockSys i quadStockOrigin) :=
  have hO : AxisReduced (quadStockOrigin : QuadStock TreeTag) := axisReducedOrigin
  have hER : AxisReduced (stepEast quadStockSys i quadStockOrigin) := axisReducedStep i hO
  have hNR : AxisReduced (stepNorth quadStockSys i quadStockOrigin) :=
    axisReducedTurn (axisReducedStep i (axisReducedTurn (axisReducedTurn (axisReducedTurn hO))))
  have hWR : AxisReduced (stepWest quadStockSys i quadStockOrigin) :=
    axisReducedTurn (axisReducedTurn (axisReducedStep i (axisReducedTurn (axisReducedTurn hO))))
  have hE : quadStockCoord (stepEast quadStockSys i quadStockOrigin) = quadOne csRing :=
    (quadStockCoordStep i quadStockOrigin).trans
      ((congrArg (fun u => quadAdd csRing u (quadOne csRing)) quadStockCoordOrigin).trans (ziRing.zeroAdd _))
  have hN : quadStockCoord (stepNorth quadStockSys i quadStockOrigin) = quadAxis csRing :=
    (quadStockCoordTurn _).trans
      ((congrArg (mulI csRing) hE).trans (Quad.ext (crNegZero csRing) rfl))
  have hW : quadStockCoord (stepWest quadStockSys i quadStockOrigin) = quadNeg csRing (quadOne csRing) :=
    (quadStockCoordTurn _).trans
      ((congrArg (mulI csRing) ((quadStockCoordTurn _).trans (congrArg (mulI csRing) hE))).trans
        (mulISq csRing (quadOne csRing)))
  ⟨fun h => signedOneNeZero canonicalStockInitial
      (congrArg Quad.re (hE.symm.trans (((quadStockBehEqIffCoordEq hER hNR).mp h).trans hN))),
   fun h => signedOneNeZero canonicalStockInitial
      (congrArg Quad.im (hN.symm.trans (((quadStockBehEqIffCoordEq hNR hWR).mp h).trans
        (hW.trans (Quad.ext rfl (crNegZero csRing))))))⟩

/-- Surjective canonical encoder from `ℤ[i] = Quad (Signed CanonicalStock)` to `QuadStock TreeTag`. -/
def encodeQuadStock (z : Quad (Signed CanonicalStock)) : QuadStock TreeTag :=
  qsTranslate z quadStockOrigin

theorem quadStockCoordEncodeQuadStock (z : Quad (Signed CanonicalStock)) :
    quadStockCoord (encodeQuadStock z) = z :=
  (quadStockCoordTranslate z quadStockOrigin).trans
    ((congrArg (fun u => quadAdd csRing u z) quadStockCoordOrigin).trans (ziRing.zeroAdd z))

theorem encodeQuadStockAxisReduced (z : Quad (Signed CanonicalStock)) :
    AxisReduced (encodeQuadStock z) :=
  axisReducedTranslate z axisReducedOrigin

theorem encodeQuadStockReachable (z : Quad (Signed CanonicalStock)) :
    PhaseReach quadStockSys (encodeQuadStock z) :=
  have hStepN : ∀ (k : CanonicalStock) {q : QuadStock TreeTag},
      PhaseReach quadStockSys q → PhaseReach quadStockSys (qsApplyStepN k q) :=
    fun k =>
      canonicalStockInitial.induct
        (fun a => ∀ {q : QuadStock TreeTag},
          PhaseReach quadStockSys q → PhaseReach quadStockSys (qsApplyStepN a q))
        (fun {q} hq => Eq.subst (motive := PhaseReach quadStockSys)
          (canonicalStockInitial.foldZero q (quadStockStep .leftAttach)).symm hq)
        (fun a ih {q} hq => Eq.subst (motive := PhaseReach quadStockSys)
          (canonicalStockInitial.foldStep q (quadStockStep .leftAttach) a).symm
          (phaseReachStep (P := quadStockSys) .leftAttach (ih hq)))
        k
  have hShift : ∀ (x : Signed CanonicalStock) {q : QuadStock TreeTag},
      PhaseReach quadStockSys q → PhaseReach quadStockSys (qsShiftReal x q) :=
    fun x {_} hq =>
      match x with
      | .zero => hq
      | .pos p => hStepN (canonicalStockInitial.step p) hq
      | .neg p => phaseReachTurn (phaseReachTurn (hStepN (canonicalStockInitial.step p) (phaseReachTurn (phaseReachTurn hq))))
  hShift z.re (phaseReachTurn (hShift z.im (phaseReachTurn (phaseReachTurn (phaseReachTurn (phaseReachOrigin quadStockSys))))))

theorem encodeQuadStockIntertwines (z : Quad (Signed CanonicalStock)) (t : TreeTag) :
    PhaseBehEq quadStockSys (quadStockSys.step t (encodeQuadStock z))
      (encodeQuadStock (quadAdd csRing z (quadOne csRing))) ∧
    PhaseBehEq quadStockSys (quadStockSys.turn (encodeQuadStock z))
      (encodeQuadStock (mulI csRing z)) :=
  have hR := encodeQuadStockAxisReduced z
  ⟨(quadStockBehEqIffCoordEq (axisReducedStep t hR) (encodeQuadStockAxisReduced _)).mpr <|
    (quadStockCoordStep t (encodeQuadStock z)).trans
      ((congrArg (fun u => quadAdd csRing u (quadOne csRing)) (quadStockCoordEncodeQuadStock z)).trans
        (quadStockCoordEncodeQuadStock (quadAdd csRing z (quadOne csRing))).symm),
   (quadStockBehEqIffCoordEq (axisReducedTurn hR) (encodeQuadStockAxisReduced _)).mpr <|
    (quadStockCoordTurn (encodeQuadStock z)).trans
      ((congrArg (mulI csRing) (quadStockCoordEncodeQuadStock z)).trans
        (quadStockCoordEncodeQuadStock (mulI csRing z)).symm)⟩

/-! ## §2B. Free Path-History Carrier `PhaseWalk TreeTag` & Bridge to `QuadStock` -/

/-- Free inductive walk carrier over an arbitrary tag type (zero `Nat`, zero `List`, zero `Fin`). -/
inductive PhaseWalk (Tag : Type u) : Type u where
  | origin : PhaseWalk Tag
  | move (tag : Tag) (w : PhaseWalk Tag) : PhaseWalk Tag
  | rot (w : PhaseWalk Tag) : PhaseWalk Tag

/-- Predicate observing whether the outermost constructor is `.move` with a given tag. -/
private def headIsMoveTag (t : TreeTag) : PhaseWalk TreeTag → Prop
  | .move a _ => sameTreeTagProp t a
  | _ => False

/-- Predicate observing whether the outermost constructor is `.rot`. -/
def lastWasRot {Tag : Type u} : PhaseWalk Tag → Prop
  | .rot _ => True
  | _ => False

/-- Computable zero-`Nat` net displacement evaluation into `ℤ[i] = Quad (Signed CanonicalStock)`. -/
def evalWalk {Tag : Type u} : PhaseWalk Tag → Quad (Signed CanonicalStock)
  | .origin => quadZero csRing
  | .move _ w => quadAdd csRing (evalWalk w) (quadOne csRing)
  | .rot w => mulI csRing (evalWalk w)

/-- Tag-blind, history-blind origin predicate on `PhaseWalk`. -/
def isOriginWalk {Tag : Type u} (w : PhaseWalk Tag) : Prop :=
  evalWalk w = quadZero csRing

/-- Boolean decidability witness for `isOriginWalk` via `ComplexAlgebra.signedDecEq`. -/
def isOriginWalkDec {Tag : Type u} (w : PhaseWalk Tag) : Bool :=
  let z := evalWalk w
  signedDecEq canonicalStockInitial z.re .zero && signedDecEq canonicalStockInitial z.im .zero

theorem isOriginWalkDecTrueIff {Tag : Type u} (w : PhaseWalk Tag) :
    isOriginWalkDec w = true ↔ isOriginWalk w :=
  let z := evalWalk w
  let d1 := signedDecEq canonicalStockInitial z.re .zero
  let d2 := signedDecEq canonicalStockInitial z.im .zero
  match h1 : d1, h2 : d2 with
  | true, true =>
    ⟨fun _ => Quad.ext
      ((signedDecEqTrueIff canonicalStockInitial z.re .zero).mp h1)
      ((signedDecEqTrueIff canonicalStockInitial z.im .zero).mp h2),
     fun _ => congr2 (fun a b => a && b) h1 h2⟩
  | false, _ =>
    ⟨fun h => False.elim (falseNeTrue ((congrArg (fun b => b && d2) h1).symm.trans h)),
     fun h => False.elim (falseNeTrue (h1.symm.trans ((signedDecEqTrueIff canonicalStockInitial z.re .zero).mpr (congrArg Quad.re h))))⟩
  | true, false =>
    ⟨fun h => False.elim (falseNeTrue ((congr2 (fun a b => a && b) h1 h2).symm.trans h)),
     fun h => False.elim (falseNeTrue (h2.symm.trans ((signedDecEqTrueIff canonicalStockInitial z.im .zero).mpr (congrArg Quad.im h))))⟩

/-- Standard four-beat `PhaseSystem` on the heterogeneous carrier `PhaseWalk TreeTag`. -/
def phaseWalkSys : PhaseSystem (PhaseWalk TreeTag) TreeTag PUnit.{1} where
  origin := .origin
  step := .move
  turn := .rot
  ask := fun _ w => isOriginWalk w
  seedTag := .leftAttach

/-- Syntactic heterogeneity 1: distinct tags produce distinct raw walks. -/
theorem phaseWalkDistinctTagsDiffer :
    PhaseWalk.move TreeTag.leftAttach .origin ≠ PhaseWalk.move TreeTag.rightAttach .origin :=
  fun h => Eq.subst (motive := headIsMoveTag .leftAttach) h trivial

/-- Syntactic heterogeneity 2: derived North-after-East and East-after-North are distinct raw walks. -/
theorem phaseWalkOrderDiffer :
    stepNorth phaseWalkSys .leftAttach (stepEast phaseWalkSys .rightAttach .origin) ≠
    stepEast phaseWalkSys .rightAttach (stepNorth phaseWalkSys .leftAttach .origin) :=
  fun h => Eq.subst (motive := lastWasRot) h trivial

/-- Syntactic heterogeneity 3: derived West-after-East does not cancel syntactically to `.origin`. -/
theorem phaseWalkCancelDiffer :
    stepWest phaseWalkSys .leftAttach (stepEast phaseWalkSys .leftAttach .origin) ≠ .origin :=
  fun h => Eq.subst (motive := lastWasRot) h trivial

/-- Iterated `step .leftAttach` count times (built via `canonicalStockInitial.fold`, zero `Nat`). -/
def applyStepN (k : CanonicalStock) (w : PhaseWalk TreeTag) : PhaseWalk TreeTag :=
  canonicalStockInitial.fold w (PhaseWalk.move .leftAttach) k

theorem evalWalkApplyStepN (k : CanonicalStock) (w : PhaseWalk TreeTag) :
    evalWalk (applyStepN k w) =
      quadAdd csRing (evalWalk w) (quadEmbed csRing (signedOfInitial canonicalStockInitial k)) :=
  let N := canonicalStockInitial
  N.induct
    (fun a => evalWalk (applyStepN a w) =
      quadAdd csRing (evalWalk w) (quadEmbed csRing (signedOfInitial N a)))
    ((congrArg evalWalk (N.foldZero w (PhaseWalk.move .leftAttach))).trans
      ((ziRing.addZero (evalWalk w)).symm.trans
        (congrArg (fun u => quadAdd csRing (evalWalk w) (quadEmbed csRing u)) (signedOfInitialZero N).symm)))
    (fun a ih =>
      calc evalWalk (applyStepN (N.step a) w)
          = evalWalk (PhaseWalk.move .leftAttach (applyStepN a w)) :=
              congrArg evalWalk (N.foldStep w (PhaseWalk.move .leftAttach) a)
        _ = quadAdd csRing (evalWalk (applyStepN a w)) (quadOne csRing) := rfl
        _ = quadAdd csRing (quadAdd csRing (evalWalk w) (quadEmbed csRing (signedOfInitial N a))) (quadOne csRing) :=
              congrArg (fun z => quadAdd csRing z (quadOne csRing)) ih
        _ = quadAdd csRing (evalWalk w) (quadAdd csRing (quadEmbed csRing (signedOfInitial N a)) (quadOne csRing)) :=
              ziRing.addAssoc _ _ _
        _ = quadAdd csRing (evalWalk w) (quadEmbed csRing (signedOfInitial N (N.step a))) :=
              congrArg (quadAdd csRing (evalWalk w))
                (Quad.ext (signedAddOfInitialOne a) (csRing.addZero csRing.zero)))
    k

/-- Apply a signed integer shift `(x, 0)` along the East/West axis using `step` and `turn²`. -/
def shiftReal (x : Signed CanonicalStock) (w : PhaseWalk TreeTag) : PhaseWalk TreeTag :=
  match x with
  | .zero => w
  | .pos p => applyStepN (canonicalStockInitial.step p) w
  | .neg p => turn2 phaseWalkSys (applyStepN (canonicalStockInitial.step p) (turn2 phaseWalkSys w))

theorem evalWalkShiftReal (x : Signed CanonicalStock) (w : PhaseWalk TreeTag) :
    evalWalk (shiftReal x w) = quadAdd csRing (evalWalk w) (quadEmbed csRing x) :=
  let N := canonicalStockInitial
  match x with
  | .zero => (ziRing.addZero (evalWalk w)).symm
  | .pos p =>
    (evalWalkApplyStepN (N.step p) w).trans
      (congrArg (fun u => quadAdd csRing (evalWalk w) (quadEmbed csRing u)) (signedOfInitialStep N p))
  | .neg p =>
    let k := signedOfInitial N (N.step p)
    have hk : k = .pos p := signedOfInitialStep N p
    have hNegK : quadNeg csRing (quadEmbed csRing k) = quadEmbed csRing (.neg p) :=
      Quad.ext (congrArg signedNeg hk) (crNegZero csRing)
    calc evalWalk (turn2 phaseWalkSys (applyStepN (N.step p) (turn2 phaseWalkSys w)))
        = mulI csRing (mulI csRing (evalWalk (applyStepN (N.step p) (turn2 phaseWalkSys w)))) := rfl
      _ = quadNeg csRing (evalWalk (applyStepN (N.step p) (turn2 phaseWalkSys w))) := mulISq csRing _
      _ = quadNeg csRing (quadAdd csRing (mulI csRing (mulI csRing (evalWalk w))) (quadEmbed csRing k)) :=
            congrArg (quadNeg csRing) (evalWalkApplyStepN (N.step p) (turn2 phaseWalkSys w))
      _ = quadNeg csRing (quadAdd csRing (quadNeg csRing (evalWalk w)) (quadEmbed csRing k)) :=
            congrArg (fun z => quadNeg csRing (quadAdd csRing z (quadEmbed csRing k))) (mulISq csRing _)
      _ = quadAdd csRing (quadNeg csRing (quadNeg csRing (evalWalk w))) (quadNeg csRing (quadEmbed csRing k)) :=
            crNegAdd ziRing _ _
      _ = quadAdd csRing (evalWalk w) (quadEmbed csRing (.neg p)) :=
            congr2 (quadAdd csRing) (crNegNeg ziRing _) hNegK

/-- Constructive zero-`Nat` sequence of `step` and `rot` moves translating by any `z ∈ ℤ[i]`. -/
def translateWalk (z : Quad (Signed CanonicalStock)) (w : PhaseWalk TreeTag) : PhaseWalk TreeTag :=
  shiftReal z.re (phaseWalkSys.turn (shiftReal z.im (turn3 phaseWalkSys w)))

theorem evalWalkTranslateWalk (z : Quad (Signed CanonicalStock)) (w : PhaseWalk TreeTag) :
    evalWalk (translateWalk z w) = quadAdd csRing (evalWalk w) z :=
  have hIm : evalWalk (phaseWalkSys.turn (shiftReal z.im (turn3 phaseWalkSys w))) =
      quadAdd csRing (evalWalk w) ⟨csRing.zero, z.im⟩ :=
    calc mulI csRing (evalWalk (shiftReal z.im (turn3 phaseWalkSys w)))
        = mulI csRing (quadAdd csRing (mulI csRing (mulI csRing (mulI csRing (evalWalk w)))) (quadEmbed csRing z.im)) :=
            congrArg (mulI csRing) (evalWalkShiftReal z.im (turn3 phaseWalkSys w))
      _ = quadAdd csRing (mulI csRing (mulI csRing (mulI csRing (mulI csRing (evalWalk w)))))
                         (mulI csRing (quadEmbed csRing z.im)) :=
            mulIAdd csRing _ _
      _ = quadAdd csRing (evalWalk w) ⟨csRing.zero, z.im⟩ :=
            congr2 (quadAdd csRing) (mulIFour csRing (evalWalk w)) (Quad.ext (crNegZero csRing) rfl)
  calc evalWalk (translateWalk z w)
      = quadAdd csRing (evalWalk (phaseWalkSys.turn (shiftReal z.im (turn3 phaseWalkSys w)))) (quadEmbed csRing z.re) :=
          evalWalkShiftReal z.re _
    _ = quadAdd csRing (quadAdd csRing (evalWalk w) ⟨csRing.zero, z.im⟩) ⟨z.re, csRing.zero⟩ :=
          congrArg (fun u => quadAdd csRing u ⟨z.re, csRing.zero⟩) hIm
    _ = quadAdd csRing (evalWalk w) (quadAdd csRing ⟨csRing.zero, z.im⟩ ⟨z.re, csRing.zero⟩) :=
          ziRing.addAssoc _ _ _
    _ = quadAdd csRing (evalWalk w) z :=
          congrArg (quadAdd csRing (evalWalk w))
            (Quad.ext (csRing.zeroAdd z.re) (csRing.addZero z.im))

theorem phaseBehEqTranslateWalk (z : Quad (Signed CanonicalStock))
    {w₁ w₂ : PhaseWalk TreeTag} (h : PhaseBehEq phaseWalkSys w₁ w₂) :
    PhaseBehEq phaseWalkSys (translateWalk z w₁) (translateWalk z w₂) :=
  have hStepN : ∀ (k : CanonicalStock) {u v : PhaseWalk TreeTag},
      PhaseBehEq phaseWalkSys u v → PhaseBehEq phaseWalkSys (applyStepN k u) (applyStepN k v) :=
    fun k =>
      canonicalStockInitial.induct
        (fun a => ∀ {u v : PhaseWalk TreeTag},
          PhaseBehEq phaseWalkSys u v → PhaseBehEq phaseWalkSys (applyStepN a u) (applyStepN a v))
        (fun {u v} huv =>
          Eq.subst (motive := fun x => PhaseBehEq phaseWalkSys x (applyStepN canonicalStockInitial.zero v))
            (canonicalStockInitial.foldZero u (PhaseWalk.move .leftAttach)).symm
            (Eq.subst (motive := fun y => PhaseBehEq phaseWalkSys u y)
              (canonicalStockInitial.foldZero v (PhaseWalk.move .leftAttach)).symm huv))
        (fun a ih {u v} huv =>
          Eq.subst (motive := fun x => PhaseBehEq phaseWalkSys x (applyStepN (canonicalStockInitial.step a) v))
            (canonicalStockInitial.foldStep u (PhaseWalk.move .leftAttach) a).symm
            (Eq.subst (motive := fun y => PhaseBehEq phaseWalkSys (PhaseWalk.move .leftAttach (applyStepN a u)) y)
              (canonicalStockInitial.foldStep v (PhaseWalk.move .leftAttach) a).symm
              (phaseBehEqStep (ih huv) .leftAttach)))
        k
  have hShift : ∀ (x : Signed CanonicalStock) {u v : PhaseWalk TreeTag},
      PhaseBehEq phaseWalkSys u v → PhaseBehEq phaseWalkSys (shiftReal x u) (shiftReal x v) :=
    fun x {_ _} huv =>
      match x with
      | .zero => huv
      | .pos p => hStepN (canonicalStockInitial.step p) huv
      | .neg p => phaseBehEqTurn2 (hStepN (canonicalStockInitial.step p) (phaseBehEqTurn2 huv))
  hShift z.re (phaseBehEqTurn (hShift z.im (phaseBehEqTurn3 h)))

/-- **Flagship Bidirectional Theorem (§2):** behavioral equivalence on the heterogeneous carrier
`PhaseWalk TreeTag` coincides *exactly* with equality of net displacement in `ℤ[i]`. -/
theorem phaseWalkBehEqIffEvalEq (w₁ w₂ : PhaseWalk TreeTag) :
    PhaseBehEq phaseWalkSys w₁ w₂ ↔ evalWalk w₁ = evalWalk w₂ :=
  ⟨fun hBeh =>
    let z := quadNeg csRing (evalWalk w₁)
    have hTrans := phaseBehEqTranslateWalk z hBeh
    have hOrig1 : isOriginWalk (translateWalk z w₁) :=
      (evalWalkTranslateWalk z w₁).trans (ziRing.addRightNeg (evalWalk w₁))
    have hOrig2 : isOriginWalk (translateWalk z w₂) :=
      (phaseBehEqNow hTrans PUnit.unit).mp hOrig1
    have hSub : quadAdd csRing (evalWalk w₂) (quadNeg csRing (evalWalk w₁)) = quadZero csRing :=
      (evalWalkTranslateWalk z w₂).symm.trans hOrig2
    ((crSubEqZeroIff ziRing (evalWalk w₂) (evalWalk w₁)).mp hSub).symm,
   fun hEq =>
    phaseBehEqOfClosed phaseWalkSys (fun u v => evalWalk u = evalWalk v)
      (fun _ _ huv _ =>
        ⟨fun hu => huv.symm.trans hu, fun hv => huv.trans hv⟩)
      (fun _ _ huv op =>
        match op with
        | .step _ => congrArg (fun z => quadAdd csRing z (quadOne csRing)) huv
        | .turn => congrArg (mulI csRing) huv)
      hEq⟩

/-- `PhaseSameUnit` derived directly on the heterogeneous `PhaseWalk TreeTag`. -/
theorem phaseWalkSameUnit : PhaseSameUnit phaseWalkSys :=
  fun _ _ _ _ => (phaseWalkBehEqIffEvalEq _ _).mpr rfl

/-- Derived East and North unit steps commute modulo `PhaseBehEq`. -/
theorem phaseWalkCommutingAxes (i j : TreeTag) (w : PhaseWalk TreeTag) :
    PhaseBehEq phaseWalkSys
      (stepNorth phaseWalkSys i (stepEast phaseWalkSys j w))
      (stepEast phaseWalkSys j (stepNorth phaseWalkSys i w)) :=
  (phaseWalkBehEqIffEvalEq _ _).mpr <|
    have hNorth : ∀ (t : TreeTag) (u : PhaseWalk TreeTag),
        evalWalk (stepNorth phaseWalkSys t u) = quadAdd csRing (evalWalk u) (quadAxis csRing) :=
      fun _ u =>
        (mulIAdd csRing _ (quadOne csRing)).trans
          (congr2 (quadAdd csRing) (mulIFour csRing (evalWalk u)) (Quad.ext (crNegZero csRing) rfl))
    calc evalWalk (stepNorth phaseWalkSys i (stepEast phaseWalkSys j w))
        = quadAdd csRing (quadAdd csRing (evalWalk w) (quadOne csRing)) (quadAxis csRing) := hNorth i _
      _ = quadAdd csRing (evalWalk w) (quadAdd csRing (quadOne csRing) (quadAxis csRing)) :=
            ziRing.addAssoc _ _ _
      _ = quadAdd csRing (evalWalk w) (quadAdd csRing (quadAxis csRing) (quadOne csRing)) :=
            congrArg (quadAdd csRing (evalWalk w)) (ziRing.addComm _ _)
      _ = quadAdd csRing (quadAdd csRing (evalWalk w) (quadAxis csRing)) (quadOne csRing) :=
            (ziRing.addAssoc _ _ _).symm
      _ = evalWalk (stepEast phaseWalkSys j (stepNorth phaseWalkSys i w)) :=
            congrArg (fun z => quadAdd csRing z (quadOne csRing)) (hNorth i w).symm

/-- Derived West-after-East cancels back to `w` modulo `PhaseBehEq`. -/
theorem phaseWalkDerivedInversion (i j : TreeTag) (w : PhaseWalk TreeTag) :
    PhaseBehEq phaseWalkSys
      (stepWest phaseWalkSys i (stepEast phaseWalkSys j w)) w :=
  (phaseWalkBehEqIffEvalEq _ _).mpr <|
    coordPhaseSysSatisfiesPhaseOpLaws.stepWestSeedCancels i (evalWalk w)

/-- `turn²` behaves as `-I` (`J² = -I`) and `turn⁴` behaves as `I` on `PhaseWalk TreeTag`. -/
theorem phaseWalkQuarterTurnSquaredIsNeg (w : PhaseWalk TreeTag) :
    evalWalk (turn2 phaseWalkSys w) = quadNeg csRing (evalWalk w) ∧
    (∀ i, PhaseBehEq phaseWalkSys (turn2 phaseWalkSys (phaseWalkSys.step i w))
      (stepWest phaseWalkSys i (turn2 phaseWalkSys w))) ∧
    PhaseBehEq phaseWalkSys (turn2 phaseWalkSys (turn2 phaseWalkSys w)) w :=
  ⟨mulISq csRing (evalWalk w),
   fun _ => (phaseWalkBehEqIffEvalEq _ _).mpr (congrArg (fun z => mulI csRing (mulI csRing (quadAdd csRing z (quadOne csRing)))) (mulIFour csRing (evalWalk w)).symm),
   (phaseWalkBehEqIffEvalEq _ _).mpr (mulIFour csRing (evalWalk w))⟩

/-- Orthogonal axis separation on `PhaseWalk TreeTag`: East (`+1`) vs. North (`+i`) and
North (`+i`) vs. West (`-1`) are strictly separated by `PhaseBehEq`. -/
theorem phaseWalkOrthogonalAxisSeparated (i : TreeTag) :
    ¬ PhaseBehEq phaseWalkSys (stepEast phaseWalkSys i .origin) (stepNorth phaseWalkSys i .origin) ∧
    ¬ PhaseBehEq phaseWalkSys (stepNorth phaseWalkSys i .origin) (stepWest phaseWalkSys i .origin) :=
  have hE : evalWalk (stepEast phaseWalkSys i .origin) = quadOne csRing := ziRing.zeroAdd _
  have hN : evalWalk (stepNorth phaseWalkSys i .origin) = quadAxis csRing :=
    calc mulI csRing (quadAdd csRing (mulI csRing (mulI csRing (mulI csRing (quadZero csRing)))) (quadOne csRing))
        = mulI csRing (quadAdd csRing (quadZero csRing) (quadOne csRing)) :=
            congrArg (fun z => mulI csRing (quadAdd csRing z (quadOne csRing)))
              ((congrArg (mulI csRing)
                  ((mulISq csRing (quadZero csRing)).trans
                    (Quad.ext (w := quadZero csRing) (crNegZero csRing) (crNegZero csRing)))).trans
                (mulIZero csRing))
      _ = mulI csRing (quadOne csRing) := congrArg (mulI csRing) (ziRing.zeroAdd _)
      _ = quadAxis csRing := Quad.ext (crNegZero csRing) rfl
  have hW : evalWalk (stepWest phaseWalkSys i .origin) = quadNeg csRing (quadOne csRing) :=
    calc mulI csRing (mulI csRing (quadAdd csRing (mulI csRing (mulI csRing (quadZero csRing))) (quadOne csRing)))
        = quadNeg csRing (quadAdd csRing (quadZero csRing) (quadOne csRing)) :=
            (mulISq csRing _).trans
              (congrArg (fun z => quadNeg csRing (quadAdd csRing z (quadOne csRing)))
                ((mulISq csRing (quadZero csRing)).trans (Quad.ext (crNegZero csRing) (crNegZero csRing))))
      _ = quadNeg csRing (quadOne csRing) := congrArg (quadNeg csRing) (ziRing.zeroAdd _)
  ⟨fun h => signedOneNeZero canonicalStockInitial (congrArg Quad.re (hE.symm.trans (((phaseWalkBehEqIffEvalEq _ _).mp h).trans hN))),
   fun h => signedOneNeZero canonicalStockInitial (congrArg Quad.im (hN.symm.trans (((phaseWalkBehEqIffEvalEq _ _).mp h).trans (hW.trans (Quad.ext rfl (crNegZero csRing))))))⟩

/-- Surjective canonical encoder from `ℤ[i] = Quad (Signed CanonicalStock)` to `PhaseWalk TreeTag`. -/
def encodeCoord (z : Quad (Signed CanonicalStock)) : PhaseWalk TreeTag :=
  translateWalk z .origin

theorem evalWalkEncodeCoord (z : Quad (Signed CanonicalStock)) :
    evalWalk (encodeCoord z) = z :=
  (evalWalkTranslateWalk z .origin).trans (ziRing.zeroAdd z)

theorem encodeCoordIntertwines (z : Quad (Signed CanonicalStock)) (t : TreeTag) :
    PhaseBehEq phaseWalkSys (phaseWalkSys.step t (encodeCoord z))
      (encodeCoord (quadAdd csRing z (quadOne csRing))) ∧
    PhaseBehEq phaseWalkSys (phaseWalkSys.turn (encodeCoord z))
      (encodeCoord (mulI csRing z)) :=
  ⟨(phaseWalkBehEqIffEvalEq _ _).mpr <|
    (congrArg (fun u => quadAdd csRing u (quadOne csRing)) (evalWalkEncodeCoord z)).trans
      (evalWalkEncodeCoord (quadAdd csRing z (quadOne csRing))).symm,
   (phaseWalkBehEqIffEvalEq _ _).mpr <|
    (congrArg (mulI csRing) (evalWalkEncodeCoord z)).trans
      (evalWalkEncodeCoord (mulI csRing z)).symm⟩

theorem encodeCoordReachable (z : Quad (Signed CanonicalStock)) :
    PhaseReach phaseWalkSys (encodeCoord z) :=
  have hStepN : ∀ (k : CanonicalStock) {w : PhaseWalk TreeTag},
      PhaseReach phaseWalkSys w → PhaseReach phaseWalkSys (applyStepN k w) :=
    fun k =>
      canonicalStockInitial.induct
        (fun a => ∀ {w : PhaseWalk TreeTag},
          PhaseReach phaseWalkSys w → PhaseReach phaseWalkSys (applyStepN a w))
        (fun {w} hw => Eq.subst (motive := PhaseReach phaseWalkSys)
          (canonicalStockInitial.foldZero w (PhaseWalk.move .leftAttach)).symm hw)
        (fun a ih {w} hw => Eq.subst (motive := PhaseReach phaseWalkSys)
          (canonicalStockInitial.foldStep w (PhaseWalk.move .leftAttach) a).symm
          (phaseReachStep (P := phaseWalkSys) .leftAttach (ih hw)))
        k
  have hShift : ∀ (x : Signed CanonicalStock) {w : PhaseWalk TreeTag},
      PhaseReach phaseWalkSys w → PhaseReach phaseWalkSys (shiftReal x w) :=
    fun x {_} hw =>
      match x with
      | .zero => hw
      | .pos p => hStepN (canonicalStockInitial.step p) hw
      | .neg p => phaseReachTurn (phaseReachTurn (hStepN (canonicalStockInitial.step p) (phaseReachTurn (phaseReachTurn hw))))
  hShift z.re (phaseReachTurn (hShift z.im (phaseReachTurn (phaseReachTurn (phaseReachTurn (phaseReachOrigin phaseWalkSys))))))

/-! ### Bridge Between Coordinate-Free `QuadStock` (§2A) and `PhaseWalk` (§2B) -/

/-- Execute a free `PhaseWalk TreeTag` inside the coordinate-free local-cancellation machine `QuadStock TreeTag`. -/
def walkToQuadStock : PhaseWalk TreeTag → QuadStock TreeTag
  | .origin => quadStockOrigin
  | .move t w => quadStockStep t (walkToQuadStock w)
  | .rot w => quadStockTurn (walkToQuadStock w)

theorem walkToQuadStockReach (w : PhaseWalk TreeTag) :
    PhaseReach quadStockSys (walkToQuadStock w) :=
  match w with
  | .origin => phaseReachOrigin quadStockSys
  | .move t u => phaseReachStep t (walkToQuadStockReach u)
  | .rot u => phaseReachTurn (walkToQuadStockReach u)

theorem quadStockCoordWalkToQuadStock (w : PhaseWalk TreeTag) :
    quadStockCoord (walkToQuadStock w) = evalWalk w :=
  match w with
  | .origin => Quad.ext (signedDiffZeroIff _ _ |>.mpr rfl) (signedDiffZeroIff _ _ |>.mpr rfl)
  | .move t u =>
    (quadStockCoordStep t (walkToQuadStock u)).trans
      (congrArg (fun z => quadAdd csRing z (quadOne csRing)) (quadStockCoordWalkToQuadStock u))
  | .rot u =>
    (quadStockCoordTurn (walkToQuadStock u)).trans
      (congrArg (mulI csRing) (quadStockCoordWalkToQuadStock u))

/-- **Bridge Theorem (§2A ↔ §2B):** coordinate-free `quadStockSys` (with pure structural emptiness
observation) and free path-history `phaseWalkSys` induce the exact same behavioral quotient `ℤ[i]`. -/
theorem quadStockBehEqBridgeToPhaseWalk :
    (∀ w₁ w₂ : PhaseWalk TreeTag,
      PhaseBehEq quadStockSys (walkToQuadStock w₁) (walkToQuadStock w₂) ↔
      PhaseBehEq phaseWalkSys w₁ w₂) ∧
    (∀ {q₁ q₂ : QuadStock TreeTag},
      AxisReduced q₁ → AxisReduced q₂ →
      (PhaseBehEq quadStockSys q₁ q₂ ↔
       PhaseBehEq phaseWalkSys (encodeCoord (quadStockCoord q₁)) (encodeCoord (quadStockCoord q₂)))) :=
  ⟨fun w₁ w₂ =>
    (quadStockBehEqIffCoordEqOfReach (walkToQuadStockReach w₁) (walkToQuadStockReach w₂)).trans
      (Iff.trans
        (Iff.intro
          (fun h => (quadStockCoordWalkToQuadStock w₁).symm.trans (h.trans (quadStockCoordWalkToQuadStock w₂)))
          (fun h => (quadStockCoordWalkToQuadStock w₁).trans (h.trans (quadStockCoordWalkToQuadStock w₂).symm)))
        (phaseWalkBehEqIffEvalEq w₁ w₂).symm),
   fun {q₁ q₂} h1 h2 =>
    (quadStockBehEqIffCoordEq h1 h2).trans
      (Iff.trans
        (Iff.intro
          (fun h => (evalWalkEncodeCoord (quadStockCoord q₁)).trans (h.trans (evalWalkEncodeCoord (quadStockCoord q₂)).symm))
          (fun h => (evalWalkEncodeCoord (quadStockCoord q₁)).symm.trans (h.trans (evalWalkEncodeCoord (quadStockCoord q₂)))))
        (phaseWalkBehEqIffEvalEq (encodeCoord (quadStockCoord q₁)) (encodeCoord (quadStockCoord q₂))).symm)⟩

/-! ## §3. Four Example Regimes of Operations on `PhaseWalk TreeTag` -/

/-! ### Regime 1: Drop `turn` (`step` + `isOrigin` only) → 2-State Collapse -/

/-- Synchronous step offering `step` operations only (no `turn`). -/
def syncStepOnly (p q : PhaseWalk TreeTag × PhaseWalk TreeTag) : Prop :=
  ∃ t : TreeTag, q = (.move t p.1, .move t p.2)

/-- Coinductive behavioral equivalence without `turn`. -/
def StepOnlyBehEq (w₁ w₂ : PhaseWalk TreeTag) : Prop :=
  BestSound syncStepOnly (fun p => ContextEq phaseWalkSys.ask p.1 p.2) (w₁, w₂)

/-- One-step reachability operator for `step` alone (no `turn`). -/
def stepReachOp (K : PhaseWalk TreeTag → Prop) (w : PhaseWalk TreeTag) : Prop :=
  w = .origin ∨ ∃ t u, K u ∧ w = .move t u

theorem stepReachOpMono : MonotoneOp stepReachOp :=
  fun _ _ hSub _ h =>
    match h with
    | .inl h0 => .inl h0
    | .inr ⟨t, u, hu, hEq⟩ => .inr ⟨t, u, hSub u hu, hEq⟩

/-- States reachable from `.origin` using `step` alone (no `turn`). -/
def StepReach : PhaseWalk TreeTag → Prop :=
  Lfp stepReachOp

theorem stepReachEvalNonnegImZero {w : PhaseWalk TreeTag} (hw : StepReach w) :
    (evalWalk w).im = Signed.zero ∧
    (signedLt canonicalStockInitial Signed.zero (evalWalk w).re ∨ (evalWalk w).re = Signed.zero) :=
  let ord := canonicalStockSignedOrderedRing
  lfpLeast (fun _ h =>
    match h with
    | .inl h0 =>
      Eq.subst (motive := fun u => (evalWalk u).im = Signed.zero ∧
          (signedLt canonicalStockInitial Signed.zero (evalWalk u).re ∨ (evalWalk u).re = Signed.zero)) h0.symm
        ⟨rfl, .inr rfl⟩
    | .inr ⟨_, _, ⟨hIm, hRe⟩, hEq⟩ =>
      Eq.subst (motive := fun z => (evalWalk z).im = Signed.zero ∧
          (signedLt canonicalStockInitial Signed.zero (evalWalk z).re ∨ (evalWalk z).re = Signed.zero)) hEq.symm
        ⟨(congrArg (fun x => csRing.add x csRing.zero) hIm).trans (csRing.addZero csRing.zero),
         .inl (match hRe with
          | .inl hp => ordAddPos ord hp (ordZeroLtOne ord)
          | .inr h0 =>
            Eq.subst (motive := signedLt canonicalStockInitial Signed.zero)
              ((congrArg (fun x => csRing.add x csRing.one) h0).trans (csRing.zeroAdd csRing.one)).symm
              (ordZeroLtOne ord))⟩)
    w hw

/-- **Regime 1:** Dropping `turn` collapses all `StepReach` states to 2 classes `{origin, away}`. -/
theorem stepOnlyCollapsesToTwoStates {w₁ w₂ : PhaseWalk TreeTag}
    (h1 : StepReach w₁) (h2 : StepReach w₂) :
    StepOnlyBehEq w₁ w₂ ↔ (isOriginWalk w₁ ↔ isOriginWalk w₂) :=
  let ord := canonicalStockSignedOrderedRing
  have hStepNotOrig : ∀ {w : PhaseWalk TreeTag} (t : TreeTag), StepReach w → ¬ isOriginWalk (.move t w) :=
    fun {_} _ hw hO =>
      match (stepReachEvalNonnegImZero hw).2 with
      | .inl hPos =>
        have hSumPos : signedLt canonicalStockInitial .zero (csRing.add (evalWalk _).re csRing.one) :=
          ordAddPos ord hPos (ordZeroLtOne ord)
        ord.ltIrrefl .zero (Eq.subst (motive := signedLt canonicalStockInitial .zero) (congrArg Quad.re hO) hSumPos)
      | .inr h0 =>
        have hOne : csRing.add (evalWalk _).re csRing.one = csRing.one :=
          (congrArg (fun x => csRing.add x csRing.one) h0).trans (csRing.zeroAdd csRing.one)
        signedOneNeZero canonicalStockInitial (hOne.symm.trans (congrArg Quad.re hO))
  ⟨fun h => (bestSoundFor syncStepOnly (fun p => ContextEq phaseWalkSys.ask p.1 p.2)).2 (w₁, w₂) h PUnit.unit,
   fun hIff =>
     have hSound : SoundFor syncStepOnly
         (fun p => StepReach p.1 ∧ StepReach p.2 ∧ (isOriginWalk p.1 ↔ isOriginWalk p.2))
         (fun p => ContextEq phaseWalkSys.ask p.1 p.2) :=
       ⟨fun p ⟨hp1, hp2, _⟩ _ hStep =>
         match hStep with
         | ⟨t, hEq⟩ =>
           have hNew : StepReach (PhaseWalk.move t p.1) ∧ StepReach (PhaseWalk.move t p.2) ∧
               (isOriginWalk (PhaseWalk.move t p.1) ↔ isOriginWalk (PhaseWalk.move t p.2)) :=
             ⟨lfpPrefixed stepReachOpMono (PhaseWalk.move t p.1) (.inr ⟨t, p.1, hp1, rfl⟩),
              lfpPrefixed stepReachOpMono (PhaseWalk.move t p.2) (.inr ⟨t, p.2, hp2, rfl⟩),
              ⟨fun h => False.elim (hStepNotOrig t hp1 h), fun h => False.elim (hStepNotOrig t hp2 h)⟩⟩
           Eq.subst (motive := fun r => StepReach r.1 ∧ StepReach r.2 ∧ (isOriginWalk r.1 ↔ isOriginWalk r.2))
             hEq.symm hNew,
        fun _ ⟨_, _, h⟩ _ => h⟩
     hSound.withinBest (w₁, w₂) ⟨h1, h2, hIff⟩⟩

/-! ### Regime 2: Replace 4-Cycle `turn` with 2-Cycle `flip := turn²` → 1D `ℤ` (No `J² = -I`) -/

/-- Same carrier `PhaseWalk TreeTag`, with the quarter-turn `rot` replaced by the half-turn
`flip := rot ∘ rot` (negating `(a, b) ↦ (-a, -b)`). -/
def flipPhaseSys : PhaseSystem (PhaseWalk TreeTag) TreeTag PUnit.{1} where
  origin := .origin
  step := .move
  turn := fun w => .rot (.rot w)
  ask := fun _ w => isOriginWalk w
  seedTag := .leftAttach

/-- Every state reachable in `flipPhaseSys` stays strictly on the 1D real axis (`im = 0`). -/
theorem flipReachImZero {w : PhaseWalk TreeTag} (hw : PhaseReach flipPhaseSys w) :
    (evalWalk w).im = Signed.zero :=
  lfpLeast (fun _ h =>
    match h with
    | .inl h0 => Eq.subst (motive := fun u => (evalWalk u).im = Signed.zero) h0.symm rfl
    | .inr (.inl ⟨_, _, hu, hEq⟩) =>
      Eq.subst (motive := fun u => (evalWalk u).im = Signed.zero) hEq.symm
        ((congrArg (fun x => csRing.add x csRing.zero) hu).trans (csRing.addZero csRing.zero))
    | .inr (.inr ⟨_, hu, hEq⟩) =>
      Eq.subst (motive := fun u => (evalWalk u).im = Signed.zero) hEq.symm
        ((congrArg signedNeg hu).trans (crNegZero csRing)))
    w hw

/-- Constructive 1D shift using only `step` and `flip := rot ∘ rot`. -/
def flipShift (x : Signed CanonicalStock) (w : PhaseWalk TreeTag) : PhaseWalk TreeTag :=
  match x with
  | .zero => w
  | .pos p => applyStepN (canonicalStockInitial.step p) w
  | .neg p => flipPhaseSys.turn (applyStepN (canonicalStockInitial.step p) (flipPhaseSys.turn w))

theorem flipShiftReach (x : Signed CanonicalStock) {w : PhaseWalk TreeTag}
    (hw : PhaseReach flipPhaseSys w) : PhaseReach flipPhaseSys (flipShift x w) :=
  have hStepN : ∀ (k : CanonicalStock) {u : PhaseWalk TreeTag},
      PhaseReach flipPhaseSys u → PhaseReach flipPhaseSys (applyStepN k u) :=
    fun k =>
      canonicalStockInitial.induct
        (fun a => ∀ {u : PhaseWalk TreeTag},
          PhaseReach flipPhaseSys u → PhaseReach flipPhaseSys (applyStepN a u))
        (fun {u} hu => Eq.subst (motive := PhaseReach flipPhaseSys)
          (canonicalStockInitial.foldZero u (PhaseWalk.move .leftAttach)).symm hu)
        (fun a ih {u} hu => Eq.subst (motive := PhaseReach flipPhaseSys)
          (canonicalStockInitial.foldStep u (PhaseWalk.move .leftAttach) a).symm
          (phaseReachStep (P := flipPhaseSys) .leftAttach (ih hu)))
        k
  match x with
  | .zero => hw
  | .pos p => hStepN (canonicalStockInitial.step p) hw
  | .neg p => phaseReachTurn (hStepN (canonicalStockInitial.step p) (phaseReachTurn hw))

theorem evalWalkFlipShift (x : Signed CanonicalStock) (w : PhaseWalk TreeTag) :
    evalWalk (flipShift x w) = quadAdd csRing (evalWalk w) (quadEmbed csRing x) :=
  evalWalkShiftReal x w

theorem flipBehEqShift (x : Signed CanonicalStock) {w₁ w₂ : PhaseWalk TreeTag}
    (h : PhaseBehEq flipPhaseSys w₁ w₂) :
    PhaseBehEq flipPhaseSys (flipShift x w₁) (flipShift x w₂) :=
  have hStepN : ∀ (k : CanonicalStock) {u v : PhaseWalk TreeTag},
      PhaseBehEq flipPhaseSys u v → PhaseBehEq flipPhaseSys (applyStepN k u) (applyStepN k v) :=
    fun k =>
      canonicalStockInitial.induct
        (fun a => ∀ {u v : PhaseWalk TreeTag},
          PhaseBehEq flipPhaseSys u v → PhaseBehEq flipPhaseSys (applyStepN a u) (applyStepN a v))
        (fun {u v} huv =>
          Eq.subst (motive := fun z => PhaseBehEq flipPhaseSys z (applyStepN canonicalStockInitial.zero v))
            (canonicalStockInitial.foldZero u (PhaseWalk.move .leftAttach)).symm
            (Eq.subst (motive := fun y => PhaseBehEq flipPhaseSys u y)
              (canonicalStockInitial.foldZero v (PhaseWalk.move .leftAttach)).symm huv))
        (fun a ih {u v} huv =>
          Eq.subst (motive := fun z => PhaseBehEq flipPhaseSys z (applyStepN (canonicalStockInitial.step a) v))
            (canonicalStockInitial.foldStep u (PhaseWalk.move .leftAttach) a).symm
            (Eq.subst (motive := fun y => PhaseBehEq flipPhaseSys (PhaseWalk.move .leftAttach (applyStepN a u)) y)
              (canonicalStockInitial.foldStep v (PhaseWalk.move .leftAttach) a).symm
              (phaseBehEqStep (ih huv) .leftAttach)))
        k
  match x with
  | .zero => h
  | .pos p => hStepN (canonicalStockInitial.step p) h
  | .neg p => phaseBehEqTurn (hStepN (canonicalStockInitial.step p) (phaseBehEqTurn h))

/-- **Regime 2a:** Replacing the 4-cycle `turn` with the 2-cycle `flip` collapses the reachable
world strictly to the 1D integer line `ℤ = Signed CanonicalStock`. -/
theorem flipRegimeStaysOneDimensional :
    (∀ w, PhaseReach flipPhaseSys w → (evalWalk w).im = Signed.zero) ∧
    (∀ w₁ w₂, PhaseReach flipPhaseSys w₁ → PhaseReach flipPhaseSys w₂ →
      (PhaseBehEq flipPhaseSys w₁ w₂ ↔ (evalWalk w₁).re = (evalWalk w₂).re)) ∧
    (∀ x : Signed CanonicalStock,
      PhaseReach flipPhaseSys (flipShift x .origin) ∧
      evalWalk (flipShift x .origin) = quadEmbed csRing x) :=
  ⟨fun _ hw => flipReachImZero hw,
   fun w₁ w₂ h1 h2 =>
     ⟨fun hBeh =>
       let z := signedNeg (evalWalk w₁).re
       have hTrans := flipBehEqShift z hBeh
       have hOrig1 : isOriginWalk (flipShift z w₁) :=
         (evalWalkFlipShift z w₁).trans
           (Quad.ext (csRing.addRightNeg _)
             ((congrArg (fun u => csRing.add u csRing.zero) (flipReachImZero h1)).trans (csRing.addZero csRing.zero)))
       have hOrig2 : isOriginWalk (flipShift z w₂) :=
         (phaseBehEqNow hTrans PUnit.unit).mp hOrig1
       have hReSub : csRing.add (evalWalk w₂).re z = csRing.zero :=
         congrArg Quad.re ((evalWalkFlipShift z w₂).symm.trans hOrig2)
       ((crSubEqZeroIff csRing (evalWalk w₂).re (evalWalk w₁).re).mp hReSub).symm,
      fun hRe =>
        phaseBehEqOfClosed flipPhaseSys (fun u v => evalWalk u = evalWalk v)
          (fun _ _ huv _ => ⟨fun hu => huv.symm.trans hu, fun hv => huv.trans hv⟩)
          (fun _ _ huv op =>
            match op with
            | .step _ => congrArg (fun z => quadAdd csRing z (quadOne csRing)) huv
            | .turn => congrArg (fun z => mulI csRing (mulI csRing z)) huv)
          (Quad.ext hRe ((flipReachImZero h1).trans (flipReachImZero h2).symm))⟩,
   fun x => ⟨flipShiftReach x (phaseReachOrigin flipPhaseSys),
             (evalWalkFlipShift x .origin).trans (ziRing.zeroAdd (quadEmbed csRing x))⟩⟩

/-- **Regime 2b:** Inside the 1D `ℤ` quotient induced by `flip`, no scalar or additive
half-inversion `J² = -I` can exist (`ComplexAlgebra.noHalfInversionOnSigned`). -/
theorem flipRegimeAdmitsNoHalfInversion :
    (¬ ∃ k : Signed CanonicalStock,
        signedMul canonicalStockInitial k k = signedNeg (signedOne canonicalStockInitial)) ∧
    (¬ ∃ J : Signed CanonicalStock → Signed CanonicalStock,
        (∀ x y, J (signedAdd canonicalStockInitial x y) = signedAdd canonicalStockInitial (J x) (J y)) ∧
        (∀ x, J (J x) = signedNeg x)) :=
  noHalfInversionOnSigned canonicalStockInitial

/-! ### Regime 4: Tag and Order Queries Break the Quotient -/

/-- Adding a single tag-reading question breaks `PhaseSameUnit`. -/
theorem phaseTagQueryBreaksSameUnit :
    let taggedSys : PhaseSystem (PhaseWalk TreeTag) TreeTag PUnit.{1} :=
      { origin := .origin
        step := .move
        turn := .rot
        ask := fun _ w => headIsMoveTag .leftAttach w
        seedTag := .leftAttach }
    ¬ PhaseSameUnit taggedSys :=
  fun hSame =>
    (phaseBehEqNow (hSame .leftAttach .rightAttach .origin (phaseReachOrigin _)) PUnit.unit).mp trivial

/-- Adding a single path-order question (`lastWasRot`) breaks commutativity between
`stepNorth (stepEast .origin)` and `stepEast (stepNorth .origin)` despite identical net
displacement `(1, 1)`. -/
theorem phaseOrderQueryBreaksCommutativity :
    let orderSys : PhaseSystem (PhaseWalk TreeTag) TreeTag PUnit.{1} :=
      { origin := .origin
        step := .move
        turn := .rot
        ask := fun _ w => lastWasRot w
        seedTag := .leftAttach }
    let ne1 := stepNorth orderSys .leftAttach (stepEast orderSys .rightAttach .origin)
    let ne2 := stepEast orderSys .rightAttach (stepNorth orderSys .leftAttach .origin)
    evalWalk ne1 = evalWalk ne2 ∧
    PhaseBehEq phaseWalkSys ne1 ne2 ∧
    ¬ PhaseBehEq orderSys ne1 ne2 :=
  let ne1 := stepNorth phaseWalkSys .leftAttach (stepEast phaseWalkSys .rightAttach .origin)
  let ne2 := stepEast phaseWalkSys .rightAttach (stepNorth phaseWalkSys .leftAttach .origin)
  have hEvalEq : evalWalk ne1 = evalWalk ne2 :=
    (phaseWalkBehEqIffEvalEq ne1 ne2).mp (phaseWalkCommutingAxes .leftAttach .rightAttach .origin)
  ⟨hEvalEq,
   (phaseWalkBehEqIffEvalEq ne1 ne2).mpr hEvalEq,
   fun hBeh => (phaseBehEqNow hBeh PUnit.unit).mp trivial⟩

/-! ### Flagship Summary: Four Example Regimes on `PhaseWalk TreeTag` -/

/-- **Flagship (§3):** Four example regimes of operations on one carrier, `PhaseWalk TreeTag`: three
quotients, then one where `PhaseSameUnit` and `PhaseBehEq` fail. Other regimes are not ruled out. -/
theorem phaseFourRegimeQuotients :
    (∀ w₁ w₂, StepReach w₁ → StepReach w₂ →
      (StepOnlyBehEq w₁ w₂ ↔ (isOriginWalk w₁ ↔ isOriginWalk w₂))) ∧
    ((∀ w, PhaseReach flipPhaseSys w → (evalWalk w).im = Signed.zero) ∧
     (∀ w₁ w₂, PhaseReach flipPhaseSys w₁ → PhaseReach flipPhaseSys w₂ →
       (PhaseBehEq flipPhaseSys w₁ w₂ ↔ (evalWalk w₁).re = (evalWalk w₂).re)) ∧
     ((¬ ∃ k : Signed CanonicalStock,
        signedMul canonicalStockInitial k k = signedNeg (signedOne canonicalStockInitial)) ∧
      (¬ ∃ J : Signed CanonicalStock → Signed CanonicalStock,
        (∀ x y, J (signedAdd canonicalStockInitial x y) = signedAdd canonicalStockInitial (J x) (J y)) ∧
        (∀ x, J (J x) = signedNeg x)))) ∧
    ((∀ w₁ w₂, PhaseBehEq phaseWalkSys w₁ w₂ ↔ evalWalk w₁ = evalWalk w₂) ∧
     (∀ z : Quad (Signed CanonicalStock), evalWalk (encodeCoord z) = z)) ∧
    ((¬ PhaseSameUnit { origin := .origin, step := .move, turn := .rot,
                        ask := fun (_ : PUnit.{1}) w => headIsMoveTag .leftAttach w,
                        seedTag := .leftAttach }) ∧
     (¬ PhaseBehEq { origin := .origin, step := .move, turn := .rot,
                     ask := fun (_ : PUnit.{1}) w => lastWasRot w,
                     seedTag := .leftAttach }
          (stepNorth phaseWalkSys .leftAttach (stepEast phaseWalkSys .rightAttach .origin))
          (stepEast phaseWalkSys .rightAttach (stepNorth phaseWalkSys .leftAttach .origin)))) :=
  ⟨fun _ _ h1 h2 => stepOnlyCollapsesToTwoStates h1 h2,
   ⟨flipRegimeStaysOneDimensional.1,
    flipRegimeStaysOneDimensional.2.1,
    flipRegimeAdmitsNoHalfInversion⟩,
   ⟨phaseWalkBehEqIffEvalEq, evalWalkEncodeCoord⟩,
   ⟨phaseTagQueryBreaksSameUnit, phaseOrderQueryBreaksCommutativity.2.2⟩⟩

end Dao.Core.Number.ComplexGenesis
