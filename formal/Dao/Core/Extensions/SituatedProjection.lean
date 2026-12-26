import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Structure.EncounterSediment
import Dao.Core.Number.CounterMachine

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Situated Projection and Witness-Bearing Worlds

How does a monist state-and-change world carry situated actions, self-maintaining bearers,
unbounded compositional possibilities, and honest external witness ports without collapsing
persistence into universal viability, finite-prefix blindness, or normative preference?

**Main theorem.** `situatedCanKeepClosed`: a monist step operator formulated with concrete branch
witnesses and an explicit effect setoid is closed under both observation equality and the effect
equivalence relation, without forming quotients.

**Main theorem.** `canonBranchesSound`, `canonBranchesComplete`, `canonBranchesDistinct`:
executable finite-horizon branch deduplication modulo a Boolean equivalence retains only original
branches, represents every original branch up to equivalence, and emits pairwise non-equivalent
representatives.

**Main theorem.** `bearerWitnessIffGfpDiamond`, `bearerWitnessIffViableOfDetSerial`,
`closedBearerWitnessIffViableOfSerial`: an existential bearer witness coincides exactly with the
greatest fixed point of guarded reachability-in-one-step; under determinism and seriality it
recovers the full viability kernel, and adding step-closure recovers the viability kernel on any
serial world.

**Main theorem.** `boundedSurvivalNotImpliesBearerWitness`: one rooted decaying world survives
every finite horizon yet inhabits no bearer witness.

**Main theorem.** `bearerTransportsUnderNoEscape`, `closedBearerTransportsUnderNoEscape`,
`unforeseenExpansionBreaksClosedBearer`: bearer witnesses transport across unknown future carrier
expansions under guard pushforward, while closed bearer witnesses require the no-escape condition
that a single leaky transition breaks.

**Main theorem.** `unboundedCompositionalActions`: a fixed local single-bit flip rule on Boolean
lists yields composite states with arbitrarily many pairwise-distinct next states, with no finite
action menu.

**Main theorem.** `noFiniteCodeSpaceEnumeratesAllBearerClasses`: no code-indexed Boolean family
internally enumerates its own diagonal predicate class.

**Main theorem.** `bearerWitnessIffNeverHalts`, `noInternalBearerDeciderOnDiagFamily`: on any
deterministic counter machine, bearer witnesses over non-halting states coincide with non-halting;
on any supplied diagonal-flip-closed family, no internal machine decides bearer persistence by
halting with output zero.

**Main theorem.** `monistPrefixSplitBlindsSoundAlarm`, `witnessPortRestoresBearerCert`: any
finite-prefix split leaves every sound alarm silent on an unsafe trajectory, while attaching a
separating Boolean witness port restores exact certification and separates the split pair.

**Main theorem.** `bearerWitnessParasiteSymmetryBoundary`, `mutualistVsParasiteBearerWitness`:
persistence-only bearer predicates are parameter-independent and cannot entail preferring a
mutualist branch over an isomorphic parasitic branch.

## Scope and Prior Art

Distilled from earlier archived explorations of canonical representatives in scale condensation,
projection versus computation barriers, and open-ontology stage evolution, without importing any
archived files. All counter-machine undecidability results remain strictly conditional on the
supplied diagonal-flip closure premise. No unconditional Turing completeness, universal encoding,
or derivation of evaluative norms from persistence alone is claimed.
-/

-- Archived references (consulted for naming and prior art only; never imported):
-- - archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/OpenOntology/ScaleCondensationTheory.lean (canonRep)
-- - archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/ProjectionVsComputation.lean (ProjectionVsComputation)
-- - archive/v1-final:theories/becoming/results/wisdom/pages/open-ontology-and-scale-condensation.md

namespace Dao.Core.Extensions.SituatedProjection

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Structure.EncounterSediment
open Dao.Core.Number.NumberGenesis
open Dao.Core.Number.CounterMachine

universe u v w z

/-! ## §1. Monist Substrate, Setoid Situated Actions, and Canonical Branches -/

/-- Monist state-and-change world carrying a single primitive step relation on `S`. -/
structure MonistWorld (S : Type u) where
  step : S → S → Prop

/-- Action-erased single-unit process induced by a monist world. -/
def MonistWorld.toProcess {S : Type u} (W : MonistWorld S) : Process S PUnit.{1} where
  step s _ t := W.step s t

/-- The unlabeled step relation of `W.toProcess` is identically `W.step`. -/
theorem monistToProcessStepRel {S : Type u} (W : MonistWorld S) (s t : S) :
    stepRel W.toProcess s t ↔ W.step s t :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩

/-- Determinism of a monist world: every state has at most one successor. -/
def DeterministicWorld {S : Type u} (W : MonistWorld S) : Prop :=
  ∀ x y₁ y₂, W.step x y₁ → W.step x y₂ → y₁ = y₂

/-- Seriality of a monist world: every state has at least one successor. -/
def SerialWorld {S : Type u} (W : MonistWorld S) : Prop :=
  ∀ x, ∃ y, W.step x y

/-- View a monist world with an observation map and guard as a single-action `Unit.Triple`. -/
def monistTriple {S : Type u} {O : Type w}
    (W : MonistWorld S) (obs : S → O) (guard : S → Prop) :
    Dao.Core.Kernel.Unit.Triple S PUnit.{1} O where
  proc := W.toProcess
  window := obs
  guard := guard

/-- Merging all actions of a `Unit.Triple` into `OneOperator.noChoice` produces the same step
relation as `MonistWorld.mk (stepRel T.proc)`. -/
theorem monistNoChoiceStepIff {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) (s : S) (a : PUnit.{1}) (t : S) :
    (MonistWorld.mk (stepRel T.proc)).toProcess.step s a t ↔ (noChoice T).proc.step s a t :=
  Iff.rfl

/-- `OneOperator.CanKeep` on the monist no-choice world recovers `T.body` exactly. -/
theorem monistCanKeepNoChoiceIffBody {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) (s : S) :
    CanKeep (monistTriple (MonistWorld.mk (stepRel T.proc)) T.window T.guard) s ↔ T.body s :=
  (bodyIffNoChoice T s).symm

/-- Concrete one-step branch witness leaving state `s`. -/
structure BranchWitness {S : Type u} (W : MonistWorld S) (s : S) where
  target : S
  stepOk : W.step s target

/-- Effect-equivalence relation on situated branch witnesses derived from a state relation. -/
def SameBranchEffect {S : Type u} {W : MonistWorld S} (sameEff : S → S → Prop)
    {s : S} (b₁ b₂ : BranchWitness W s) : Prop :=
  sameEff b₁.target b₂.target

/-- Explicit setoid packaging an effect-equivalence relation on `S` without forming quotients. -/
def SituatedActSetoid {S : Type u} (sameEff : S → S → Prop)
    (hRefl : ∀ x, sameEff x x)
    (hSymm : ∀ {x y}, sameEff x y → sameEff y x)
    (hTrans : ∀ {x y z}, sameEff x y → sameEff y z → sameEff x z) : Setoid S where
  r := sameEff
  iseqv := ⟨hRefl, hSymm, hTrans⟩

/-- Monist step operator respectful under `obs` and effect setoid `E`: at every state sharing
`obs s`, the guard holds, a concrete branch witness exists, and every `E`-equivalent outcome of
every branch witness preserves both `G` and `K`. -/
def situatedChooseOp {S : Type u} {O : Type w}
    (W : MonistWorld S) (E : Setoid S) (obs : S → O) (G : S → Prop)
    (K : S → Prop) (s : S) : Prop :=
  ∀ r, obs s = obs r →
    G r ∧ Nonempty (BranchWitness W r) ∧
      ∀ (b : BranchWitness W r) t', E.r b.target t' → G t' ∧ K t'

theorem situatedChooseOpMono {S : Type u} {O : Type w}
    (W : MonistWorld S) (E : Setoid S) (obs : S → O) (G : S → Prop) :
    MonotoneOp (situatedChooseOp W E obs G) :=
  fun _ _ hSub _ hOp r hObs =>
    let ⟨hG, hBr, hClosed⟩ := hOp r hObs
    ⟨hG, hBr, fun b t' hEff => ⟨(hClosed b t' hEff).1, hSub t' (hClosed b t' hEff).2⟩⟩

/-- Greatest fixed point of situated choice respectful under `obs` and effect setoid `E`. -/
def SituatedCanKeep {S : Type u} {O : Type w}
    (W : MonistWorld S) (E : Setoid S) (obs : S → O) (G : S → Prop) : S → Prop :=
  Gfp (situatedChooseOp W E obs G)

/-- Coinductive characterization of `SituatedCanKeep`. -/
theorem situatedCanKeepIff {S : Type u} {O : Type w}
    (W : MonistWorld S) (E : Setoid S) (obs : S → O) (G : S → Prop) (s : S) :
    SituatedCanKeep W E obs G s ↔
      ∃ K : S → Prop, K s ∧ ∀ r, K r → situatedChooseOp W E obs G K r :=
  ⟨fun h => ⟨SituatedCanKeep W E obs G, h,
     fun r hr => (gfpFixed (situatedChooseOpMono W E obs G) r).mp hr⟩,
   fun ⟨_, hs, hPost⟩ => gfpGreatest hPost s hs⟩

/-- **`situatedCanKeepClosed`:** `SituatedCanKeep` is closed under observation equality and
under any effect equivalence `E` respected by `obs`, and implies `OneOperator.CanKeep` on the
corresponding `monistTriple` (using reflexivity of `E` alone, with no quotients). -/
theorem situatedCanKeepClosed {S : Type u} {O : Type w}
    (W : MonistWorld S) (E : Setoid S) (obs : S → O) (G : S → Prop) :
    Closed (fun x y => obs x = obs y) (SituatedCanKeep W E obs G) ∧
    ((∀ x y, E.r x y → obs x = obs y) →
      Closed E.r (SituatedCanKeep W E obs G)) ∧
    (∀ s, SituatedCanKeep W E obs G s → CanKeep (monistTriple W obs G) s) := by
  have hObsClosed : Closed (fun x y => obs x = obs y) (SituatedCanKeep W E obs G) := by
    intro x hx y hxy
    have hStep := (gfpFixed (situatedChooseOpMono W E obs G) x).mp hx
    exact (gfpFixed (situatedChooseOpMono W E obs G) y).mpr fun r hyr =>
      hStep r (hxy.trans hyr)
  have hEffClosed : (∀ x y, E.r x y → obs x = obs y) →
      Closed E.r (SituatedCanKeep W E obs G) :=
    fun hResp x hx y hxy => hObsClosed x hx y (hResp x y hxy)
  have hToCanKeep : ∀ s, SituatedCanKeep W E obs G s → CanKeep (monistTriple W obs G) s := by
    intro s hs
    refine (canKeepIff (monistTriple W obs G) s).mpr
      ⟨SituatedCanKeep W E obs G, hs, fun r hr => ?_⟩
    have hStep := (gfpFixed (situatedChooseOpMono W E obs G) r).mp hr
    refine ⟨PUnit.unit, fun x hrx => ?_⟩
    have ⟨hGx, ⟨bw⟩, hSucc⟩ := hStep x hrx
    exact ⟨hGx, ⟨bw.target, bw.stepOk⟩,
      fun t ht => (hSucc ⟨t, ht⟩ t (E.iseqv.refl t)).2⟩
  exact ⟨hObsClosed, hEffClosed, hToCanKeep⟩

/-- Boolean equivalence relation on `S`. -/
structure BoolEquiv {S : Type u} (eqB : S → S → Bool) : Prop where
  refl : ∀ x, eqB x x = true
  symm : ∀ x y, eqB x y = true → eqB y x = true
  trans : ∀ x y z, eqB x y = true → eqB y z = true → eqB x z = true

private theorem boolFalseOfNotTrue {b : Bool} (h : b ≠ true) : b = false :=
  match b, h with
  | false, _ => rfl
  | true, h => False.elim (h rfl)

/-- Membership test modulo Boolean relation `eqB`. -/
def boolContains {S : Type u} (eqB : S → S → Bool) (x : S) : List S → Bool
  | [] => false
  | y :: ys =>
    match eqB x y with
    | true => true
    | false => boolContains eqB x ys

theorem boolContainsTrueIff {S : Type u} (eqB : S → S → Bool) (x : S) :
    ∀ xs : List S, boolContains eqB x xs = true ↔ ∃ y, y ∈ xs ∧ eqB x y = true
  | [] =>
    ⟨fun h => Bool.noConfusion h, fun ⟨_, hy, _⟩ => nomatch hy⟩
  | y :: ys =>
    match hxy : eqB x y with
    | true =>
      ⟨fun _ => ⟨y, .head ys, hxy⟩,
       fun _ =>
         Eq.subst
           (motive := fun b => (match b with | true => true | false => boolContains eqB x ys) = true)
           hxy.symm rfl⟩
    | false =>
      ⟨fun hc =>
         have hc' : boolContains eqB x ys = true :=
           Eq.subst
             (motive := fun b => (match b with | true => true | false => boolContains eqB x ys) = true)
             hxy hc
         let ⟨z, hz, hxz⟩ := (boolContainsTrueIff eqB x ys).mp hc'
         ⟨z, .tail y hz, hxz⟩,
       fun ⟨z, hz, hxz⟩ =>
         match hz with
         | .head _ => False.elim (Bool.noConfusion (hxy.symm.trans hxz))
         | .tail _ hz' =>
           Eq.subst
             (motive := fun b => (match b with | true => true | false => boolContains eqB x ys) = true)
             hxy.symm ((boolContainsTrueIff eqB x ys).mpr ⟨z, hz', hxz⟩)⟩

theorem boolContainsFalseIff {S : Type u} (eqB : S → S → Bool) (x : S) (xs : List S) :
    boolContains eqB x xs = false ↔ ∀ y, y ∈ xs → eqB x y = false :=
  ⟨fun hF y hy =>
     boolFalseOfNotTrue fun hT =>
       Bool.noConfusion (hF.symm.trans ((boolContainsTrueIff eqB x xs).mpr ⟨y, hy, hT⟩)),
   fun hAll =>
     boolFalseOfNotTrue fun hT =>
       let ⟨y, hy, hxy⟩ := (boolContainsTrueIff eqB x xs).mp hT
       Bool.noConfusion ((hAll y hy).symm.trans hxy)⟩

/-- Canonical representative lookup inside a finite branch list `dom` modulo `eqB`. -/
def canonRep {S : Type u} (eqB : S → S → Bool) : List S → S → S
  | [], x => x
  | y :: ys, x =>
    match eqB x y with
    | true => y
    | false => canonRep eqB ys x

theorem canonRepSpec {S : Type u} {eqB : S → S → Bool} (hEq : BoolEquiv eqB) :
    ∀ {dom : List S} {x : S}, x ∈ dom →
      canonRep eqB dom x ∈ dom ∧ eqB (canonRep eqB dom x) x = true
  | [], _, hx => nomatch hx
  | y :: ys, x, hx =>
    match hxy : eqB x y with
    | true =>
      have hRep : canonRep eqB (y :: ys) x = y :=
        Eq.subst
          (motive := fun b => (match b with | true => y | false => canonRep eqB ys x) = y)
          hxy.symm rfl
      ⟨hRep.symm ▸ .head ys, hRep.symm ▸ hEq.symm x y hxy⟩
    | false =>
      match hx with
      | .head _ => False.elim (Bool.noConfusion (hxy.symm.trans (hEq.refl x)))
      | .tail _ hx' =>
        have hRep : canonRep eqB (y :: ys) x = canonRep eqB ys x :=
          Eq.subst
            (motive := fun b =>
              (match b with | true => y | false => canonRep eqB ys x) = canonRep eqB ys x)
            hxy.symm rfl
        let ⟨hMem, hRel⟩ := canonRepSpec hEq hx'
        ⟨hRep.symm ▸ .tail y hMem, hRep.symm ▸ hRel⟩

/-- Executable finite-horizon branch deduplication modulo `eqB` (keeps the rightmost
representative of each equivalence class). -/
def canonBranches {S : Type u} (eqB : S → S → Bool) : List S → List S
  | [] => []
  | x :: xs =>
    let rest := canonBranches eqB xs
    match boolContains eqB x rest with
    | true => rest
    | false => x :: rest

/-- Every branch emitted by `canonBranches` came from the input list. -/
theorem canonBranchesSound {S : Type u} (eqB : S → S → Bool) :
    ∀ (xs : List S) {x : S}, x ∈ canonBranches eqB xs → x ∈ xs
  | [], _, hx => nomatch hx
  | y :: ys, x, hx =>
    match hC : boolContains eqB y (canonBranches eqB ys) with
    | true =>
      have hx' : x ∈ canonBranches eqB ys :=
        Eq.subst
          (motive := fun b =>
            x ∈ (match b with | true => canonBranches eqB ys | false => y :: canonBranches eqB ys))
          hC hx
      .tail y (canonBranchesSound eqB ys hx')
    | false =>
      have hx' : x ∈ y :: canonBranches eqB ys :=
        Eq.subst
          (motive := fun b =>
            x ∈ (match b with | true => canonBranches eqB ys | false => y :: canonBranches eqB ys))
          hC hx
      match hx' with
      | .head _ => .head ys
      | .tail _ hx'' => .tail y (canonBranchesSound eqB ys hx'')

/-- Every branch in the input list has an `eqB`-equivalent representative in `canonBranches`. -/
theorem canonBranchesComplete {S : Type u} {eqB : S → S → Bool} (hEq : BoolEquiv eqB) :
    ∀ (xs : List S) {x : S}, x ∈ xs → ∃ y, y ∈ canonBranches eqB xs ∧ eqB x y = true
  | [], _, hx => nomatch hx
  | z :: zs, x, hx =>
    match hC : boolContains eqB z (canonBranches eqB zs) with
    | true =>
      have hOut : canonBranches eqB (z :: zs) = canonBranches eqB zs :=
        Eq.subst
          (motive := fun b =>
            (match b with | true => canonBranches eqB zs | false => z :: canonBranches eqB zs) =
              canonBranches eqB zs)
          hC.symm rfl
      by
        cases hx with
        | head =>
          let ⟨y, hy, hzy⟩ := (boolContainsTrueIff eqB z (canonBranches eqB zs)).mp hC
          exact ⟨y, hOut.symm ▸ hy, hzy⟩
        | tail _ hx' =>
          let ⟨y, hy, hxy⟩ := canonBranchesComplete hEq zs hx'
          exact ⟨y, hOut.symm ▸ hy, hxy⟩
    | false =>
      have hOut : canonBranches eqB (z :: zs) = z :: canonBranches eqB zs :=
        Eq.subst
          (motive := fun b =>
            (match b with | true => canonBranches eqB zs | false => z :: canonBranches eqB zs) =
              z :: canonBranches eqB zs)
          hC.symm rfl
      by
        cases hx with
        | head => exact ⟨z, hOut.symm ▸ .head _, hEq.refl z⟩
        | tail _ hx' =>
          let ⟨y, hy, hxy⟩ := canonBranchesComplete hEq zs hx'
          exact ⟨y, hOut.symm ▸ .tail z hy, hxy⟩

/-- Output branches of `canonBranches` are pairwise non-equivalent under `eqB`. -/
theorem canonBranchesDistinct {S : Type u} (eqB : S → S → Bool) :
    ∀ (xs : List S), List.Pairwise (fun x y => eqB x y = false) (canonBranches eqB xs)
  | [] => .nil
  | z :: zs =>
    have ih := canonBranchesDistinct eqB zs
    match hC : boolContains eqB z (canonBranches eqB zs) with
    | true =>
      Eq.subst
        (motive := fun b =>
          List.Pairwise (fun x y => eqB x y = false)
            (match b with | true => canonBranches eqB zs | false => z :: canonBranches eqB zs))
        hC.symm ih
    | false =>
      have hPw : List.Pairwise (fun x y => eqB x y = false) (z :: canonBranches eqB zs) :=
        .cons ((boolContainsFalseIff eqB z (canonBranches eqB zs)).mp hC) ih
      Eq.subst
        (motive := fun b =>
          List.Pairwise (fun x y => eqB x y = false)
            (match b with | true => canonBranches eqB zs | false => z :: canonBranches eqB zs))
        hC.symm hPw

/-! ## §2. Witness-Carrying Situated Bearers and Bounded Horizon -/

/-- Existential witness-carrying situated bearer: an explicit invariant `inv` holding at `s`,
inside guard `G`, with at least one self-maintaining step inside `inv` from every member. -/
structure BearerWitness {S : Type u} (W : MonistWorld S) (G : S → Prop) (s : S) : Type (u + 1) where
  inv : S → Prop
  holdsNow : inv s
  insideGuard : ∀ x, inv x → G x
  selfMaintained : ∀ x, inv x → ∃ y, W.step x y ∧ inv y

/-- Step-closed witness-carrying bearer: additionally requires every outgoing step from `inv`
to remain inside `inv` (corresponding to universal viability with liveness). -/
structure ClosedBearerWitness {S : Type u} (W : MonistWorld S) (G : S → Prop) (s : S) :
    Type (u + 1) where
  inv : S → Prop
  holdsNow : inv s
  insideGuard : ∀ x, inv x → G x
  stepClosed : ∀ x y, inv x → W.step x y → inv y
  selfMaintained : ∀ x, inv x → ∃ y, W.step x y ∧ inv y

/-- Every `ClosedBearerWitness` forgets cleanly to a `BearerWitness`. -/
def ClosedBearerWitness.toBearer {S : Type u} {W : MonistWorld S} {G : S → Prop} {s : S}
    (B : ClosedBearerWitness W G s) : BearerWitness W G s where
  inv := B.inv
  holdsNow := B.holdsNow
  insideGuard := B.insideGuard
  selfMaintained := B.selfMaintained

/-- **Exact characterization of existential `BearerWitness`:** inhabitation equals the greatest
fixed point of `K ↦ G ∧ Diamond W.step K`. -/
theorem bearerWitnessIffGfpDiamond {S : Type u} (W : MonistWorld S) (G : S → Prop) (s : S) :
    Nonempty (BearerWitness W G s) ↔ Gfp (fun K x => G x ∧ Diamond W.step K x) s := by
  have hMono : MonotoneOp (fun K x => G x ∧ Diamond W.step K x) :=
    fun _ _ hSub _ ⟨hG, hD⟩ => ⟨hG, diamondMono hSub hD⟩
  constructor
  · rintro ⟨B⟩
    exact gfpGreatest (K := B.inv)
      (fun x hx => ⟨B.insideGuard x hx, B.selfMaintained x hx⟩) s B.holdsNow
  · intro hGfp
    refine ⟨{
      inv := Gfp (fun K x => G x ∧ Diamond W.step K x)
      holdsNow := hGfp
      insideGuard := fun x hx => (gfpPostfixed hMono x hx).1
      selfMaintained := fun x hx => (gfpPostfixed hMono x hx).2
    }⟩

/-- **Exact characterization of `ClosedBearerWitness`:** inhabitation equals the universal
viability kernel of `G ∧ (∃ y, W.step · y)`. -/
theorem closedBearerWitnessIffViableLive {S : Type u} (W : MonistWorld S) (G : S → Prop) (s : S) :
    Nonempty (ClosedBearerWitness W G s) ↔
      ViabilityKernel W.toProcess (fun x => G x ∧ ∃ y, W.step x y) s := by
  constructor
  · rintro ⟨B⟩
    exact (kernelIffCert (P := W.toProcess)).mpr
      ⟨B.inv, B.holdsNow,
       ⟨fun x hx => ⟨B.insideGuard x hx, let ⟨y, hS, _⟩ := B.selfMaintained x hx; ⟨y, hS⟩⟩,
        fun x _ y hS hx => B.stepClosed x y hx hS⟩⟩
  · intro hV
    refine ⟨{
      inv := ViabilityKernel W.toProcess (fun x => G x ∧ ∃ y, W.step x y)
      holdsNow := hV
      insideGuard := fun x hx => (hx x (Reach.refl W.toProcess x)).1
      stepClosed := fun x y hx hS =>
        (kernelStepIff (P := W.toProcess)).mp hx |>.2 PUnit.unit y hS
      selfMaintained := fun x hx =>
        let ⟨y, hS⟩ := (hx x (Reach.refl W.toProcess x)).2
        ⟨y, hS, (kernelStepIff (P := W.toProcess)).mp hx |>.2 PUnit.unit y hS⟩
    }⟩

/-- On any serial monist world, `ClosedBearerWitness` inhabitation recovers `ViabilityKernel`
exactly. -/
theorem closedBearerWitnessIffViableOfSerial {S : Type u} (W : MonistWorld S) (G : S → Prop)
    (hSer : SerialWorld W) (s : S) :
    Nonempty (ClosedBearerWitness W G s) ↔ ViabilityKernel W.toProcess G s :=
  (closedBearerWitnessIffViableLive W G s).trans
    ⟨ViabilityKernel.mono fun _ h => h.1,
     ViabilityKernel.mono fun x hG => ⟨hG, hSer x⟩⟩

/-- On any deterministic and serial monist world, existential `BearerWitness` inhabitation
recovers the universal `ViabilityKernel` exactly (since every step coincides with the witnessed
branch). -/
theorem bearerWitnessIffViableOfDetSerial {S : Type u} (W : MonistWorld S) (G : S → Prop)
    (hDet : DeterministicWorld W) (hSer : SerialWorld W) (s : S) :
    Nonempty (BearerWitness W G s) ↔ ViabilityKernel W.toProcess G s := by
  constructor
  · rintro ⟨B⟩
    exact (closedBearerWitnessIffViableOfSerial W G hSer s).mp ⟨{
      inv := B.inv
      holdsNow := B.holdsNow
      insideGuard := B.insideGuard
      stepClosed := fun x y hx hS =>
        let ⟨y', hS', hy'⟩ := B.selfMaintained x hx
        Eq.subst (motive := B.inv) (hDet x y' y hS' hS) hy'
      selfMaintained := B.selfMaintained
    }⟩
  · intro hV
    let ⟨C⟩ := (closedBearerWitnessIffViableOfSerial W G hSer s).mpr hV
    exact ⟨C.toBearer⟩

/-- Sharpness witness (branching): without `stepClosed` or determinism, a `BearerWitness` can
exist even though `ViabilityKernel` fails via an unchosen bad branch. -/
theorem bearerWitnessNotImpliesViableBranching :
    let W : MonistWorld Bool := ⟨fun s t => s = true ∧ (t = true ∨ t = false)⟩
    let G : Bool → Prop := fun b => b = true
    Nonempty (BearerWitness W G true) ∧ ¬ ViabilityKernel W.toProcess G true := by
  intro W G
  refine ⟨⟨{
    inv := fun b => b = true
    holdsNow := rfl
    insideGuard := fun _ h => h
    selfMaintained := fun x hx => ⟨true, ⟨hx, Or.inl rfl⟩, rfl⟩
  }⟩, fun hV => Bool.noConfusion (hV false (Reach.ofStep (a := PUnit.unit) ⟨rfl, Or.inr rfl⟩))⟩

/-- Sharpness witness (deadlock): without seriality, `ViabilityKernel` holds vacuously at a
deadlocked state where no `BearerWitness` exists. -/
theorem viableNotImpliesBearerWitnessDeadlock :
    let W : MonistWorld Unit := ⟨fun _ _ => False⟩
    ViabilityKernel W.toProcess (fun _ => True) () ∧
      ¬ Nonempty (BearerWitness W (fun _ => True) ()) := by
  intro W
  refine ⟨fun _ _ => trivial, fun ⟨B⟩ => ?_⟩
  let ⟨_, hStep, _⟩ := B.selfMaintained () B.holdsNow
  exact hStep

/-- Bounded `k`-step existential survival inside guard `G`. -/
def SurvivesSteps {S : Type u} (W : MonistWorld S) (G : S → Prop) : Nat → S → Prop
  | 0, s => G s
  | k + 1, s => G s ∧ ∃ y, W.step s y ∧ SurvivesSteps W G k y

/-- Every `BearerWitness` guarantees `SurvivesSteps` for every finite horizon `k : Nat`. -/
theorem bearerWitnessImpliesSurvivesSteps {S : Type u} {W : MonistWorld S} {G : S → Prop}
    {s : S} (B : BearerWitness W G s) : ∀ k : Nat, SurvivesSteps W G k s := by
  have go : ∀ (k : Nat) (x : S), B.inv x → SurvivesSteps W G k x := fun k => by
    induction k with
    | zero => exact fun x hx => B.insideGuard x hx
    | succ k ih =>
      intro x hx
      let ⟨y, hS, hy⟩ := B.selfMaintained x hx
      exact ⟨B.insideGuard x hx, y, hS, ih y hy⟩
  exact fun k => go k s B.holdsNow

/-- Rooted decaying world on `Option Nat`: `none` jumps to any finite height `some m`, each
`some (m + 1)` decays to `some m`, and `some 0` deadlocks. -/
def decayingWorld : MonistWorld (Option Nat) where
  step s t :=
    match s, t with
    | none, some _ => True
    | some (m + 1), some n => n = m
    | some (_ + 1), none => False
    | some 0, _ => False
    | none, none => False

private theorem noBearerAtFiniteHeight {G : Option Nat → Prop} :
    ∀ (m : Nat), ¬ Nonempty (BearerWitness decayingWorld G (some m))
  | 0, ⟨B⟩ =>
    let ⟨_, hS, _⟩ := B.selfMaintained (some 0) B.holdsNow
    hS
  | m + 1, ⟨B⟩ =>
    let ⟨y, hS, hy⟩ := B.selfMaintained (some (m + 1)) B.holdsNow
    match y, hS with
    | some _, hEq =>
      have hn : B.inv (some m) := Eq.subst (motive := fun k => B.inv (some k)) hEq hy
      noBearerAtFiniteHeight m ⟨{
        inv := B.inv
        holdsNow := hn
        insideGuard := B.insideGuard
        selfMaintained := B.selfMaintained
      }⟩
    | none, hF => hF

private theorem survivesAtFiniteHeight :
    ∀ (m : Nat), SurvivesSteps decayingWorld (fun _ => True) m (some m)
  | 0 => trivial
  | m + 1 => ⟨trivial, some m, rfl, survivesAtFiniteHeight m⟩

/-- **`boundedSurvivalNotImpliesBearerWitness`:** at the single state `none` in `decayingWorld`,
survival holds for every finite horizon `k : Nat`, yet no `BearerWitness` exists. -/
theorem boundedSurvivalNotImpliesBearerWitness :
    (∀ k : Nat, SurvivesSteps decayingWorld (fun _ => True) k none) ∧
    ¬ Nonempty (BearerWitness decayingWorld (fun _ => True) none) := by
  refine ⟨fun k => ?_, fun ⟨B⟩ => ?_⟩
  · cases k with
    | zero => trivial
    | succ k => exact ⟨trivial, some k, trivial, survivesAtFiniteHeight k⟩
  · let ⟨y, hS, hy⟩ := B.selfMaintained none B.holdsNow
    match y, hS with
    | some m, _ =>
      exact noBearerAtFiniteHeight m ⟨{
        inv := B.inv
        holdsNow := hy
        insideGuard := B.insideGuard
        selfMaintained := B.selfMaintained
      }⟩
    | none, hF => exact hF

/-! ## §3. Open-Carrier Expansions, Unbounded Actions, and Diagonal Code Limits -/

/-- Step-faithful injective expansion between monist worlds, wrapping
`OpenCarrierDynamics.CarrierExpansion`. -/
structure MonistExpansion {S₁ : Type u} {S₂ : Type v}
    (W₁ : MonistWorld S₁) (W₂ : MonistWorld S₂) where
  exp : CarrierExpansion W₁.toProcess W₂.toProcess

/-- Existential bearer witnesses transport forward along any `MonistExpansion` with `GuardPush`
(the old self-maintaining branch persists even without `NoEscape`). -/
def transportBearerWitnessOfGuardPush {S₁ : Type u} {W₁ : MonistWorld S₁}
    {G₁ : S₁ → Prop} {s : S₁} (B : BearerWitness W₁ G₁ s)
    {S₂ : Type v} {W₂ : MonistWorld S₂} (e : MonistExpansion W₁ W₂)
    {G₂ : S₂ → Prop} (hPush : GuardPush e.exp.emb G₁ G₂) :
    BearerWitness W₂ G₂ (e.exp.emb s) where
  inv t₂ := ∃ x, t₂ = e.exp.emb x ∧ B.inv x
  holdsNow := ⟨s, rfl, B.holdsNow⟩
  insideGuard _ := fun ⟨x, hEq, hx⟩ =>
    Eq.subst (motive := G₂) hEq.symm (hPush x (B.insideGuard x hx))
  selfMaintained _ := fun ⟨x, hEq, hx⟩ =>
    let ⟨y, hS₁, hy⟩ := B.selfMaintained x hx
    let hS₂ : W₂.step (e.exp.emb x) (e.exp.emb y) := e.exp.stepPres x PUnit.unit y hS₁
    ⟨e.exp.emb y, Eq.subst (motive := fun u => W₂.step u (e.exp.emb y)) hEq.symm hS₂,
     y, rfl, hy⟩

/-- Universal transport of existential `BearerWitness` across all unknown future expansions
satisfying `NoEscape` and `GuardPush`. (Note: `transportBearerWitnessOfGuardPush` shows that
existential transport needs only `GuardPush`; `NoEscape` is strictly needed for
`closedBearerTransportsUnderNoEscape`.) -/
theorem bearerTransportsUnderNoEscape {S₁ : Type u} {W₁ : MonistWorld S₁}
    {G₁ : S₁ → Prop} {s : S₁} (B : BearerWitness W₁ G₁ s) :
    ∀ {S₂ : Type v} (W₂ : MonistWorld S₂) (e : MonistExpansion W₁ W₂) {G₂ : S₂ → Prop},
      NoEscape e.exp → GuardPush e.exp.emb G₁ G₂ →
      Nonempty (BearerWitness W₂ G₂ (e.exp.emb s)) :=
  fun {_} _ e {_} _ hPush => ⟨transportBearerWitnessOfGuardPush B e hPush⟩

/-- Clean universal transport of `ClosedBearerWitness` across ALL unknown future expansions
satisfying `NoEscape` and `GuardPush`. -/
theorem closedBearerTransportsUnderNoEscape {S₁ : Type u} {W₁ : MonistWorld S₁}
    {G₁ : S₁ → Prop} {s : S₁} (B : ClosedBearerWitness W₁ G₁ s) :
    ∀ {S₂ : Type v} (W₂ : MonistWorld S₂) (e : MonistExpansion W₁ W₂) {G₂ : S₂ → Prop},
      NoEscape e.exp → GuardPush e.exp.emb G₁ G₂ →
      Nonempty (ClosedBearerWitness W₂ G₂ (e.exp.emb s)) := by
  intro S₂ W₂ e G₂ hNoEsc hPush
  refine ⟨{
    inv := fun t₂ => ∃ x, t₂ = e.exp.emb x ∧ B.inv x
    holdsNow := ⟨s, rfl, B.holdsNow⟩
    insideGuard := fun _ ⟨x, hEq, hx⟩ =>
      Eq.subst (motive := G₂) hEq.symm (hPush x (B.insideGuard x hx))
    stepClosed := fun _ t₂ ⟨x, hEq, hx⟩ hS₂ => by
      have hImg : W₂.step (e.exp.emb x) t₂ :=
        Eq.subst (motive := fun u => W₂.step u t₂) hEq hS₂
      obtain ⟨y, hS₁, hEqY⟩ := stepLiftOfNoEscape hNoEsc x PUnit.unit t₂ hImg
      exact ⟨y, hEqY.symm, B.stepClosed x y hx hS₁⟩
    selfMaintained := fun _ ⟨x, hEq, hx⟩ =>
      let ⟨y, hS₁, hy⟩ := B.selfMaintained x hx
      ⟨e.exp.emb y,
       Eq.subst (motive := fun u => W₂.step u (e.exp.emb y)) hEq.symm
         (e.exp.stepPres x PUnit.unit y hS₁),
       y, rfl, hy⟩
  }⟩

/-- **Sharpness witness (`unforeseenExpansionBreaksClosedBearer`):**
dropping `NoEscape` allows adding one unforeseen state `none` with one leaky transition
`some () → none` to destroy an existing `ClosedBearerWitness`, reusing
`OpenCarrierDynamics.nonConservativeExtensionBreaksOldViability`. -/
theorem unforeseenExpansionBreaksClosedBearer :
    let W₁ : MonistWorld Unit := ⟨fun _ _ => True⟩
    let W₂ : MonistWorld (Option Unit) := ⟨fun s t => leakyExtProc.step s PUnit.unit t⟩
    let e : MonistExpansion W₁ W₂ := ⟨leakyExtExp⟩
    (∀ s, leakyExtGuard (e.exp.emb s) ↔ oldLoopGuard s) ∧
    Nonempty (ClosedBearerWitness W₁ oldLoopGuard ()) ∧
    ¬ NoEscape e.exp ∧
    ¬ Nonempty (ClosedBearerWitness W₂ leakyExtGuard (e.exp.emb ())) := by
  intro W₁ W₂ e
  have hBase := nonConservativeExtensionBreaksOldViability
  have hOldClosed : Nonempty (ClosedBearerWitness W₁ oldLoopGuard ()) :=
    (closedBearerWitnessIffViableOfSerial W₁ oldLoopGuard (fun _ => ⟨(), trivial⟩) ()).mpr
      hBase.2.2.2.1
  have hNoNew : ¬ Nonempty (ClosedBearerWitness W₂ leakyExtGuard (e.exp.emb ())) := by
    intro hC
    have hVLive := (closedBearerWitnessIffViableLive W₂ leakyExtGuard (e.exp.emb ())).mp hC
    exact hBase.2.2.2.2.2.2.1 (ViabilityKernel.mono (fun _ h => h.1) hVLive)
  exact ⟨hBase.1, hOldClosed, hBase.2.2.2.2.2.1, hNoNew⟩

/-- Tiny fixed monist rewrite rule on `List Bool`: flip any single bit in place.
No finite action alphabet is introduced. -/
inductive FlipOne : List Bool → List Bool → Prop where
  | here (b : Bool) (bs : List Bool) : FlipOne (b :: bs) ((!b) :: bs)
  | there (b : Bool) {bs cs : List Bool} : FlipOne bs cs → FlipOne (b :: bs) (b :: cs)

/-- Monist world on `List Bool` governed by `FlipOne`. -/
def flipOneWorld : MonistWorld (List Bool) where
  step := FlipOne

/-- Enumerate all single-bit flips of a Boolean list. -/
def allFlips : List Bool → List (List Bool)
  | [] => []
  | b :: bs => ((!b) :: bs) :: (allFlips bs).map (List.cons b)

private theorem lengthMapCons (b : Bool) :
    ∀ (xs : List (List Bool)), (xs.map (List.cons b)).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (lengthMapCons b xs)

theorem allFlipsLength : ∀ (s : List Bool), (allFlips s).length = s.length
  | [] => rfl
  | b :: bs =>
    congrArg Nat.succ ((lengthMapCons b (allFlips bs)).trans (allFlipsLength bs))

private theorem memMapCons (b : Bool) {t : List Bool} :
    ∀ {xs : List (List Bool)}, t ∈ xs.map (List.cons b) → ∃ cs, cs ∈ xs ∧ t = b :: cs
  | [], h => nomatch h
  | c :: cs, h => by
    cases h with
    | head => exact ⟨c, .head cs, rfl⟩
    | tail _ h' =>
      let ⟨d, hd, hEq⟩ := memMapCons b h'
      exact ⟨d, .tail c hd, hEq⟩

theorem allFlipsSound : ∀ (s t : List Bool), t ∈ allFlips s → flipOneWorld.step s t
  | [], _, h => nomatch h
  | b :: bs, _, h => by
    cases h with
    | head => exact .here b bs
    | tail _ h' =>
      let ⟨cs, hcs, hEq⟩ := memMapCons b h'
      exact hEq.symm ▸ .there b (allFlipsSound bs cs hcs)

private theorem boolNeNot : ∀ b : Bool, b ≠ !b
  | true => fun h => Bool.noConfusion h
  | false => fun h => Bool.noConfusion h

private theorem pairwiseMapCons (b : Bool) :
    ∀ {xs : List (List Bool)},
      List.Pairwise (fun x y => x ≠ y) xs →
      List.Pairwise (fun x y => x ≠ y) (xs.map (List.cons b))
  | [], .nil => .nil
  | _ :: _, .cons hHead hTail =>
    .cons
      (fun _ hy hEq =>
        let ⟨d, hd, hdy⟩ := memMapCons b hy
        hHead d hd (List.cons.inj (hdy ▸ hEq)).2)
      (pairwiseMapCons b hTail)

theorem allFlipsDistinct :
    ∀ (s : List Bool), List.Pairwise (fun x y => x ≠ y) (allFlips s)
  | [] => .nil
  | b :: bs =>
    .cons
      (fun _ hy hEq =>
        let ⟨_, _, hdy⟩ := memMapCons b hy
        boolNeNot b (List.cons.inj (hdy ▸ hEq)).1.symm)
      (pairwiseMapCons b (allFlipsDistinct bs))

/-- Build a length-`n` list of `false` bits. -/
def falseList : Nat → List Bool
  | 0 => []
  | n + 1 => false :: falseList n

theorem falseListLength : ∀ n : Nat, (falseList n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (falseListLength n)

/-- **`unboundedCompositionalActions`:** under the fixed 2-rule monist transition `FlipOne` on
`List Bool` (no finite action menu), for every `n : Nat` there exists a composite state with `n`
pairwise-distinct next states. -/
theorem unboundedCompositionalActions (n : Nat) :
    ∃ (s : List Bool) (succs : List (List Bool)),
      succs.length = n ∧
      (∀ t, t ∈ succs → flipOneWorld.step s t) ∧
      List.Pairwise (fun x y => x ≠ y) succs :=
  ⟨falseList n, allFlips (falseList n),
   (allFlipsLength (falseList n)).trans (falseListLength n),
   allFlipsSound (falseList n),
   allFlipsDistinct (falseList n)⟩

/-- **`noFiniteCodeSpaceEnumeratesAllBearerClasses`:** reusing `Openness.gapUnsaid` and
`Openness.flipMoves`, no code-indexed Boolean family `ψ : Code → Code → Bool` internally says
its own diagonal predicate class `fun x => !(ψ x x)`. -/
theorem noFiniteCodeSpaceEnumeratesAllBearerClasses {Code : Type u}
    (ψ : Code → Code → Bool) :
    ¬ Says (@Eq Bool) ψ (gap (fun b => !b) ψ) ∧
    ¬ ∃ a : Code, ∀ x : Code, (ψ a x = true) ↔ ((!ψ x x) = true) := by
  refine ⟨gapUnsaid flipMoves ψ, ?_⟩
  rintro ⟨a, ha⟩
  have hSelf := ha a
  cases h : ψ a a with
  | false =>
    have hT : ψ a a = true := hSelf.mpr (congrArg (fun b => !b) h)
    exact Bool.noConfusion (h.symm.trans hT)
  | true =>
    have hF : (!ψ a a) = true := hSelf.mp h
    exact Bool.noConfusion ((congrArg (fun b => !b) h).symm.trans hF)

/-! ## §4. Computational Necessity of External Witness Ports (`验 ⊭` and `独 ⊭`) -/

/-- Monist world induced by a finite-control counter machine `M` over `N`. -/
def cmMonistWorld {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) : MonistWorld (Config PC Reg A) where
  step c c' := cmStep N M c = some c'

theorem cmMonistWorldDet {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) : DeterministicWorld (cmMonistWorld N M) :=
  fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)

/-- **`bearerWitnessIffNeverHalts`:** on any counter machine `M`, inhabiting a `BearerWitness`
for the non-halting guard is equivalent to `CounterMachine.NeverHalts`. -/
theorem bearerWitnessIffNeverHalts {PC Reg A : Type u} (N : InitialUnfolding A)
    (M : FinCounterMachine PC Reg) (c : Config PC Reg A) :
    Nonempty (BearerWitness (cmMonistWorld N M) (fun x => ¬ isHalted M x) c) ↔
      NeverHalts N M c := by
  let F : (Config PC Reg A → Prop) → (Config PC Reg A → Prop) :=
    fun X u => ¬ isHalted M u ∧ Box (stepRel (cmProcess N M)) X u
  have hMono : MonotoneOp F :=
    fun _ _ hSub _ ⟨hNH, hBox⟩ => ⟨hNH, boxMono hSub hBox⟩
  constructor
  · rintro ⟨B⟩
    refine gfpGreatest (K := B.inv) (fun u hu => ?_) c B.holdsNow
    refine ⟨B.insideGuard u hu, fun y ⟨_, hStep⟩ => ?_⟩
    let ⟨y', hStep', hy'⟩ := B.selfMaintained u hu
    have hEq : y' = y := cmMonistWorldDet N M u y' y hStep' hStep
    exact Eq.subst (motive := B.inv) hEq hy'
  · intro hNever
    refine ⟨{
      inv := NeverHalts N M
      holdsNow := hNever
      insideGuard := fun u hu => (gfpPostfixed hMono u hu).1
      selfMaintained := fun u hu => by
        have ⟨hNotHalt, hBox⟩ := gfpPostfixed hMono u hu
        match hStep : cmStep N M u with
        | none => exact False.elim (hNotHalt ((isHaltedIffCmStepNone N M u).mpr hStep))
        | some y => exact ⟨y, hStep, hBox y ⟨PUnit.unit, hStep⟩⟩
    }⟩

/-- **`noInternalBearerDeciderOnDiagFamily`:** under the exact same conditional `DiagFamily`
premise as `CounterMachine.noInternalDiagonalHaltingDecider` (requiring `hasDiagFlip`; no
unconditional Turing completeness is claimed), no machine `D` in `F` halts with
`outReg = N.zero ↔ Nonempty (BearerWitness ...)` on every `P ∈ Prog`. -/
theorem noInternalBearerDeciderOnDiagFamily {Reg A : Type u} (N : InitialUnfolding A)
    {Prog : Type w} (F : DiagFamily N Prog) :
    ¬ ∃ D : Prog,
        ∀ P : Prog,
          ∃ (final : Config (F.pcOf D) Reg A) (t : A),
            runStepsN N (F.machOf D) t ((F.machOf D).entry, F.initRegs (F.enc P)) = final ∧
            isHalted (F.machOf D) final ∧
            (final.2 F.outReg = N.zero ↔
              Nonempty (BearerWitness (cmMonistWorld N (F.machOf P))
                (fun c => ¬ isHalted (F.machOf P) c)
                ((F.machOf P).entry, F.initRegs (F.enc P)))) := by
  rintro ⟨D, hDec⟩
  obtain ⟨D', hD'⟩ := F.hasDiagFlip D
  obtain ⟨final, t, hRun, hHalt, hSpec⟩ := hDec D'
  have hFlip :=
    diagFlipHaltsIffOutputZero N (F.machOf D) F.outReg
      ((F.machOf D).entry, F.initRegs (F.enc D')) final t hRun hHalt
  have hBearerIff :=
    bearerWitnessIffNeverHalts N (F.machOf D')
      ((F.machOf D').entry, F.initRegs (F.enc D'))
  have hNotIff :=
    cmNotHaltsIffNeverHalts N (F.machOf D')
      ((F.machOf D').entry, F.initRegs (F.enc D'))
  have hContra :
      Halts N (F.machOf D') ((F.machOf D').entry, F.initRegs (F.enc D')) ↔
        ¬ Halts N (F.machOf D') ((F.machOf D').entry, F.initRegs (F.enc D')) :=
    (hD' (F.enc D')).trans (hFlip.trans (hSpec.trans (hBearerIff.trans hNotIff.symm)))
  have hNot : ¬ Halts N (F.machOf D') ((F.machOf D').entry, F.initRegs (F.enc D')) :=
    fun h => hContra.mp h h
  exact hNot (hContra.mpr hNot)

/-- **`monistPrefixSplitBlindsSoundAlarm` (`验 ⊭`):** direct specialization of
`FiniteLog.splitPassesBad` to trajectories whose safety predicate is bearer-witness survival. -/
theorem monistPrefixSplitBlindsSoundAlarm {Tr : Type u} {Q : Type v} {S : Type w}
    (W : MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : Nat → Tr → Q) (D : Tr → Prop) (T : Nat)
    (hSplit : PrefixSplit prefixOf D (fun tr => Nonempty (BearerWitness W G (init tr))) T)
    (alarm : Q → Bool)
    (hSound : SoundAlarm prefixOf D (fun tr => Nonempty (BearerWitness W G (init tr))) T alarm) :
    ∃ b, D b ∧ ¬ Nonempty (BearerWitness W G (init b)) ∧ alarm (prefixOf T b) = false :=
  splitPassesBad hSplit alarm hSound

/-- **`witnessPortRestoresBearerCert`:** adjoining a separating external Boolean witness port
`port : Tr → Bool` to any prefix summary restores exact certification, eliminates the prefix
split, and yields a sound alarm that fires `true` on the unsafe trajectory of any split pair. -/
theorem witnessPortRestoresBearerCert {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
    (port : Tr → Bool)
    (hPort : ∀ x, D x → (port x = true ↔ Safe x))
    {sGood sBad : Tr} (hGoodD : D sGood) (hBadD : D sBad)
    (hSafeGood : Safe sGood) (hBadUnsafe : ¬ Safe sBad) :
    let augPrefix : Nat → Tr → Q × Bool := fun t x => (prefixOf t x, port x)
    let portAlarm : Q × Bool → Bool := fun p => !p.2
    ExactPrefixCert augPrefix D Safe T ∧
    ¬ PrefixSplit augPrefix D Safe T ∧
    augPrefix T sGood ≠ augPrefix T sBad ∧
    SoundAlarm augPrefix D Safe T portAlarm ∧
    portAlarm (augPrefix T sBad) = true := by
  intro augPrefix portAlarm
  have hCert : ExactPrefixCert augPrefix D Safe T :=
    ⟨fun p => p.2 = true, fun x hx => (hPort x hx).symm⟩
  have hNoSplit : ¬ PrefixSplit augPrefix D Safe T :=
    fun hSp => splitRefutesExactCert hSp hCert
  have hPortGood : port sGood = true := (hPort sGood hGoodD).mpr hSafeGood
  have hPortBad : port sBad = false :=
    boolFalseOfNotTrue fun hT => hBadUnsafe ((hPort sBad hBadD).mp hT)
  have hNe : augPrefix T sGood ≠ augPrefix T sBad :=
    fun hEq => Bool.noConfusion (hPortGood.symm.trans ((congrArg Prod.snd hEq).trans hPortBad))
  have hSound : SoundAlarm augPrefix D Safe T portAlarm :=
    fun x hx hS =>
      congrArg (fun b => !b) ((hPort x hx).mpr hS)
  have hFires : portAlarm (augPrefix T sBad) = true :=
    congrArg (fun b => !b) hPortBad
  exact ⟨hCert, hNoSplit, hNe, hSound, hFires⟩

/-- Concrete countdown prefix split connecting `CounterMachine.countdownPrefixSplit` to
`BearerWitness` blindness (no `funext`). -/
theorem countdownMonistPrefixSplit {A : Type} (N : InitialUnfolding A) (T : A) :
    let c₀ : Config CountdownPC Reg2 A := (.countdown, mkReg2 T N.zero)
    (∀ k : A, N.le k T →
      obsCfg (runStepsN N countdownHaltMachine k c₀) =
        obsCfg (runStepsN N countdownLoopMachine k c₀)) ∧
    Nonempty (BearerWitness (cmMonistWorld N countdownLoopMachine)
      (fun x => ¬ isHalted countdownLoopMachine x) c₀) ∧
    ¬ Nonempty (BearerWitness (cmMonistWorld N countdownHaltMachine)
      (fun x => ¬ isHalted countdownHaltMachine x) c₀) := by
  intro c₀
  let ⟨hAgree, hHalts, hNever⟩ := countdownPrefixSplit N T
  refine ⟨hAgree, (bearerWitnessIffNeverHalts N countdownLoopMachine c₀).mpr hNever, ?_⟩
  intro hB
  have hNeverH := (bearerWitnessIffNeverHalts N countdownHaltMachine c₀).mp hB
  exact (cmNotHaltsIffNeverHalts N countdownHaltMachine c₀).mpr hNeverH hHalts

/-- **`bearerWitnessParasiteSymmetryBoundary` (`独 ⊭`):** any persistence-only law depending
solely on `Nonempty (BearerWitness W G d)` is independent of an evaluative parameter `V` and
cannot entail any target that fails on a rival value `v₀` (via `Boundaries.ParamIndep.cannotEntail`). -/
theorem bearerWitnessParasiteSymmetryBoundary {S : Type u} {V : Type v}
    (W : MonistWorld S) (G : S → Prop) {Target : V → Prop}
    {s : S} (hB : Nonempty (BearerWitness W G s))
    {v : V} {v₀ : V} (hFail : ¬ Target v₀) :
    let law : S → V → Prop := fun d _ => Nonempty (BearerWitness W G d)
    ParamIndep law ∧
    law s v₀ ∧
    ¬ (∀ d v', law d v' → Target v') := by
  intro law
  have hInd : ParamIndep law := paramIndepOfDynamics (fun d => Nonempty (BearerWitness W G d))
  exact ⟨hInd, hB, hInd.cannotEntail (v := v) hB hFail⟩

/-- Monist world induced by `EncounterSediment.parasiteSys` (two symmetric exterior channels). -/
def parasiteMonistWorld : MonistWorld (Bool × Bool × Bool) where
  step := stepRel parasiteSys.toProcess

private theorem parasiteSysSymmetric : parasiteSys.SymmetricExterior :=
  ⟨fun _ e₁ e₂ c₁ c₂ _ =>
    ⟨fun ⟨h1, h2, h3⟩ =>
       ⟨h2, h1, h3.trans (by cases e₁ <;> cases e₂ <;> rfl)⟩,
     fun ⟨h1, h2, h3⟩ =>
       ⟨h2, h1, h3.trans (by cases e₁ <;> cases e₂ <;> rfl)⟩⟩,
   fun _ _ _ _ => Iff.rfl⟩

/-- **`mutualistVsParasiteBearerWitness` (`独 ⊭` concrete twin):** on `parasiteMonistWorld`,
the mutualist-labeled branch `(true, true, false)` and its `swapExt` parasitic twin
`(true, false, true)` both inhabit valid `BearerWitness` under `G _ := True`; `swapExt` is a
step-relation automorphism from `EncounterSediment.externalParasiteIsomorphismWall`, and
persistence-only `BearerWitness` cannot entail preferring `true` (mutualist) over `false`
(parasite). -/
theorem mutualistVsParasiteBearerWitness :
    let sMut : Bool × Bool × Bool := (true, true, false)
    let sPar : Bool × Bool × Bool := swapExt sMut
    let preferMutualist : Bool → Prop := fun v => v = true
    Nonempty (BearerWitness parasiteMonistWorld (fun _ => True) sMut) ∧
    Nonempty (BearerWitness parasiteMonistWorld (fun _ => True) sPar) ∧
    (∀ s t, parasiteMonistWorld.step (swapExt s) (swapExt t) ↔ parasiteMonistWorld.step s t) ∧
    (∀ (Sed : ((Bool × Bool × Bool) → (Bool × Bool × Bool) → Prop) → Prop),
      (∀ (φ : ProcessAuto parasiteSys.toProcess) D,
        Sed (fun s s' => D (φ.fwd s) (φ.fwd s')) ↔ Sed D) →
      (Sed extDist₁ ↔ Sed extDist₂)) ∧
    ParamIndep (fun d (_ : Bool) => Nonempty (BearerWitness parasiteMonistWorld (fun _ => True) d)) ∧
    ¬ (∀ d v, Nonempty (BearerWitness parasiteMonistWorld (fun _ => True) d) →
        preferMutualist v) := by
  intro sMut sPar preferMutualist
  have hStepSelf : ∀ s : Bool × Bool × Bool, s.2.1 ≠ s.2.2 →
      parasiteMonistWorld.step (s.1, s.2.1, s.2.2) (true, s.2.1, s.2.2) :=
    fun s hNe =>
      ⟨(s.2.1, s.2.2),
       ⟨rfl, rfl,
        by cases h1 : s.2.1 <;> cases h2 : s.2.2
           · exact False.elim (hNe (h1.trans h2.symm))
           · rfl
           · rfl
           · exact False.elim (hNe (h1.trans h2.symm))⟩,
       rfl, rfl⟩
  have hMut : Nonempty (BearerWitness parasiteMonistWorld (fun _ => True) sMut) :=
    ⟨{ inv := fun s => s.2.1 ≠ s.2.2
       holdsNow := Bool.noConfusion
       insideGuard := fun _ _ => trivial
       selfMaintained := fun s hs => ⟨(true, s.2.1, s.2.2), hStepSelf s hs, hs⟩ }⟩
  have hPar : Nonempty (BearerWitness parasiteMonistWorld (fun _ => True) sPar) :=
    ⟨{ inv := fun s => s.2.1 ≠ s.2.2
       holdsNow := Bool.noConfusion
       insideGuard := fun _ _ => trivial
       selfMaintained := fun s hs => ⟨(true, s.2.1, s.2.2), hStepSelf s hs, hs⟩ }⟩
  have hWall := externalParasiteIsomorphismWall parasiteSys parasiteSysSymmetric false
  have hStepAuto : ∀ s t, parasiteMonistWorld.step (swapExt s) (swapExt t) ↔
      parasiteMonistWorld.step s t := fun s t =>
    ⟨fun ⟨a, hs⟩ => ⟨swapAct a, (hWall.1 s (swapAct a) t).mp hs⟩,
     fun ⟨a, hs⟩ => ⟨swapAct a, (hWall.1 s a t).mpr hs⟩⟩
  have hInd := bearerWitnessParasiteSymmetryBoundary parasiteMonistWorld (fun _ => True)
    hMut (v := true) (v₀ := false) (Target := preferMutualist) Bool.noConfusion
  exact ⟨hMut, hPar, hStepAuto, hWall.2.2.2.2.2.2, hInd.1, hInd.2.2⟩

end Dao.Core.Extensions.SituatedProjection
