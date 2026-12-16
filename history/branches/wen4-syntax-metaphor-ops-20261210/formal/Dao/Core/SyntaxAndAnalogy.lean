import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Observation
import Dao.Core.Openness
import Dao.Core.SituationOperator
import Dao.Core.ScaleUnit
import Dao.Core.SurgicalIntervention
import Dao.Core.CoproductAndCovering

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Syntax Combinators & First-Class Analogy Operator `喻` (`Dao.Core.SyntaxAndAnalogy`)

Rank-0 `Init`-only, strictly `0`-axiom (`[]`) core foundation for:

1. **§1 Syntax Combinators on `I × 临` `FocusStack`:**
   - `FocusFrame`, `FocusStack`, `SyntaxFocusContext`, `FocusVerdict` (`resolved / ambiguous / empty`),
     `resolveQi` (`其`), and `resolveZeroEllipsis` (`∅`).
   - Proves `focusUniqueTopResolves` and fail-closed `focusTiedTopReturnsAmbiguous` (exact ties and
     explicit `tieFlag`s always yield `.ambiguous`, never guessing; maps fail-closed to
     `Openness.TriVerdict.openLocus`).
   - `suoImage` (`所`: existential image `∃ x, f x = y ∧ P x`) and its left-adjoint universal
     property `suoImageUniversal` (`∃_f ⊣ f^*`).
   - `zheSubtype` (`者`: fiber compression `{ x : S // P x }`) and `zheSubtypeClosed` (sub-carrier
     closure under `Observation.Closed`, zero `FiberSplit`, unique projection factorization).
   - `shiCausativeLift` (`使/令`: lifts target channel/mechanism modification into write-isolated
     surgical intervention on `SurgicalIntervention.ModularSystem`) and `causativePreservesNonTarget`.
   - `yiMediatorBind` (`以`: explicit mediator binding restoring
     `CoproductAndCovering.CompCompat.missingMediator` to `CoproductAndCovering.CompCompat.compatible`).
   - `yuHorizonAnchor` (`于`: anchoring operators and claims inside explicit `Observation` / `Horizon`
     boundaries preserves boundary and carrier invariance).

2. **§2 First-Class Analogy / Modeling Operator `喻`:**
   - `AnalogyBridge` (`map`, `preserved`, `dropped`, `ledgerDisjoint`, `mapPreserves`) and
     `AnalogyVerdict` (`transferred / outOfFidelity / unaudited`).
   - `analogyTransfersPreserved` (`@[pillar P1 construction]`): preserved invariants transport safely
     across `B.map` and are disjoint from `dropped`.
   - `analogyOutOfFidelityRefutes` (`@[pillar P1 obstruction]`): concrete finite `Bool` countermodel
     witnessing `喻逾其界` failure on a `dropped` invariant and `FiberSplit` impossibility of any
     target-side representation.
   - `analogyComp` and `analogyCompPreservesIntersection`: sequential composition (`preserved`
     intersects, `dropped` unions, `ledgerDisjoint` preserved).
   - `analogyLabelSwapEquiv`: bijective surface symbol relabeling (`SituationOperator.CarrierBijection`)
     preserves truth and `AnalogyVerdict` identically.

All definitions and theorems are `Init`-only with strictly `#[]` axioms (zero `propext`, zero
`Classical.choice`, zero `Quot.sound`, zero `deriving Repr`, exhaustive matches only).
-/

namespace Dao.Core.SyntaxAndAnalogy

open Dao.Core.Arithmetic
open Dao.Core.Observation
open Dao.Core.Openness
open Dao.Core.SituationOperator
open Dao.Core.ScaleUnit
open Dao.Core.SurgicalIntervention
open Dao.Core.CoproductAndCovering

universe u v w x y z u₁ u₂ v₁ v₂ w₁ w₂

/-! ## §1. Syntax Combinators on `I × 临` FocusStack -/

/-- Entry on an operational focus stack tracking entity identity, domain scope, salience weight,
and an explicit tie indicator (`tieFlag = true` forces fail-closed ambiguity). -/
structure FocusFrame where
  entityId : Nat
  domainId : Nat
  salience : Nat
  tieFlag : Bool
  deriving BEq

/-- Ordered operational focus stack on `I × 临`. -/
abbrev FocusStack := List FocusFrame

/-- State-and-focus pair binding an underlying state carrier `I` with an active domain horizon
and a `FocusStack` inside `临`. -/
structure SyntaxFocusContext (I : Type u) where
  state : I
  activeDomain : Nat
  stack : FocusStack

/-- Bridges a `ScaleUnit.LinSection` into a `SyntaxFocusContext` indexed by the host state `State`
and `lin.activeHorizon`. -/
def linToSyntaxFocusContext {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) (stack : FocusStack) : SyntaxFocusContext State where
  state := lin.hostState
  activeDomain := lin.activeHorizon
  stack := stack

/-- Three-way fail-closed resolution outcome for `其` and zero-ellipsis reference resolution. -/
inductive FocusVerdict where
  | resolved (frame : FocusFrame)
  | ambiguous (candidates : List FocusFrame)
  | empty
  deriving BEq

/-- Fail-closed projection of `FocusVerdict` into `Openness.TriVerdict`: only a unique untied
`.resolved` frame maps to `.allow`; both `.ambiguous` and `.empty` map to `.openLocus`. -/
def focusVerdictToTriVerdict : FocusVerdict → TriVerdict
  | .resolved _ => .allow
  | .ambiguous _ => .openLocus
  | .empty => .openLocus

/-- Bridges `FocusVerdict` into `ScaleUnit.AmbiguityPool` (`resolved [f]` vs `.resolved tied` vs
empty). -/
def focusVerdictToAmbiguityPool : FocusVerdict → AmbiguityPool FocusFrame
  | .resolved f => ambPure f
  | .ambiguous cands => .resolved cands
  | .empty => .resolved []

private theorem natMaxEqLeft {a b : Nat} (hLe : b ≤ a) : natMax a b = a :=
  Nat.le_antisymm (natMaxLe (Nat.le_refl a) hLe) (leNatMaxLeft a b)

private theorem natMaxEqRight {a b : Nat} (hLe : a ≤ b) : natMax a b = b :=
  Nat.le_antisymm (natMaxLe hLe (Nat.le_refl b)) (leNatMaxRight a b)

private theorem natBeqFalseOfNe {a b : Nat} (hNe : a ≠ b) : Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hNe (natBeqTrueIff.mp h))

/-- Maximum salience across a `FocusStack` (`0` when empty). -/
def maxSalience : List FocusFrame → Nat
  | [] => 0
  | f :: fs => natMax f.salience (maxSalience fs)

/-- Retains every frame in `fs` whose `salience` equals `m`. -/
def filterMaxSalience (m : Nat) : List FocusFrame → List FocusFrame
  | [] => []
  | f :: fs =>
    match Nat.beq f.salience m with
    | true => f :: filterMaxSalience m fs
    | false => filterMaxSalience m fs

/-- Retains only frames matching `domId`. -/
def filterDomainFrames (domId : Nat) : List FocusFrame → List FocusFrame
  | [] => []
  | f :: fs =>
    match Nat.beq f.domainId domId with
    | true => f :: filterDomainFrames domId fs
    | false => filterDomainFrames domId fs

/-- Fail-closed adjudication over top-salience candidates:
zero candidates -> `.empty`; unique candidate with `tieFlag = false` -> `.resolved`;
explicit `tieFlag = true` or two-or-more tied candidates -> `.ambiguous`. -/
def adjudicateTopFrames : List FocusFrame → FocusVerdict
  | [] => .empty
  | [f] =>
    match f.tieFlag with
    | true => .ambiguous [f]
    | false => .resolved f
  | f₁ :: f₂ :: rest => .ambiguous (f₁ :: f₂ :: rest)

/-- Core salience-based resolution over a candidate frame list. -/
def resolveFrames (fs : List FocusFrame) : FocusVerdict :=
  adjudicateTopFrames (filterMaxSalience (maxSalience fs) fs)

/-- Explicit anaphora combinator `其` (`resolveQi`) on `FocusStack`, optionally scoped to
`domainFilter`. -/
def resolveQi (stack : FocusStack) (domainFilter : Option Nat) : FocusVerdict :=
  match domainFilter with
  | none => resolveFrames stack
  | some domId => resolveFrames (filterDomainFrames domId stack)

/-- Zero-ellipsis combinator (`resolveZeroEllipsis`) on `FocusStack`: strictly scoped to
`currentDomain`, never leaping to foreign domains and never guessing across ties. -/
def resolveZeroEllipsis (stack : FocusStack) (currentDomain : Nat) : FocusVerdict :=
  resolveFrames (filterDomainFrames currentDomain stack)

private theorem maxSalienceAppend (xs ys : List FocusFrame) :
    maxSalience (xs ++ ys) = natMax (maxSalience xs) (maxSalience ys) := by
  induction xs with
  | nil => exact (natMaxEqRight (Nat.zero_le (maxSalience ys))).symm
  | cons f rest ih =>
    show natMax f.salience (maxSalience (rest ++ ys)) =
      natMax (natMax f.salience (maxSalience rest)) (maxSalience ys)
    exact (congrArg (natMax f.salience) ih).trans (natMaxAssoc f.salience (maxSalience rest) (maxSalience ys)).symm

private theorem maxSalienceLeOfAll :
    ∀ (xs : List FocusFrame) (m : Nat), (∀ g, g ∈ xs → g.salience ≤ m) → maxSalience xs ≤ m
  | [], m, _ => Nat.zero_le m
  | f :: fs, m, hAll =>
    natMaxLe (hAll f (.head fs)) (maxSalienceLeOfAll fs m (fun g hg => hAll g (.tail f hg)))

private theorem leMaxSalienceOfMem :
    ∀ {xs : List FocusFrame} {f : FocusFrame}, f ∈ xs → f.salience ≤ maxSalience xs
  | [], _, hMem => nomatch hMem
  | f :: fs, g, hMem => by
    cases hMem with
    | head => exact leNatMaxLeft f.salience (maxSalience fs)
    | tail _ hTail => exact Nat.le_trans (leMaxSalienceOfMem hTail) (leNatMaxRight f.salience (maxSalience fs))

private theorem filterMaxSalienceStepTrue {m : Nat} (f : FocusFrame) (fs : List FocusFrame)
    (h : Nat.beq f.salience m = true) :
    filterMaxSalience m (f :: fs) = f :: filterMaxSalience m fs := by
  dsimp only [filterMaxSalience]
  cases hB : Nat.beq f.salience m with
  | true => rfl
  | false => exact False.elim (Bool.noConfusion (hB.symm.trans h))

private theorem filterMaxSalienceStepFalse {m : Nat} (f : FocusFrame) (fs : List FocusFrame)
    (h : Nat.beq f.salience m = false) :
    filterMaxSalience m (f :: fs) = filterMaxSalience m fs := by
  dsimp only [filterMaxSalience]
  cases hB : Nat.beq f.salience m with
  | true => exact False.elim (Bool.noConfusion (hB.symm.trans h))
  | false => rfl

private theorem filterDomainFramesStepTrue {domId : Nat} (f : FocusFrame) (fs : List FocusFrame)
    (h : Nat.beq f.domainId domId = true) :
    filterDomainFrames domId (f :: fs) = f :: filterDomainFrames domId fs := by
  dsimp only [filterDomainFrames]
  cases hB : Nat.beq f.domainId domId with
  | true => rfl
  | false => exact False.elim (Bool.noConfusion (hB.symm.trans h))

private theorem filterDomainFramesStepFalse {domId : Nat} (f : FocusFrame) (fs : List FocusFrame)
    (h : Nat.beq f.domainId domId = false) :
    filterDomainFrames domId (f :: fs) = filterDomainFrames domId fs := by
  dsimp only [filterDomainFrames]
  cases hB : Nat.beq f.domainId domId with
  | true => exact False.elim (Bool.noConfusion (hB.symm.trans h))
  | false => rfl

private theorem adjudicateSingletonUntied (f : FocusFrame) (h : f.tieFlag = false) :
    adjudicateTopFrames [f] = .resolved f := by
  dsimp only [adjudicateTopFrames]
  cases hB : f.tieFlag with
  | false => rfl
  | true => exact False.elim (Bool.noConfusion (hB.symm.trans h))

private theorem adjudicateSingletonTied (f : FocusFrame) (h : f.tieFlag = true) :
    adjudicateTopFrames [f] = .ambiguous [f] := by
  dsimp only [adjudicateTopFrames]
  cases hB : f.tieFlag with
  | true => rfl
  | false => exact False.elim (Bool.noConfusion (hB.symm.trans h))

private theorem filterMaxSalienceAppend (m : Nat) :
    ∀ (xs ys : List FocusFrame),
      filterMaxSalience m (xs ++ ys) =
        filterMaxSalience m xs ++ filterMaxSalience m ys
  | [], _ => rfl
  | f :: xs, ys => by
    cases hB : Nat.beq f.salience m with
    | true =>
      exact (filterMaxSalienceStepTrue f (xs ++ ys) hB).trans
        ((congrArg (f :: ·) (filterMaxSalienceAppend m xs ys)).trans
          (congrArg (· ++ filterMaxSalience m ys) (filterMaxSalienceStepTrue f xs hB)).symm)
    | false =>
      exact (filterMaxSalienceStepFalse f (xs ++ ys) hB).trans
        ((filterMaxSalienceAppend m xs ys).trans
          (congrArg (· ++ filterMaxSalience m ys) (filterMaxSalienceStepFalse f xs hB)).symm)

private theorem filterMaxSalienceEmptyOfLt (m : Nat) :
    ∀ (xs : List FocusFrame), (∀ g, g ∈ xs → g.salience < m) → filterMaxSalience m xs = []
  | [], _ => rfl
  | f :: xs, hAll => by
    have hLt : f.salience < m := hAll f (.head xs)
    have hNe : f.salience ≠ m := fun hEq => Nat.lt_irrefl m (hEq ▸ hLt)
    have hBeq : Nat.beq f.salience m = false := natBeqFalseOfNe hNe
    exact (filterMaxSalienceStepFalse f xs hBeq).trans
      (filterMaxSalienceEmptyOfLt m xs (fun g hg => hAll g (.tail f hg)))

private theorem filterDomainFramesEmptyOfNe (domId : Nat) :
    ∀ (xs : List FocusFrame), (∀ g, g ∈ xs → g.domainId ≠ domId) →
      filterDomainFrames domId xs = []
  | [], _ => rfl
  | f :: xs, hAll => by
    have hNe : f.domainId ≠ domId := hAll f (.head xs)
    have hBeq : Nat.beq f.domainId domId = false := natBeqFalseOfNe hNe
    exact (filterDomainFramesStepFalse f xs hBeq).trans
      (filterDomainFramesEmptyOfNe domId xs (fun g hg => hAll g (.tail f hg)))

private theorem resolveFramesUniqueTop (pre post : List FocusFrame) (top : FocusFrame)
    (hUntied : top.tieFlag = false)
    (hPreLt : ∀ g, g ∈ pre → g.salience < top.salience)
    (hPostLt : ∀ g, g ∈ post → g.salience < top.salience) :
    resolveFrames (pre ++ top :: post) = .resolved top := by
  have hPostLe : maxSalience post ≤ top.salience :=
    maxSalienceLeOfAll post top.salience (fun g hg => Nat.le_of_lt (hPostLt g hg))
  have hPreLe : maxSalience pre ≤ top.salience :=
    maxSalienceLeOfAll pre top.salience (fun g hg => Nat.le_of_lt (hPreLt g hg))
  have hTailMax : maxSalience (top :: post) = top.salience :=
    natMaxEqLeft hPostLe
  have hFullMax : maxSalience (pre ++ top :: post) = top.salience :=
    (maxSalienceAppend pre (top :: post)).trans
      ((congrArg (natMax (maxSalience pre)) hTailMax).trans (natMaxEqRight hPreLe))
  have hFiltPre : filterMaxSalience top.salience pre = [] :=
    filterMaxSalienceEmptyOfLt top.salience pre hPreLt
  have hFiltPost : filterMaxSalience top.salience post = [] :=
    filterMaxSalienceEmptyOfLt top.salience post hPostLt
  have hSelfBeq : Nat.beq top.salience top.salience = true :=
    natBeqTrueIff.mpr rfl
  have hFiltTail : filterMaxSalience top.salience (top :: post) = [top] :=
    (filterMaxSalienceStepTrue top post hSelfBeq).trans (congrArg (top :: ·) hFiltPost)
  have hFiltFull : filterMaxSalience (maxSalience (pre ++ top :: post)) (pre ++ top :: post) = [top] :=
    (congrArg (fun m => filterMaxSalience m (pre ++ top :: post)) hFullMax).trans
      ((filterMaxSalienceAppend top.salience pre (top :: post)).trans
        ((congrArg (· ++ filterMaxSalience top.salience (top :: post)) hFiltPre).trans hFiltTail))
  unfold resolveFrames
  exact (congrArg adjudicateTopFrames hFiltFull).trans (adjudicateSingletonUntied top hUntied)

private theorem adjudicateTwoNonEmpty (xs ys : List FocusFrame)
    (hxs : xs ≠ []) (hys : ys ≠ []) :
    adjudicateTopFrames (xs ++ ys) = .ambiguous (xs ++ ys) := by
  cases xs with
  | nil => exact False.elim (hxs rfl)
  | cons x rest =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact False.elim (hys rfl)
      | cons y ys' => rfl
    | cons x₂ xs' => rfl

/-- **Unique Top Focus Resolution (`focusUniqueTopResolves`, `0` axioms):**
Whenever a frame `top` in `pre ++ top :: post` has `top.tieFlag = false` and strictly dominates
every other frame in salience, `resolveQi` (both global `none` and matching `some top.domainId`)
and `resolveZeroEllipsis` (when domain-matched and all other in-domain frames have strictly lower
salience) deterministically resolve to `.resolved top`. -/
theorem focusUniqueTopResolves (pre post : List FocusFrame) (top : FocusFrame)
    (hUntied : top.tieFlag = false)
    (hPreLt : ∀ g, g ∈ pre → g.salience < top.salience)
    (hPostLt : ∀ g, g ∈ post → g.salience < top.salience) :
    resolveQi (pre ++ top :: post) none = .resolved top ∧
    resolveZeroEllipsis (filterDomainFrames top.domainId pre ++ top :: filterDomainFrames top.domainId post) top.domainId = .resolved top := by
  have hGlobal : resolveQi (pre ++ top :: post) none = .resolved top :=
    resolveFramesUniqueTop pre post top hUntied hPreLt hPostLt
  have hDomSelf : Nat.beq top.domainId top.domainId = true := natBeqTrueIff.mpr rfl
  have hFilterSub : ∀ xs : List FocusFrame, ∀ g, g ∈ filterDomainFrames top.domainId xs → g ∈ xs := by
    intro xs g hg
    induction xs with
    | nil => exact nomatch hg
    | cons f fs ih =>
      cases hEq : Nat.beq f.domainId top.domainId with
      | true =>
        have hg' : g ∈ f :: filterDomainFrames top.domainId fs :=
          (filterDomainFramesStepTrue f fs hEq) ▸ hg
        cases hg' with
        | head => exact .head fs
        | tail _ hTail => exact .tail f (ih hTail)
      | false =>
        have hg' : g ∈ filterDomainFrames top.domainId fs :=
          (filterDomainFramesStepFalse f fs hEq) ▸ hg
        exact .tail f (ih hg')
  have hPreFiltLt : ∀ g, g ∈ filterDomainFrames top.domainId pre → g.salience < top.salience :=
    fun g hg => hPreLt g (hFilterSub pre g hg)
  have hPostFiltLt : ∀ g, g ∈ filterDomainFrames top.domainId post → g.salience < top.salience :=
    fun g hg => hPostLt g (hFilterSub post g hg)
  have hFilterIdem : ∀ xs : List FocusFrame,
      filterDomainFrames top.domainId (filterDomainFrames top.domainId xs) =
        filterDomainFrames top.domainId xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons f fs ih =>
      cases hEq : Nat.beq f.domainId top.domainId with
      | false =>
        exact (congrArg (filterDomainFrames top.domainId) (filterDomainFramesStepFalse f fs hEq)).trans
          (ih.trans (filterDomainFramesStepFalse f fs hEq).symm)
      | true =>
        exact (congrArg (filterDomainFrames top.domainId) (filterDomainFramesStepTrue f fs hEq)).trans
          ((filterDomainFramesStepTrue f (filterDomainFrames top.domainId fs) hEq).trans
            ((congrArg (f :: ·) ih).trans (filterDomainFramesStepTrue f fs hEq).symm))
  let preF := filterDomainFrames top.domainId pre
  let postF := filterDomainFrames top.domainId post
  have hApp : ∀ xs ys : List FocusFrame,
      filterDomainFrames top.domainId (xs ++ ys) =
        filterDomainFrames top.domainId xs ++ filterDomainFrames top.domainId ys := by
    intro xs ys
    induction xs with
    | nil => rfl
    | cons f fs ih =>
      cases hEq : Nat.beq f.domainId top.domainId with
      | true =>
        exact (filterDomainFramesStepTrue f (fs ++ ys) hEq).trans
          ((congrArg (f :: ·) ih).trans
            (congrArg (· ++ filterDomainFrames top.domainId ys)
              (filterDomainFramesStepTrue f fs hEq)).symm)
      | false =>
        exact (filterDomainFramesStepFalse f (fs ++ ys) hEq).trans
          (ih.trans
            (congrArg (· ++ filterDomainFrames top.domainId ys)
              (filterDomainFramesStepFalse f fs hEq)).symm)
  have hTail : filterDomainFrames top.domainId (top :: postF) = top :: postF :=
    (filterDomainFramesStepTrue top postF hDomSelf).trans (congrArg (top :: ·) (hFilterIdem post))
  have hDomStep :
      filterDomainFrames top.domainId (preF ++ top :: postF) = preF ++ top :: postF :=
    (hApp preF (top :: postF)).trans
      ((congrArg (· ++ filterDomainFrames top.domainId (top :: postF)) (hFilterIdem pre)).trans
        (congrArg (preF ++ ·) hTail))
  have hZero :
      resolveZeroEllipsis (preF ++ top :: postF) top.domainId = .resolved top := by
    unfold resolveZeroEllipsis
    exact (congrArg resolveFrames hDomStep).trans
      (resolveFramesUniqueTop preF postF top hUntied hPreFiltLt hPostFiltLt)
  exact ⟨hGlobal, hZero⟩

/-- **Fail-Closed Tied Focus Ambiguity (`focusTiedTopReturnsAmbiguous`, `0` axioms):**
1. When two frames `f₁` and `f₂` in `pre ++ f₁ :: mid ++ f₂ :: post` share the maximum salience `m`,
   `resolveQi` returns `.ambiguous cands` (with both `f₁` and `f₂` retained) and NEVER `.resolved _`,
   and maps to `TriVerdict.openLocus`.
2. When a unique top frame explicitly carries `tieFlag = true`, `resolveQi` likewise returns
   `.ambiguous [top]`, never guessing. -/
theorem focusTiedTopReturnsAmbiguous :
    (∀ (pre mid post : List FocusFrame) (f₁ f₂ : FocusFrame) (m : Nat),
      f₁.salience = m → f₂.salience = m →
      (∀ g, g ∈ pre ++ f₁ :: mid ++ f₂ :: post → g.salience ≤ m) →
      ∃ cands : List FocusFrame,
        resolveQi (pre ++ f₁ :: mid ++ f₂ :: post) none = .ambiguous cands ∧
        f₁ ∈ cands ∧ f₂ ∈ cands ∧
        focusVerdictToTriVerdict (resolveQi (pre ++ f₁ :: mid ++ f₂ :: post) none) = .openLocus) ∧
    (∀ (pre post : List FocusFrame) (top : FocusFrame),
      top.tieFlag = true →
      (∀ g, g ∈ pre → g.salience < top.salience) →
      (∀ g, g ∈ post → g.salience < top.salience) →
      resolveQi (pre ++ top :: post) none = .ambiguous [top] ∧
      focusVerdictToTriVerdict (resolveQi (pre ++ top :: post) none) = .openLocus) := by
  constructor
  · intro pre mid post f₁ f₂ m hf₁ hf₂ hMaxBound
    let full := pre ++ f₁ :: mid ++ f₂ :: post
    have hMemIn : ∀ (xs : List FocusFrame) (f : FocusFrame) (ys : List FocusFrame),
        f ∈ xs ++ f :: ys := by
      intro xs f ys
      induction xs with
      | nil => exact .head ys
      | cons x xs' ih => exact .tail x ih
    have hMemAppL : ∀ (xs ys : List FocusFrame) (f : FocusFrame), f ∈ xs → f ∈ xs ++ ys := by
      intro xs ys f hf
      induction xs with
      | nil => exact nomatch hf
      | cons x xs' ih =>
        cases hf with
        | head => exact .head (xs' ++ ys)
        | tail _ ht => exact .tail x (ih ht)
    have hMemAppR : ∀ (xs ys : List FocusFrame) (f : FocusFrame), f ∈ ys → f ∈ xs ++ ys := by
      intro xs ys f hf
      induction xs with
      | nil => exact hf
      | cons x xs' ih => exact .tail x ih
    have hMem₁ : f₁ ∈ full :=
      hMemAppL (pre ++ f₁ :: mid) (f₂ :: post) f₁ (hMemIn pre f₁ mid)
    have hLeMax : m ≤ maxSalience full := hf₁ ▸ leMaxSalienceOfMem hMem₁
    have hMaxLe : maxSalience full ≤ m := maxSalienceLeOfAll full m hMaxBound
    have hMaxEq : maxSalience full = m := Nat.le_antisymm hMaxLe hLeMax
    have hBeq1 : Nat.beq f₁.salience m = true := natBeqTrueIff.mpr hf₁
    have hBeq2 : Nat.beq f₂.salience m = true := natBeqTrueIff.mpr hf₂
    have hLeftSplit :
        filterMaxSalience m (pre ++ f₁ :: mid) =
          filterMaxSalience m pre ++ f₁ :: filterMaxSalience m mid :=
      (filterMaxSalienceAppend m pre (f₁ :: mid)).trans
        (congrArg (filterMaxSalience m pre ++ ·) (filterMaxSalienceStepTrue f₁ mid hBeq1))
    have hRightSplit :
        filterMaxSalience m (f₂ :: post) = f₂ :: filterMaxSalience m post :=
      filterMaxSalienceStepTrue f₂ post hBeq2
    let leftPart := filterMaxSalience m (pre ++ f₁ :: mid)
    let rightPart := filterMaxSalience m (f₂ :: post)
    have hFullEq : full = (pre ++ f₁ :: mid) ++ (f₂ :: post) := rfl
    have hFiltFull : filterMaxSalience (maxSalience full) full = leftPart ++ rightPart :=
      (congrArg (fun k => filterMaxSalience k full) hMaxEq).trans
        ((congrArg (filterMaxSalience m) hFullEq).trans
          (filterMaxSalienceAppend m (pre ++ f₁ :: mid) (f₂ :: post)))
    have hLeftNe : leftPart ≠ [] := by
      intro hEmpty
      have hEq : filterMaxSalience m pre ++ f₁ :: filterMaxSalience m mid = [] :=
        hLeftSplit.symm.trans hEmpty
      cases hPre : filterMaxSalience m pre with
      | nil =>
        have hEq' : f₁ :: filterMaxSalience m mid = [] :=
          (congrArg (· ++ f₁ :: filterMaxSalience m mid) hPre).symm.trans hEq
        cases hEq'
      | cons x xs =>
        have hEq' : x :: (xs ++ f₁ :: filterMaxSalience m mid) = [] :=
          (congrArg (· ++ f₁ :: filterMaxSalience m mid) hPre).symm.trans hEq
        cases hEq'
    have hRightNe : rightPart ≠ [] := by
      intro hEmpty
      have hEq : f₂ :: filterMaxSalience m post = [] :=
        hRightSplit.symm.trans hEmpty
      cases hEq
    have hAdj : adjudicateTopFrames (leftPart ++ rightPart) = .ambiguous (leftPart ++ rightPart) :=
      adjudicateTwoNonEmpty leftPart rightPart hLeftNe hRightNe
    have hRes : resolveQi full none = .ambiguous (leftPart ++ rightPart) := by
      unfold resolveQi resolveFrames
      exact (congrArg adjudicateTopFrames hFiltFull).trans hAdj
    have hf1InLeft : f₁ ∈ leftPart := by
      show f₁ ∈ filterMaxSalience m (pre ++ f₁ :: mid)
      exact hLeftSplit.symm ▸ hMemIn (filterMaxSalience m pre) f₁ (filterMaxSalience m mid)
    have hf2InRight : f₂ ∈ rightPart := by
      show f₂ ∈ filterMaxSalience m (f₂ :: post)
      exact hRightSplit.symm ▸ (.head (filterMaxSalience m post))
    refine ⟨leftPart ++ rightPart, hRes, hMemAppL leftPart rightPart f₁ hf1InLeft,
      hMemAppR leftPart rightPart f₂ hf2InRight, ?_⟩
    exact congrArg focusVerdictToTriVerdict hRes
  · intro pre post top hTied hPreLt hPostLt
    have hPostLe : maxSalience post ≤ top.salience :=
      maxSalienceLeOfAll post top.salience (fun g hg => Nat.le_of_lt (hPostLt g hg))
    have hPreLe : maxSalience pre ≤ top.salience :=
      maxSalienceLeOfAll pre top.salience (fun g hg => Nat.le_of_lt (hPreLt g hg))
    have hTailMax : maxSalience (top :: post) = top.salience := natMaxEqLeft hPostLe
    have hFullMax : maxSalience (pre ++ top :: post) = top.salience :=
      (maxSalienceAppend pre (top :: post)).trans
        ((congrArg (natMax (maxSalience pre)) hTailMax).trans (natMaxEqRight hPreLe))
    have hFiltPre : filterMaxSalience top.salience pre = [] :=
      filterMaxSalienceEmptyOfLt top.salience pre hPreLt
    have hFiltPost : filterMaxSalience top.salience post = [] :=
      filterMaxSalienceEmptyOfLt top.salience post hPostLt
    have hSelfBeq : Nat.beq top.salience top.salience = true := natBeqTrueIff.mpr rfl
    have hFiltTail : filterMaxSalience top.salience (top :: post) = [top] :=
      (filterMaxSalienceStepTrue top post hSelfBeq).trans (congrArg (top :: ·) hFiltPost)
    have hFiltFull : filterMaxSalience (maxSalience (pre ++ top :: post)) (pre ++ top :: post) = [top] :=
      (congrArg (fun m => filterMaxSalience m (pre ++ top :: post)) hFullMax).trans
        ((filterMaxSalienceAppend top.salience pre (top :: post)).trans
          ((congrArg (· ++ filterMaxSalience top.salience (top :: post)) hFiltPre).trans hFiltTail))
    have hRes : resolveQi (pre ++ top :: post) none = .ambiguous [top] := by
      unfold resolveQi resolveFrames
      exact (congrArg adjudicateTopFrames hFiltFull).trans (adjudicateSingletonTied top hTied)
    exact ⟨hRes, congrArg focusVerdictToTriVerdict hRes⟩

/-- Empty focus stacks resolve to `.empty`, and zero-ellipsis never leaks into foreign domains. -/
theorem focusEmptyAndDomainBoundary (stack : FocusStack) (domId : Nat)
    (hForeign : ∀ g, g ∈ stack → g.domainId ≠ domId) :
    resolveQi [] none = .empty ∧
    resolveZeroEllipsis stack domId = .empty := by
  have hFilt : filterDomainFrames domId stack = [] := filterDomainFramesEmptyOfNe domId stack hForeign
  refine ⟨rfl, ?_⟩
  unfold resolveZeroEllipsis
  exact congrArg resolveFrames hFilt

/-! ### 1.2 `所` (`suoImage`), `者` (`zheSubtype`), `使/令` (`shiCausativeLift`), `以` (`yiMediatorBind`), `于` (`yuHorizonAnchor`) -/

/-- `所` (`suoImage`): existential direct image `Im(f)` transpose predicate `∃ x, f x = y ∧ P x`. -/
def suoImage {A : Type u} {B : Type v} (f : A → B) (P : A → Prop) : B → Prop :=
  fun y => ∃ x : A, f x = y ∧ P x

/-- Constructive fiber witness `{ x : A // f x = y ∧ P x }` for `所`. -/
def suoFiber {A : Type u} {B : Type v} (f : A → B) (P : A → Prop) (y : B) : Type u :=
  { x : A // f x = y ∧ P x }

/-- Pullback predicate `f^* Q := fun x => Q (f x)` right adjoint to `suoImage f`. -/
def suoPullback {A : Type u} {B : Type v} (f : A → B) (Q : B → Prop) : A → Prop :=
  fun x => Q (f x)

theorem suoImageOfHolds {A : Type u} {B : Type v} (f : A → B) (P : A → Prop) (x : A)
    (hx : P x) : suoImage f P (f x) :=
  ⟨x, rfl, hx⟩

theorem suoImageMono {A : Type u} {B : Type v} (f : A → B) {P₁ P₂ : A → Prop}
    (hSub : ∀ x, P₁ x → P₂ x) : ∀ y, suoImage f P₁ y → suoImage f P₂ y
  | _, ⟨x, hEq, hx⟩ => ⟨x, hEq, hSub x hx⟩

/-- **Universal Property of `所` (`suoImageUniversal`, `0` axioms):**
`suoImage f` is the exact left adjoint `∃_f ⊣ f^*` to forward pullback `suoPullback f`. -/
theorem suoImageUniversal {A : Type u} {B : Type v}
    (f : A → B) (P : A → Prop) (Q : B → Prop) :
    (∀ y : B, suoImage f P y → Q y) ↔ (∀ x : A, P x → suoPullback f Q x) :=
  ⟨fun h x hx => h (f x) ⟨x, rfl, hx⟩,
   fun h _ ⟨x, hEq, hx⟩ => hEq ▸ h x hx⟩

/-- `者` (`zheSubtype`): fiber compression subtype `{ x : S // P x }`. -/
def zheSubtype {S : Type u} (P : S → Prop) : Type u :=
  { x : S // P x }

/-- Canonical projection from `zheSubtype P` back to ambient carrier `S`. -/
def zheProj {S : Type u} {P : S → Prop} (z : zheSubtype P) : S :=
  z.1

/-- Canonical proof witness carried by `z : zheSubtype P`. -/
def zheProp {S : Type u} {P : S → Prop} (z : zheSubtype P) : P (zheProj z) :=
  z.2

/-- Inclusion / lifting of a map `g : A → S` landing inside `P` into `zheSubtype P`. -/
def zheInclude {A : Type u} {S : Type v} {P : S → Prop}
    (g : A → S) (hg : ∀ a, P (g a)) (a : A) : zheSubtype P :=
  ⟨g a, hg a⟩

/-- **Subtype Closure & Universal Factorization of `者` (`zheSubtypeClosed`, `0` axioms):**
1. Any `Observation.Closed R P` dynamics restricts cleanly onto `zheSubtype P`;
2. `zheProj` never admits a `FiberSplit` on `P`;
3. Any `g : A → S` satisfying `∀ a, P (g a)` factors through `zheProj` uniquely up to `zheProj`
   equality. -/
theorem zheSubtypeClosed {S : Type u} (P : S → Prop) (R : S → S → Prop) :
    (Closed R P → ∀ (z : zheSubtype P) (s' : S), R (zheProj z) s' →
      ∃ z' : zheSubtype P, zheProj z' = s') ∧
    ¬ FiberSplit (zheProj (P := P)) (fun z => P (zheProj z)) ∧
    (∀ {A : Type v} (g : A → S) (hg : ∀ a, P (g a)),
      (∀ a, zheProj (zheInclude g hg a) = g a) ∧
      (∀ (h : A → zheSubtype P), (∀ a, zheProj (h a) = g a) →
        ∀ a, zheProj (h a) = zheProj (zheInclude g hg a))) :=
  ⟨fun hClosed z s' hRel => ⟨⟨s', hClosed (zheProj z) (zheProp z) s' hRel⟩, rfl⟩,
   fun ⟨_, z₂, _, _, hNot⟩ => hNot (zheProp z₂),
   fun _ _ => ⟨fun _ => rfl, fun _ hh a => hh a⟩⟩

/-- `使/令` (`shiCausativeLift`): lifts a target channel override `(target, m')` on a
`SurgicalIntervention.ModularSystem` into a surgical intervention map `S → S`. -/
def shiCausativeLift {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (target : Idx) (m' : Mech) : S → S :=
  fun s => doStep M sys target m' s

/-- Lifts a causative intervention on channel `target` into a gated `PartialOp S S` whose
precondition fiber requires `pre` and goal realization on `target`. -/
def shiCausativePartialOp {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (target : Idx) (m' : Mech)
    (pre : PrecondFiber S) : PartialOp S S where
  pre := pre
  propose s _ := shiCausativeLift M sys target m' s

/-- **Causative Non-Interference (`causativePreservesNonTarget`, `0` axioms):**
Under `ModularWriteIsolated`, `shiCausativeLift` leaves every non-target channel `j`
(`¬ CausalScope target j`) equal to its `passiveStep` readout while achieving any verified
target-channel predicate `goal`. -/
theorem causativePreservesNonTarget {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (hIso : ModularWriteIsolated M sys CausalScope I)
    (target : Idx) (m' : Mech) (hAdm : I target m') :
    (∀ j s, ¬ CausalScope target j →
      M.channel j (shiCausativeLift M sys target m' s) = M.channel j (passiveStep M sys s)) ∧
    (∀ (goal : Val target → Prop),
      (∀ s, goal (M.channel target (doStep M sys target m' s))) →
      ∀ s, goal (M.channel target (shiCausativeLift M sys target m' s))) :=
  ⟨fun j s hNotScope => hIso.2 target m' j s hAdm hNotScope,
   fun _ hGoal s => hGoal s⟩

/-- Mediated effective image for `以` (`yiMediatorBind`): when `c` is `.missingMediator med _`,
transports `im₁` along `med` via `suoImage med im₁`; otherwise keeps `im₁`. -/
def yiEffectiveImage {I : Type u} (im₁ dom₂ : I → Prop) :
    CompCompat I im₁ dom₂ → (I → Prop)
  | .compatible _ => im₁
  | .missingMediator med _ => suoImage med im₁
  | .scaleExceeded _ _ _ => im₁
  | .orthoDisjoint _ => im₁

/-- `以` (`yiMediatorBind`): explicit mediator binding restoring
`CoproductAndCovering.CompCompat.missingMediator` to `CoproductAndCovering.CompCompat.compatible`
over `suoImage med im₁`, while fail-closed preserving `.scaleExceeded` and `.orthoDisjoint`. -/
def yiMediatorBind {I : Type u} {im₁ dom₂ : I → Prop} :
    (c : CompCompat I im₁ dom₂) → CompCompat I (yiEffectiveImage im₁ dom₂ c) dom₂
  | .compatible hSub => .compatible hSub
  | .missingMediator _ hLift =>
    .compatible (fun _ ⟨s, hEq, hs⟩ => hEq ▸ hLift s hs)
  | .scaleExceeded w hIn hOut => .scaleExceeded w hIn hOut
  | .orthoDisjoint hDisj => .orthoDisjoint hDisj

/-- Soundness of `yiMediatorBind`: every `.missingMediator` turns into `.compatible` whose
image is strictly inside `dom₂`, whereas `.scaleExceeded` and `.orthoDisjoint` remain blocked. -/
theorem yiMediatorBindRestoresCompat {I : Type u} {im₁ dom₂ : I → Prop} :
    (∀ (med : I → I) (hLift : ∀ s : I, im₁ s → dom₂ (med s)),
      (∃ hSub : ∀ y : I, suoImage med im₁ y → dom₂ y,
        yiMediatorBind (.missingMediator med hLift) = CompCompat.compatible hSub) ∧
      (∀ s : I, im₁ s → dom₂ (med s))) ∧
    (∀ (w : I) (hIn : im₁ w) (hOut : ¬ dom₂ w),
      yiMediatorBind (.scaleExceeded w hIn hOut) = .scaleExceeded w hIn hOut) ∧
    (∀ (hDisj : ∀ s : I, im₁ s → ¬ dom₂ s),
      yiMediatorBind (.orthoDisjoint hDisj) = .orthoDisjoint hDisj) :=
  ⟨fun med hLift =>
     ⟨⟨fun _ ⟨s, hEq, hs⟩ => hEq ▸ hLift s hs, rfl⟩,
      fun s hs => missingMediatorRestoresComp med hLift s hs⟩,
   fun _ _ _ => rfl,
   fun _ => rfl⟩

/-- `于` (`yuHorizonAnchor`): anchors a `PartialOp I Δ` inside an explicit `horizon : PrecondFiber I`,
tightening its precondition to `horizon.and op.pre`. -/
def yuHorizonAnchor {I : Type u} {Δ : Type v}
    (horizon : PrecondFiber I) (op : PartialOp I Δ) : PartialOp I Δ where
  pre := horizon.and op.pre
  propose s hs := op.propose s hs.2

/-- Anchors a `SituationOperator.SitOp S` inside an explicit `LueGuard S` boundary. -/
def yuAnchorSitOp {S : Type u} (g : LueGuard S) (op : SitOp S) : SitOp S :=
  { op with gammaS2 := g :: op.gammaS2 }

/-- **Horizon Anchor Invariance (`yuHorizonAnchorPreservesInvariance`, `0` axioms):**
1. Anchoring refines `op` (`RefinesOp (yuHorizonAnchor horizon op) op`) and enforces `horizon.holds`;
2. If both `horizon.holds` and `op.pre.holds` are `Observation.Closed R`, the anchored domain
   remains `Observation.Closed R`;
3. `R`-invariant proposals remain `R`-invariant on the anchored domain;
4. Anchoring a `SitOp` at `LueGuard` `g` enforces `g.scope`, `g.guard`, and `op.admits H`. -/
theorem yuHorizonAnchorPreservesInvariance {I : Type u} {Δ : Type v}
    (horizon : PrecondFiber I) (op : PartialOp I Δ) (R : I → I → Prop) :
    RefinesOp (yuHorizonAnchor horizon op) op ∧
    (∀ s : I, (yuHorizonAnchor horizon op).pre.holds s → horizon.holds s) ∧
    (Closed R horizon.holds → Closed R op.pre.holds →
      Closed R (yuHorizonAnchor horizon op).pre.holds) ∧
    ((∀ s s' hs hs', R s s' → op.propose s hs = op.propose s' hs') →
      ∀ s s' hs hs', R s s' →
        (yuHorizonAnchor horizon op).propose s hs =
          (yuHorizonAnchor horizon op).propose s' hs') :=
  ⟨fun _ hs => hs.2,
   fun _ hs => hs.1,
   fun hHor hPre s ⟨hsH, hsP⟩ s' hRel => ⟨hHor s hsH s' hRel, hPre s hsP s' hRel⟩,
   fun hInv s s' hs hs' hRel => hInv s s' hs.2 hs'.2 hRel⟩

theorem yuAnchorSitOpPreservesBoundary {S : Type u}
    (g : LueGuard S) (op : SitOp S) (H : S → Prop) (σ : S) :
    (yuAnchorSitOp g op).admits H σ ↔ g.scope σ ∧ g.guard σ ∧ op.admits H σ := by
  constructor
  · intro ⟨hPhi, hH, hGam⟩
    have hg := hGam g (.head op.gammaS2)
    exact ⟨hg.1, hg.2, hPhi, hH, fun g' hg' => hGam g' (.tail g hg')⟩
  · intro ⟨hScope, hGuard, hPhi, hH, hGam⟩
    refine ⟨hPhi, hH, fun g' hg' => ?_⟩
    cases hg' with
    | head => exact ⟨hScope, hGuard⟩
    | tail _ hTail => exact hGam g' hTail

/-! ## §2. First-Class Analogy / Modeling Operator `喻` -/

/-- **First-Class Analogy / Modeling Operator (`AnalogyBridge`, `喻`):**
Maps source carrier `S` to target carrier `T` with an explicit disjoint invariant ledger
(`preserved`, `dropped`) and proof obligation `mapPreserves` on all `preserved` invariants. -/
structure AnalogyBridge {S : Type u} {T : Type v} {Inv : Type w}
    (holdsSrc : Inv → S → Prop) (holdsTgt : Inv → T → Prop) where
  map : S → T
  preserved : Inv → Prop
  dropped : Inv → Prop
  ledgerDisjoint : ∀ i, ¬ (preserved i ∧ dropped i)
  mapPreserves : ∀ i s, preserved i → holdsSrc i s → holdsTgt i (map s)

/-- Three-way adjudication verdict for invariant transfer across an `AnalogyBridge`. -/
inductive AnalogyVerdict where
  | transferred
  | outOfFidelity
  | unaudited
  deriving BEq, DecidableEq

/-- Maps `AnalogyVerdict` into `Openness.TriVerdict` (`transferred ↦ allow`,
`outOfFidelity ↦ reject`, `unaudited ↦ openLocus`). -/
def analogyVerdictToTriVerdict : AnalogyVerdict → TriVerdict
  | .transferred => .allow
  | .outOfFidelity => .reject
  | .unaudited => .openLocus

/-- Total boolean-ledger adjudication for `AnalogyVerdict` (fail-closed `.outOfFidelity` on any
contradictory `(true, true)` flag pair). -/
def verdictOfFlags (isPreserved isDropped : Bool) : AnalogyVerdict :=
  match isPreserved with
  | true =>
    match isDropped with
    | false => .transferred
    | true => .outOfFidelity
  | false =>
    match isDropped with
    | true => .outOfFidelity
    | false => .unaudited

private def decidableVerdictCore {P D : Prop}
    (dP : Decidable P) (dD : Decidable D) : AnalogyVerdict :=
  match dP with
  | isTrue _ =>
    match dD with
    | isFalse _ => .transferred
    | isTrue _ => .outOfFidelity
  | isFalse _ =>
    match dD with
    | isTrue _ => .outOfFidelity
    | isFalse _ => .unaudited

/-- Constructive decidable adjudication of an invariant `i` under `AnalogyBridge B`. -/
def decidableVerdict {S : Type u} {T : Type v} {Inv : Type w}
    {holdsSrc : Inv → S → Prop} {holdsTgt : Inv → T → Prop}
    (B : AnalogyBridge holdsSrc holdsTgt)
    (decPres : ∀ i, Decidable (B.preserved i))
    (decDrop : ∀ i, Decidable (B.dropped i))
    (i : Inv) : AnalogyVerdict :=
  decidableVerdictCore (decPres i) (decDrop i)

private theorem decidableVerdictIffCongr {P P' D D' : Prop}
    (hP : P ↔ P') (hD : D ↔ D')
    (dP : Decidable P) (dD : Decidable D) (dP' : Decidable P') (dD' : Decidable D') :
    decidableVerdictCore dP dD = decidableVerdictCore dP' dD' := by
  dsimp only [decidableVerdictCore]
  cases dP with
  | isTrue hp =>
    cases dP' with
    | isFalse hnp' => exact False.elim (hnp' (hP.mp hp))
    | isTrue _ =>
      cases dD with
      | isTrue hd =>
        cases dD' with
        | isTrue _ => rfl
        | isFalse hnd' => exact False.elim (hnd' (hD.mp hd))
      | isFalse hnd =>
        cases dD' with
        | isTrue hd' => exact False.elim (hnd (hD.mpr hd'))
        | isFalse _ => rfl
  | isFalse hnp =>
    cases dP' with
    | isTrue hp' => exact False.elim (hnp (hP.mpr hp'))
    | isFalse _ =>
      cases dD with
      | isTrue hd =>
        cases dD' with
        | isTrue _ => rfl
        | isFalse hnd' => exact False.elim (hnd' (hD.mp hd))
      | isFalse hnd =>
        cases dD' with
        | isTrue hd' => exact False.elim (hnd (hD.mpr hd'))
        | isFalse _ => rfl

/-- **Preserved Analogy Transfer (`analogyTransfersPreserved`, P1 construction, `0` axioms):**
Every `preserved` invariant transfers along `B.map`, cannot be `dropped`, and yields `.transferred`
under any decidable ledger adjudication. -/
@[pillar P1 construction]
theorem analogyTransfersPreserved {S : Type u} {T : Type v} {Inv : Type w}
    {holdsSrc : Inv → S → Prop} {holdsTgt : Inv → T → Prop}
    (B : AnalogyBridge holdsSrc holdsTgt) {i : Inv} {s : S}
    (hPres : B.preserved i) (hSrc : holdsSrc i s) :
    holdsTgt i (B.map s) ∧ ¬ B.dropped i ∧
    ∀ (decPres : ∀ j, Decidable (B.preserved j)) (decDrop : ∀ j, Decidable (B.dropped j)),
      decidableVerdict B decPres decDrop i = .transferred := by
  have hNotDrop : ¬ B.dropped i := fun hDrop => B.ledgerDisjoint i ⟨hPres, hDrop⟩
  refine ⟨B.mapPreserves i s hPres hSrc, hNotDrop, fun decPres decDrop => ?_⟩
  unfold decidableVerdict decidableVerdictCore
  cases decPres i with
  | isFalse hnp => exact False.elim (hnp hPres)
  | isTrue _ =>
    cases decDrop i with
    | isTrue hd => exact False.elim (hNotDrop hd)
    | isFalse _ => rfl

private def boolPairSrc : Bool → (Bool × Bool) → Prop
  | false, s => s.1 = true
  | true, s => s.2 = true

private def boolPairTgt : Bool → Bool → Prop
  | false, t => t = true
  | true, t => t = true

private def boolProjBridge : AnalogyBridge boolPairSrc boolPairTgt where
  map s := s.1
  preserved i := i = false
  dropped i := i = true
  ledgerDisjoint i h := match h with
    | ⟨hp, hd⟩ => Bool.noConfusion (hp.symm.trans hd)
  mapPreserves i s hp hs := by
    cases i with
    | true => exact False.elim (Bool.noConfusion hp)
    | false => exact hs

/-- **Out-of-Fidelity Refutation (`analogyOutOfFidelityRefutes`, P1 obstruction, `0` axioms):**
Concrete finite `Bool` countermodel (`喻逾其界`) demonstrating that attempting to transfer a
`dropped` invariant across an `AnalogyBridge` fails:
1. There exists a concrete bridge `B`, dropped invariant `i`, and source state `s` with
   `B.dropped i`, `holdsSrc i s`, yet `¬ holdsTgt i (B.map s)`;
2. `FiberSplit B.map (holdsSrc i)` holds, so NO target predicate `Q : T → Prop` whatsoever can
   equivalently represent `holdsSrc i` across `B.map`;
3. Any decidable ledger adjudicates `i` to `.outOfFidelity` (mapping to `TriVerdict.reject`). -/
@[pillar P1 obstruction]
theorem analogyOutOfFidelityRefutes :
    ∃ (S T Inv : Type) (holdsSrc : Inv → S → Prop) (holdsTgt : Inv → T → Prop)
      (B : AnalogyBridge holdsSrc holdsTgt) (i : Inv) (s : S),
      B.dropped i ∧ ¬ B.preserved i ∧
      holdsSrc i s ∧ ¬ holdsTgt i (B.map s) ∧
      FiberSplit B.map (holdsSrc i) ∧
      (¬ ∃ Q : T → Prop, ∀ x : S, holdsSrc i x ↔ Q (B.map x)) ∧
      verdictOfFlags false true = .outOfFidelity := by
  refine ⟨Bool × Bool, Bool, Bool, boolPairSrc, boolPairTgt, boolProjBridge, true, (false, true),
    rfl, fun h => Bool.noConfusion h, rfl, fun h => Bool.noConfusion h, ?_, ?_, rfl⟩
  · exact ⟨(true, true), (true, false), rfl, rfl, fun h => Bool.noConfusion h⟩
  · intro ⟨Q, hQ⟩
    have h1 : Q true := (hQ (true, true)).mp rfl
    have h2 : boolPairSrc true (true, false) := (hQ (true, false)).mpr h1
    exact Bool.noConfusion h2

/-- Sequential composition `B₂ ∘ B₁` of two `AnalogyBridge`s:
`preserved` intersects, `dropped` unions, and `ledgerDisjoint` is preserved constructively. -/
def analogyComp {S : Type u} {T : Type v} {U : Type w} {Inv : Type x}
    {holdsS : Inv → S → Prop} {holdsT : Inv → T → Prop} {holdsU : Inv → U → Prop}
    (B₁ : AnalogyBridge holdsS holdsT)
    (B₂ : AnalogyBridge holdsT holdsU) :
    AnalogyBridge holdsS holdsU where
  map s := B₂.map (B₁.map s)
  preserved i := B₁.preserved i ∧ B₂.preserved i
  dropped i := B₁.dropped i ∨ B₂.dropped i
  ledgerDisjoint i h := match h with
    | ⟨⟨hp1, hp2⟩, hd⟩ => match hd with
      | .inl hd1 => B₁.ledgerDisjoint i ⟨hp1, hd1⟩
      | .inr hd2 => B₂.ledgerDisjoint i ⟨hp2, hd2⟩
  mapPreserves i s hp hs :=
    B₂.mapPreserves i (B₁.map s) hp.2 (B₁.mapPreserves i s hp.1 hs)

/-- **Analogy Composition Preservation Law (`analogyCompPreservesIntersection`, `0` axioms):**
Under `analogyComp B₁ B₂`, `preserved` is the exact intersection `B₁.preserved ∧ B₂.preserved`,
`dropped` is the exact union `B₁.dropped ∨ B₂.dropped`, and `ledgerDisjoint` remains intact. -/
theorem analogyCompPreservesIntersection {S : Type u} {T : Type v} {U : Type w} {Inv : Type x}
    {holdsS : Inv → S → Prop} {holdsT : Inv → T → Prop} {holdsU : Inv → U → Prop}
    (B₁ : AnalogyBridge holdsS holdsT) (B₂ : AnalogyBridge holdsT holdsU) (i : Inv) :
    ((analogyComp B₁ B₂).preserved i ↔ (B₁.preserved i ∧ B₂.preserved i)) ∧
    ((analogyComp B₁ B₂).dropped i ↔ (B₁.dropped i ∨ B₂.dropped i)) ∧
    ¬ ((analogyComp B₁ B₂).preserved i ∧ (analogyComp B₁ B₂).dropped i) :=
  ⟨⟨fun h => h, fun h => h⟩,
   ⟨fun h => h, fun h => h⟩,
   (analogyComp B₁ B₂).ledgerDisjoint i⟩

/-- Transports an `AnalogyBridge` across bijective surface relabelings `(πS, πT, πInv)`. -/
def AnalogyBridge.transport
    {SA : Type u₁} {SB : Type u₂} {TA : Type v₁} {TB : Type v₂}
    {InvA : Type w₁} {InvB : Type w₂}
    {holdsSrc : InvA → SA → Prop} {holdsTgt : InvA → TA → Prop}
    (πS : CarrierBijection SA SB)
    (πT : CarrierBijection TA TB)
    (πInv : CarrierBijection InvA InvB)
    (B : AnalogyBridge holdsSrc holdsTgt) :
    AnalogyBridge
      (fun iB sB => holdsSrc (πInv.invFun iB) (πS.invFun sB))
      (fun iB tB => holdsTgt (πInv.invFun iB) (πT.invFun tB)) where
  map sB := πT.toFun (B.map (πS.invFun sB))
  preserved iB := B.preserved (πInv.invFun iB)
  dropped iB := B.dropped (πInv.invFun iB)
  ledgerDisjoint iB h := B.ledgerDisjoint (πInv.invFun iB) h
  mapPreserves iB sB hPres hSrc :=
    (πT.leftInv (B.map (πS.invFun sB))).symm ▸
      B.mapPreserves (πInv.invFun iB) (πS.invFun sB) hPres hSrc

/-- **Surface Label-Swap Invariance (`analogyLabelSwapEquiv`, `0` axioms):**
Bijective relabeling of source symbols (`πS`), target symbols (`πT`), and invariant names (`πInv`)
leaves `preserved`, `dropped`, `holdsSrc`, `holdsTgt` along `B.map`, and every `AnalogyVerdict`
strictly invariant. -/
theorem analogyLabelSwapEquiv
    {SA : Type u₁} {SB : Type u₂} {TA : Type v₁} {TB : Type v₂}
    {InvA : Type w₁} {InvB : Type w₂}
    {holdsSrc : InvA → SA → Prop} {holdsTgt : InvA → TA → Prop}
    (πS : CarrierBijection SA SB)
    (πT : CarrierBijection TA TB)
    (πInv : CarrierBijection InvA InvB)
    (B : AnalogyBridge holdsSrc holdsTgt) :
    let B' := B.transport πS πT πInv
    (∀ i, B'.preserved (πInv.toFun i) ↔ B.preserved i) ∧
    (∀ i, B'.dropped (πInv.toFun i) ↔ B.dropped i) ∧
    (∀ i s, holdsSrc (πInv.invFun (πInv.toFun i)) (πS.invFun (πS.toFun s)) ↔ holdsSrc i s) ∧
    (∀ i s, holdsTgt (πInv.invFun (πInv.toFun i)) (πT.invFun (B'.map (πS.toFun s))) ↔
      holdsTgt i (B.map s)) ∧
    (∀ (decPres : ∀ i, Decidable (B.preserved i))
       (decDrop : ∀ i, Decidable (B.dropped i))
       (decPres' : ∀ j, Decidable (B'.preserved j))
       (decDrop' : ∀ j, Decidable (B'.dropped j)) (i : InvA),
       decidableVerdict B' decPres' decDrop' (πInv.toFun i) =
         decidableVerdict B decPres decDrop i) := by
  intro B'
  have hPresIff : ∀ i, B'.preserved (πInv.toFun i) ↔ B.preserved i := fun i =>
    ⟨fun h => Eq.mp (congrArg B.preserved (πInv.leftInv i)) h,
     fun h => Eq.mpr (congrArg B.preserved (πInv.leftInv i)) h⟩
  have hDropIff : ∀ i, B'.dropped (πInv.toFun i) ↔ B.dropped i := fun i =>
    ⟨fun h => Eq.mp (congrArg B.dropped (πInv.leftInv i)) h,
     fun h => Eq.mpr (congrArg B.dropped (πInv.leftInv i)) h⟩
  refine ⟨hPresIff, hDropIff, ?_, ?_, ?_⟩
  · intro i s
    exact ⟨fun h => (πInv.leftInv i) ▸ (πS.leftInv s) ▸ h,
           fun h => (πInv.leftInv i).symm ▸ (πS.leftInv s).symm ▸ h⟩
  · intro i s
    have hMap : B'.map (πS.toFun s) = πT.toFun (B.map s) :=
      congrArg (fun x => πT.toFun (B.map x)) (πS.leftInv s)
    have hTgt : πT.invFun (B'.map (πS.toFun s)) = B.map s :=
      (congrArg πT.invFun hMap).trans (πT.leftInv (B.map s))
    exact ⟨fun h => (πInv.leftInv i) ▸ hTgt ▸ h,
           fun h => (πInv.leftInv i).symm ▸ hTgt.symm ▸ h⟩
  · intro decPres decDrop decPres' decDrop' i
    exact (decidableVerdictIffCongr (hPresIff i) (hDropIff i)
      (decPres' (πInv.toFun i)) (decDrop' (πInv.toFun i)) (decPres i) (decDrop i))

end Dao.Core.SyntaxAndAnalogy
