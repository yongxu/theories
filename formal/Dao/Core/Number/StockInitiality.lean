import Dao.Core.Meta
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Number.NumberGenesis

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Direct Setoid Initiality and Canonical Normalization for Heterogeneous Stocks

**Main theorem.** `normalizeEqIffBehEq`: two raw `Stock TreeTag` trees have identical canonical normal forms if and only if they are behaviorally equivalent under `stockSys`.

**Main theorem.** `rawStockRemoveHasNoStrictReconstruction`: no `ComputableDecomp` on raw `Stock TreeTag` can realize `stockRemove` as its `predOpt` on non-empty trees because distinct tag insertions all remove back to `.empty`.

## Honest Scope, Assumptions & Boundaries

This module supplies a constructive (`Init`-only, without `funext` or `sizeOf`) Lean 4 formalization establishing direct
behavioral-setoid initiality and canonical strict reconstruction on the heterogeneous binary-tree
carrier `Dao.Core.Number.NumberGenesis.Stock TreeTag` without presupposing any external
`InitialUnfolding`.

### Four-Level Conceptual Hierarchy (comparison, not a single dependency chain)

1. **Raw `UnitSystem`**: Operational signature (`empty`, `addAct`, `removeAct`, `ask`, `seedTag`)
   and coinductive behavioral equivalence `BehEq` via `Dao.Core.Kernel.Fixpoint.BestSound`.
2. **`+ LfpGenerated + sep` → `RelRec` (`Prop`)**: Impredicative least-fixed-point generation plus
   separation yields unique relational recursion in `Prop` (proved in `NumberGenesis` §2 for an
   ordinary zero/successor algebra), without data-level recursion in `Type u`.
3. **`+ computable BehEq recursion` → `SetoidInitial`**: Data-level Lawvere initiality up to an
   explicit `Equivalence` relation (`refl`, `symm`, `trans`), constructed directly on
   `(Stock TreeTag, BehEq stockSys)` via its own drain induction and accumulating structural
   recursion `stockRecAcc` (§2 below) with zero external `InitialUnfolding` (does not depend on
   Level 2's zero/successor `LfpGenerated` theorem).
4. **`+ canonical subtype + strict reconstruction` → `InitialUnfolding`**: Restricting to the
   right-spine subtype `CanonicalStock` with computable `stockPredOpt` and `normalizeStock` yields
   strict `ComputableDecomp` and native `InitialUnfolding CanonicalStock` (§3 below).

### Sections

- **§1 (Negative Result on Raw Heterogeneous `Stock`).**
  Proves `rawStockRemoveHasNoStrictReconstruction` (and the step-independent strengthening
  `rawStockRemoveHasNoStrictReconstructionAnyStep`): no `ComputableDecomp (Stock TreeTag)` can
  realize `stockRemove` as its `predOpt` on non-empty trees because distinct tag insertions on
  `.empty` all remove back to `.empty`, refuting `someEqStep`.

- **§2 (Drain Induction & Direct `stockSetoidInitial`).**
  Proves `stockJoinInduct` and `stockDrainInduct` purely by structural recursion (zero `Nat`, zero
  tree size). Defines data-level `SetoidInitial`, `SetoidIso`, and `setoidInitialUniqueIso` in
  universe `u`. Constructs `stockRecAcc`, proves `stockRecAccJoin`, `stockRecAccRemove`,
  `stockRecAccAdd`, `stockBehEqRemoveStep`, `stockRecAccCongr`, `stockNonEmptyBehEqAddRemove`,
  `stockBehEqJoinStepRight`, and `stockSetoidInitial : SetoidInitial (Stock TreeTag) (BehEq stockSys)`
  without any external `InitialUnfolding` or `Init.Nat`.

- **§3 (Subtype `CanonicalStock`, Computable Normalization & Native `InitialUnfolding`).**
  Defines the subtype `CanonicalStock := { x : Stock TreeTag // IsCanonical x }` (not a fresh
  clone inductive), computable `stockPredOpt`, `stockPredOptAcc` (via `stockDrainInduct`), and
  computable `normalizeStock` via `WellFounded.fix` on `stockPredOptAcc`. Proves all six
  reduction laws (`normalizeEmbed`, `embedNormalizeBehEq`, `normalizeEqIffBehEq`, `normalizeAdd`,
  `normalizeRemove`, and `normalizeJoin` for all arbitrary raw trees `x y : Stock TreeTag`), and
  constructs `canonicalStockComputableDecomp` and `canonicalStockInitial`.

**Zero `Nat` / `List` / `Fin` discipline (handwritten code vs compiler-generated):** All handwritten
definitions, propositions, and proof implementations in this module avoid `Nat`, `List`, `Fin`, and
`sizeOf`. Transitive imports (`Observation`, `Fixpoint`, and `NumberGenesis` §5) contain
`Nat`/`List` in unrelated sections outside this module's dependency cone. Note honestly that
`genSizeOf` / `genSizeOfSpec` remain at Lean `v4.30.0-rc2` defaults (`true`), so compiler-generated
`Nat`-valued `SizeOf` declarations exist for data inductives; `collectAxioms` does not exclude
those.

**Assumed / Not Proved:**
- Inductive types (`Stock`, `TreeTag`, `IsCanonical`, `Option`) and impredicative `Prop` fixed
  points (`Lfp`, `Gfp`) are formal mathematical carriers; they do not derive physical discreteness
  from a continuous substrate.
- The externally chosen ingredients are the inductive carrier `Stock TreeTag`, concrete
  insertion/removal operations (`stockAdd`, `stockRemove`), and tag-blind `stockIsEmpty`
  observation policy; **`LocalOpLaws` is *proved* for this concrete model**
  (`NumberGenesis.stockSatisfiesLocalOpLaws`), not passed as an external parameter to
  `stockSetoidInitial` or `canonicalStockInitial`.
- **Open (`Q14`):** How discrete boundaries, invertible removal, and tag-blind observation policies
  emerge dynamically under noise, partial observability, and finite resources without being
  supplied upfront.
-/

namespace Dao.Core.Number.StockInitiality

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Number.NumberGenesis

universe u v

/-! ## §1. Negative Result on Raw Heterogeneous `Stock` -/

/-- A distinct tag for each constructor of `TreeTag`. -/
def otherTag : TreeTag → TreeTag
  | .leftAttach => .rightAttach
  | .rightAttach => .leftAttach
  | .rootRebalance => .leftAttach

/-- `Prop`-level tag identity (avoids `.injEq` / `propext`). -/
private def sameTreeTagProp : TreeTag → TreeTag → Prop
  | .leftAttach, .leftAttach => True
  | .rightAttach, .rightAttach => True
  | .rootRebalance, .rootRebalance => True
  | _, _ => False

/-- Predicate observing the root insertion tag of a `Stock TreeTag`. -/
private def hasRootTag (t : TreeTag) : Stock TreeTag → Prop
  | .empty => False
  | .node _ a _ => sameTreeTagProp t a

/-- For every `t : TreeTag`, inserting `t` and `otherTag t` into `.empty` yields distinct trees. -/
theorem stockAddOtherTagNe (t : TreeTag) :
    stockAdd t .empty ≠ stockAdd (otherTag t) .empty :=
  fun hEq =>
    have hSame : hasRootTag t (stockAdd t .empty) :=
      match t with
      | .leftAttach => trivial
      | .rightAttach => trivial
      | .rootRebalance => trivial
    have hDiff : ¬ hasRootTag t (stockAdd (otherTag t) .empty) :=
      match t with
      | .leftAttach => fun h => h
      | .rightAttach => fun h => h
      | .rootRebalance => fun h => h
    hDiff (Eq.subst (motive := hasRootTag t) hEq hSame)

/-- Inserting any tag into `.empty` yields a non-empty tree. -/
private theorem stockAddNotEmpty (t : TreeTag) (x : Stock TreeTag) :
    ¬ stockIsEmpty (stockAdd t x) :=
  fun h => h

/-- **Obstruction (§1, step-independent):** No `ComputableDecomp (Stock TreeTag)` can compute
`stockRemove` on all non-empty trees, regardless of `zero` or `step`, because `.leftAttach` and
`.rightAttach` insertions on `.empty` are distinct yet both remove to `.empty`. -/
@[pillar P1 obstruction]
theorem rawStockRemoveHasNoStrictReconstructionAnyStep :
    ¬ ∃ D : ComputableDecomp (Stock TreeTag),
        ∀ x : Stock TreeTag, ¬ stockIsEmpty x → D.predOpt x = some (stockRemove x) :=
  fun ⟨D, hPred⟩ =>
    have hL : D.predOpt (stockAdd .leftAttach .empty) = some .empty :=
      (hPred (stockAdd .leftAttach .empty) (stockAddNotEmpty .leftAttach .empty)).trans
        (congrArg some (stockRemoveAdd .leftAttach .empty))
    have hR : D.predOpt (stockAdd .rightAttach .empty) = some .empty :=
      (hPred (stockAdd .rightAttach .empty) (stockAddNotEmpty .rightAttach .empty)).trans
        (congrArg some (stockRemoveAdd .rightAttach .empty))
    have hEq : stockAdd .leftAttach .empty = stockAdd .rightAttach .empty :=
      (D.someEqStep (stockAdd .leftAttach .empty) .empty hL).trans
        (D.someEqStep (stockAdd .rightAttach .empty) .empty hR).symm
    stockAddOtherTagNe .leftAttach hEq

/-- **Obstruction (§1, fixed tag):** For any fixed `t : TreeTag`, no
`ComputableDecomp (Stock TreeTag)` has `step = stockAdd t` and `predOpt` computing `stockRemove`
on non-empty trees. -/
theorem rawStockRemoveHasNoStrictReconstruction (t : TreeTag) :
    ¬ ∃ D : ComputableDecomp (Stock TreeTag),
        (∀ x : Stock TreeTag, D.step x = stockAdd t x) ∧
        (∀ x : Stock TreeTag, ¬ stockIsEmpty x → D.predOpt x = some (stockRemove x)) :=
  fun ⟨D, hStep, hPred⟩ =>
    have hOther : D.predOpt (stockAdd (otherTag t) .empty) = some .empty :=
      (hPred (stockAdd (otherTag t) .empty) (stockAddNotEmpty (otherTag t) .empty)).trans
        (congrArg some (stockRemoveAdd (otherTag t) .empty))
    have hEq : stockAdd (otherTag t) .empty = stockAdd t .empty :=
      (D.someEqStep (stockAdd (otherTag t) .empty) .empty hOther).trans (hStep .empty)
    stockAddOtherTagNe t hEq.symm

/-! ## §2. Drain Induction & Direct `stockSetoidInitial` -/

/-- Structural induction lifted along `stockJoin`: if `P` is backward-closed from `stockJoin l r`
to `.node l a r`, then `P y → P (stockJoin x y)` for all trees `x` and `y` (zero `Nat`, zero
tree size). -/
theorem stockJoinInduct {Tag : Type u} (P : Stock Tag → Prop)
    (hNode : ∀ l a r, P (stockJoin l r) → P (.node l a r)) :
    ∀ x y : Stock Tag, P y → P (stockJoin x y)
  | .empty, _, hy => hy
  | .node l a r, y, hy =>
    hNode l a (stockJoin r y)
      (stockJoinInduct P hNode l (stockJoin r y)
        (stockJoinInduct P hNode r y hy))

/-- Drain induction on `Stock Tag` (zero `Nat`, zero tree size, zero external
`InitialUnfolding`). -/
theorem stockDrainInduct {Tag : Type u} (P : Stock Tag → Prop)
    (hEmpty : P .empty)
    (hNode : ∀ l a r, P (stockJoin l r) → P (.node l a r))
    (x : Stock Tag) : P x :=
  Eq.subst (motive := P) (stockJoinEmptyRight x)
    (stockJoinInduct P hNode x .empty hEmpty)

/-- Data-level Lawvere initiality on a carrier `S` modulo an explicit `Equivalence eqv`
(universe-polymorphic, pointwise uniqueness modulo `eqvB`, zero `Quot.sound`, zero `funext`). -/
structure SetoidInitial (S : Type u) (eqv : S → S → Prop) where
  equiv : Equivalence eqv
  zero : S
  step : S → S
  stepCongr : ∀ {x y : S}, eqv x y → eqv (step x) (step y)
  setoidFold : ∀ {B : Type u} {eqvB : B → B → Prop},
    Equivalence eqvB →
    (b₀ : B) → (t : B → B) →
    (∀ {a b : B}, eqvB a b → eqvB (t a) (t b)) →
    S → B
  foldCongr : ∀ {B : Type u} {eqvB : B → B → Prop}
    (hB : Equivalence eqvB) (b₀ : B) (t : B → B)
    (tCongr : ∀ {a b : B}, eqvB a b → eqvB (t a) (t b))
    {x y : S}, eqv x y →
    eqvB (setoidFold hB b₀ t tCongr x) (setoidFold hB b₀ t tCongr y)
  foldZero : ∀ {B : Type u} {eqvB : B → B → Prop}
    (hB : Equivalence eqvB) (b₀ : B) (t : B → B)
    (tCongr : ∀ {a b : B}, eqvB a b → eqvB (t a) (t b)),
    eqvB (setoidFold hB b₀ t tCongr zero) b₀
  foldStep : ∀ {B : Type u} {eqvB : B → B → Prop}
    (hB : Equivalence eqvB) (b₀ : B) (t : B → B)
    (tCongr : ∀ {a b : B}, eqvB a b → eqvB (t a) (t b))
    (x : S),
    eqvB (setoidFold hB b₀ t tCongr (step x)) (t (setoidFold hB b₀ t tCongr x))
  foldUnique : ∀ {B : Type u} {eqvB : B → B → Prop}
    (hB : Equivalence eqvB) (b₀ : B) (t : B → B)
    (tCongr : ∀ {a b : B}, eqvB a b → eqvB (t a) (t b))
    (f : S → B),
    (∀ {x y : S}, eqv x y → eqvB (f x) (f y)) →
    eqvB (f zero) b₀ →
    (∀ x : S, eqvB (f (step x)) (t (f x))) →
    ∀ x : S, eqvB (f x) (setoidFold hB b₀ t tCongr x)

/-- Unique pointwise setoid isomorphism between two `SetoidInitial` systems in universe `u`. -/
structure SetoidIso {S T : Type u} {eqvS : S → S → Prop} {eqvT : T → T → Prop}
    (N : SetoidInitial S eqvS) (M : SetoidInitial T eqvT) where
  toFun : S → T
  invFun : T → S
  toCongr : ∀ {x y : S}, eqvS x y → eqvT (toFun x) (toFun y)
  invCongr : ∀ {x y : T}, eqvT x y → eqvS (invFun x) (invFun y)
  mapZero : eqvT (toFun N.zero) M.zero
  mapStep : ∀ x : S, eqvT (toFun (N.step x)) (M.step (toFun x))
  leftInv : ∀ x : S, eqvS (invFun (toFun x)) x
  rightInv : ∀ y : T, eqvT (toFun (invFun y)) y
  toUnique : ∀ (f : S → T),
    (∀ {x y : S}, eqvS x y → eqvT (f x) (f y)) →
    eqvT (f N.zero) M.zero →
    (∀ x : S, eqvT (f (N.step x)) (M.step (f x))) →
    ∀ x : S, eqvT (f x) (toFun x)

/-- Canonical unique setoid isomorphism between any two `SetoidInitial` systems in universe `u`. -/
def setoidInitialUniqueIso {S T : Type u} {eqvS : S → S → Prop} {eqvT : T → T → Prop}
    (N : SetoidInitial S eqvS) (M : SetoidInitial T eqvT) : SetoidIso N M :=
  let f : S → T := N.setoidFold M.equiv M.zero M.step M.stepCongr
  let g : T → S := M.setoidFold N.equiv N.zero N.step N.stepCongr
  { toFun := f
    invFun := g
    toCongr := fun h => N.foldCongr M.equiv M.zero M.step M.stepCongr h
    invCongr := fun h => M.foldCongr N.equiv N.zero N.step N.stepCongr h
    mapZero := N.foldZero M.equiv M.zero M.step M.stepCongr
    mapStep := N.foldStep M.equiv M.zero M.step M.stepCongr
    leftInv := fun x =>
      have hGF :=
        N.foldUnique N.equiv N.zero N.step N.stepCongr (fun a => g (f a))
          (fun h => M.foldCongr N.equiv N.zero N.step N.stepCongr
            (N.foldCongr M.equiv M.zero M.step M.stepCongr h))
          (N.equiv.trans
            (M.foldCongr N.equiv N.zero N.step N.stepCongr
              (N.foldZero M.equiv M.zero M.step M.stepCongr))
            (M.foldZero N.equiv N.zero N.step N.stepCongr))
          (fun a =>
            N.equiv.trans
              (M.foldCongr N.equiv N.zero N.step N.stepCongr
                (N.foldStep M.equiv M.zero M.step M.stepCongr a))
              (M.foldStep N.equiv N.zero N.step N.stepCongr (f a)))
          x
      have hId :=
        N.foldUnique N.equiv N.zero N.step N.stepCongr id
          (fun h => h) (N.equiv.refl N.zero) (fun a => N.equiv.refl (N.step a)) x
      N.equiv.trans hGF (N.equiv.symm hId)
    rightInv := fun y =>
      have hFG :=
        M.foldUnique M.equiv M.zero M.step M.stepCongr (fun b => f (g b))
          (fun h => N.foldCongr M.equiv M.zero M.step M.stepCongr
            (M.foldCongr N.equiv N.zero N.step N.stepCongr h))
          (M.equiv.trans
            (N.foldCongr M.equiv M.zero M.step M.stepCongr
              (M.foldZero N.equiv N.zero N.step N.stepCongr))
            (N.foldZero M.equiv M.zero M.step M.stepCongr))
          (fun b =>
            M.equiv.trans
              (N.foldCongr M.equiv M.zero M.step M.stepCongr
                (M.foldStep N.equiv N.zero N.step N.stepCongr b))
              (N.foldStep M.equiv M.zero M.step M.stepCongr (g b)))
          y
      have hId :=
        M.foldUnique M.equiv M.zero M.step M.stepCongr id
          (fun h => h) (M.equiv.refl M.zero) (fun b => M.equiv.refl (M.step b)) y
      M.equiv.trans hFG (M.equiv.symm hId)
    toUnique := N.foldUnique M.equiv M.zero M.step M.stepCongr }

/-- Every `InitialUnfolding A` induces a `SetoidInitial A Eq`. -/
def setoidInitialOfInitialUnfolding {A : Type u} (N : InitialUnfolding A) :
    SetoidInitial A Eq where
  equiv := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  zero := N.zero
  step := N.step
  stepCongr := congrArg N.step
  setoidFold := fun {_ _} _ b₀ t _ => N.fold b₀ t
  foldCongr := fun {_ eqvB} hB b₀ t _ {_ _} h =>
    Eq.subst (motive := fun w => eqvB (N.fold b₀ t _) w) (congrArg (N.fold b₀ t) h) (hB.refl _)
  foldZero := fun {_ eqvB} hB b₀ t _ =>
    Eq.subst (motive := fun w => eqvB w b₀) (N.foldZero b₀ t).symm (hB.refl b₀)
  foldStep := fun {_ eqvB} hB b₀ t _ x =>
    Eq.subst (motive := fun w => eqvB w (t (N.fold b₀ t x))) (N.foldStep b₀ t x).symm (hB.refl _)
  foldUnique := fun {_ eqvB} hB b₀ t tCongr f _ h0 hs x =>
    N.induct (fun w => eqvB (f w) (N.fold b₀ t w))
      (hB.trans h0 (Eq.subst (motive := fun z => eqvB b₀ z) (N.foldZero b₀ t).symm (hB.refl b₀)))
      (fun w ih =>
        hB.trans (hs w)
          (hB.trans (tCongr ih)
            (Eq.subst (motive := fun z => eqvB (t (N.fold b₀ t w)) z)
              (N.foldStep b₀ t w).symm (hB.refl _))))
      x

/-- Accumulating structural recursion on `Stock Tag` (zero `Nat`, zero `sizeOf`, zero
`WellFounded`). -/
def stockRecAcc {Tag : Type u} {B : Type v} (t : B → B) : Stock Tag → B → B
  | .empty, b => b
  | .node l _ r, b => t (stockRecAcc t l (stockRecAcc t r b))

/-- `stockRecAcc` composes across `stockJoin`. -/
theorem stockRecAccJoin {Tag : Type u} {B : Type v} (t : B → B) :
    ∀ (x y : Stock Tag) (b : B),
      stockRecAcc t (stockJoin x y) b = stockRecAcc t x (stockRecAcc t y b)
  | .empty, _, _ => rfl
  | .node l _ r, y, b =>
    congrArg (fun w => t (stockRecAcc t l w)) (stockRecAccJoin t r y b)

/-- `stockRecAcc` peels one `t` step on every non-empty tree. -/
theorem stockRecAccRemove {Tag : Type u} {B : Type v} (t : B → B)
    (x : Stock Tag) (hNe : ¬ stockIsEmpty x) (b : B) :
    stockRecAcc t x b = t (stockRecAcc t (stockRemove x) b) :=
  match x with
  | .empty => False.elim (hNe trivial)
  | .node l _ r => congrArg t (stockRecAccJoin t l r b).symm

/-- `stockRecAcc` commutes with `stockAdd` for every tag. -/
theorem stockRecAccAdd {B : Type v} (t : B → B) (tag : TreeTag)
    (x : Stock TreeTag) (b : B) :
    stockRecAcc t (stockAdd tag x) b = t (stockRecAcc t x b) :=
  (stockRecAccRemove t (stockAdd tag x) (stockAddNotEmpty tag x) b).trans
    (congrArg (fun w => t (stockRecAcc t w b)) (stockRemoveAdd tag x))

/-- One-step operator for count-equivalence on `Stock TreeTag` via `Fixpoint.Lfp` (zero
`Nat`, zero index unification). -/
def stockSameCountOp (K : Stock TreeTag × Stock TreeTag → Prop)
    (p : Stock TreeTag × Stock TreeTag) : Prop :=
  (stockIsEmpty p.1 ∧ stockIsEmpty p.2) ∨
  (¬ stockIsEmpty p.1 ∧ ¬ stockIsEmpty p.2 ∧ K (stockRemove p.1, stockRemove p.2))

theorem stockSameCountOpMono : MonotoneOp stockSameCountOp :=
  fun _ _ hSub _ h =>
    match h with
    | .inl hE => .inl hE
    | .inr ⟨h1, h2, hK⟩ => .inr ⟨h1, h2, hSub _ hK⟩

/-- Least fixed-point equal-count relation on `Stock TreeTag` (no `Nat`, no `InitialUnfolding`). -/
def StockSameCount (x y : Stock TreeTag) : Prop :=
  Lfp stockSameCountOp (x, y)

theorem stockSameCountEmpty : StockSameCount .empty .empty :=
  lfpPrefixed stockSameCountOpMono (.empty, .empty) (.inl ⟨trivial, trivial⟩)

theorem stockSameCountNonEmpty {x y : Stock TreeTag}
    (hx : ¬ stockIsEmpty x) (hy : ¬ stockIsEmpty y)
    (hRem : StockSameCount (stockRemove x) (stockRemove y)) :
    StockSameCount x y :=
  lfpPrefixed stockSameCountOpMono (x, y) (.inr ⟨hx, hy, hRem⟩)

/-- Every `BehEq stockSys` pair satisfies `StockSameCount` (proved by drain induction). -/
theorem stockSameCountOfBehEq :
    ∀ x y : Stock TreeTag, BehEq stockSys x y → StockSameCount x y :=
  stockDrainInduct (fun x => ∀ y : Stock TreeTag, BehEq stockSys x y → StockSameCount x y)
    (fun y hBeh =>
      have hyEmpty : stockIsEmpty y := (behEqNow hBeh PUnit.unit).mp trivial
      match y with
      | .empty => stockSameCountEmpty
      | .node _ _ _ => False.elim hyEmpty)
    (fun _ _ _ ih y hBeh =>
      have hyNe : ¬ stockIsEmpty y := fun hE =>
        (behEqNow hBeh PUnit.unit).mpr hE
      stockSameCountNonEmpty (fun h => h) hyNe
        (ih (stockRemove y) (behEqRemove hBeh)))

/-- Every `StockSameCount` pair is behaviorally equivalent under `stockSys`. -/
theorem behEqOfStockSameCount {x y : Stock TreeTag} (h : StockSameCount x y) :
    BehEq stockSys x y :=
  behEqOfClosed stockSys StockSameCount
    (fun u v huv _ =>
      match lfpPostfixed stockSameCountOpMono (u, v) huv with
      | .inl ⟨hu, hv⟩ => ⟨fun _ => hv, fun _ => hu⟩
      | .inr ⟨hu, hv, _⟩ => ⟨fun hE => False.elim (hu hE), fun hE => False.elim (hv hE)⟩)
    (fun u v huv op =>
      match op with
      | .add t =>
        stockSameCountNonEmpty (stockAddNotEmpty t u) (stockAddNotEmpty t v) <|
          Eq.subst (motive := fun w => StockSameCount w (stockRemove (stockAdd t v)))
            (stockRemoveAdd t u).symm <|
            Eq.subst (motive := fun w => StockSameCount u w)
              (stockRemoveAdd t v).symm huv
      | .remove =>
        match lfpPostfixed stockSameCountOpMono (u, v) huv with
        | .inl ⟨hu, hv⟩ =>
          match u, v with
          | .empty, .empty => stockSameCountEmpty
          | .node _ _ _, _ => False.elim hu
          | _, .node _ _ _ => False.elim hv
        | .inr ⟨_, _, hRem⟩ => hRem)
    h

/-- Stepwise reconstruction lemma for `BehEq stockSys`: matching emptiness plus
behaviorally equivalent `stockRemove` implies `BehEq stockSys`. -/
theorem stockBehEqRemoveStep {x y : Stock TreeTag}
    (hEmp : stockIsEmpty x ↔ stockIsEmpty y)
    (hRem : BehEq stockSys (stockRemove x) (stockRemove y)) :
    BehEq stockSys x y :=
  match x, y with
  | .empty, .empty => behEqRefl stockSys .empty
  | .empty, .node _ _ _ => False.elim (hEmp.mp trivial)
  | .node _ _ _, .empty => False.elim (hEmp.mpr trivial)
  | .node l a r, .node l' a' r' =>
    behEqOfStockSameCount
      (stockSameCountNonEmpty (x := .node l a r) (y := .node l' a' r')
        (fun h => h) (fun h => h) (stockSameCountOfBehEq _ _ hRem))

/-- `stockRecAcc` respects `BehEq stockSys` modulo any step-preserving relation `eqvB`
(proved via drain induction, zero `InitialUnfolding`). -/
theorem stockRecAccCongr {B : Type v} {eqvB : B → B → Prop}
    (t : B → B) (tCongr : ∀ {a b : B}, eqvB a b → eqvB (t a) (t b)) :
    ∀ (x y : Stock TreeTag), BehEq stockSys x y →
      ∀ (b₁ b₂ : B), eqvB b₁ b₂ → eqvB (stockRecAcc t x b₁) (stockRecAcc t y b₂) :=
  stockDrainInduct
    (fun x => ∀ y : Stock TreeTag, BehEq stockSys x y →
      ∀ b₁ b₂ : B, eqvB b₁ b₂ → eqvB (stockRecAcc t x b₁) (stockRecAcc t y b₂))
    (fun y hBeh _ _ hb =>
      have hyEmpty : stockIsEmpty y := (behEqNow hBeh PUnit.unit).mp trivial
      match y with
      | .empty => hb
      | .node _ _ _ => False.elim hyEmpty)
    (fun l a r ih y hBeh b₁ b₂ hb =>
      have hyNe : ¬ stockIsEmpty y := fun hE =>
        (behEqNow hBeh PUnit.unit).mpr hE
      have hStep : eqvB (t (stockRecAcc t (stockJoin l r) b₁))
          (t (stockRecAcc t (stockRemove y) b₂)) :=
        tCongr (ih (stockRemove y) (behEqRemove hBeh) b₁ b₂ hb)
      Eq.subst (motive := fun w => eqvB w (stockRecAcc t y b₂))
        (stockRecAccRemove t (.node l a r) (fun h => h) b₁).symm <|
        Eq.subst (motive := fun w => eqvB (t (stockRecAcc t (stockJoin l r) b₁)) w)
          (stockRecAccRemove t y hyNe b₂).symm hStep)

/-- Every non-empty tree is behaviorally equivalent to inserting `.rightAttach` onto its
`stockRemove`. -/
theorem stockNonEmptyBehEqAddRemove (x : Stock TreeTag) (hNe : ¬ stockIsEmpty x) :
    BehEq stockSys x (stockAdd .rightAttach (stockRemove x)) :=
  stockBehEqRemoveStep
    ⟨fun h => False.elim (hNe h), fun h => False.elim h⟩
    (behEqOfEq stockSys (stockRemoveAdd .rightAttach (stockRemove x)).symm)

/-- Tag independence of `stockAdd` on *all* `Stock TreeTag` states (no `AddReach` restriction). -/
theorem stockBehEqAddTagIndep (t₁ t₂ : TreeTag) (x : Stock TreeTag) :
    BehEq stockSys (stockAdd t₁ x) (stockAdd t₂ x) :=
  stockBehEqRemoveStep
    ⟨fun h => False.elim h, fun h => False.elim h⟩
    (behEqOfEq stockSys ((stockRemoveAdd t₁ x).trans (stockRemoveAdd t₂ x).symm))

/-- Right-stepping compatibility of `stockJoin` with `stockAdd` on arbitrary trees, proved via
`stockDrainInduct` and `stockJoinAssoc`. -/
theorem stockBehEqJoinStepRight :
    ∀ (x y : Stock TreeTag) (t : TreeTag),
      BehEq stockSys (stockJoin x (stockAdd t y)) (stockAdd t (stockJoin x y)) :=
  stockDrainInduct
    (fun x => ∀ (y : Stock TreeTag) (t : TreeTag),
      BehEq stockSys (stockJoin x (stockAdd t y)) (stockAdd t (stockJoin x y)))
    (fun y t => behEqRefl stockSys (stockAdd t y))
    (fun l a r ih y t =>
      have hRemEq : BehEq stockSys (stockJoin l (stockJoin r (stockAdd t y)))
          (stockJoin (.node l a r) y) :=
        behEqTrans
          (behEqOfEq stockSys (stockJoinAssoc l r (stockAdd t y)).symm) <|
          behEqTrans
            (ih y t) <|
            behEqTrans
              (behEqOfEq stockSys (congrArg (stockAdd t) (stockJoinAssoc l r y))) <|
              behEqTrans
                (stockBehEqAddTagIndep t .rightAttach (stockJoin l (stockJoin r y)))
                (behEqSymm (stockNonEmptyBehEqAddRemove (.node l a (stockJoin r y)) (fun h => h)))
      stockBehEqRemoveStep
        ⟨fun h => False.elim h, fun h => False.elim h⟩
        (behEqTrans hRemEq (behEqOfEq stockSys (stockRemoveAdd t (stockJoin (.node l a r) y)).symm)))

/-- **Direct Initiality (§2):** `(Stock TreeTag, BehEq stockSys)` is a data-level
`SetoidInitial` system, constructed directly without `Init.Nat` or any external
`InitialUnfolding`. -/
@[pillar P2 construction]
def stockSetoidInitial : SetoidInitial (Stock TreeTag) (BehEq stockSys) where
  equiv := ⟨behEqRefl stockSys, fun h => behEqSymm h, fun h₁ h₂ => behEqTrans h₁ h₂⟩
  zero := .empty
  step := stockAdd .rightAttach
  stepCongr := fun h => behEqAdd h .rightAttach
  setoidFold := fun {_ _} _ b₀ t _ x => stockRecAcc t x b₀
  foldCongr := fun {B eqvB} hB b₀ t tCongr {x y} hxy =>
    @stockRecAccCongr B eqvB t (fun {_ _} h => tCongr h) x y hxy b₀ b₀ (hB.refl b₀)
  foldZero := fun {_ _} hB b₀ _ _ => hB.refl b₀
  foldStep := fun {_ eqvB} hB b₀ t _ x =>
    Eq.subst
      (motive := fun w => eqvB w (t (stockRecAcc t x b₀)))
      (stockRecAccAdd t .rightAttach x b₀).symm
      (hB.refl (t (stockRecAcc t x b₀)))
  foldUnique := fun {_ eqvB} hB b₀ t tCongr f hfCongr hfZero hfStep x =>
    stockDrainInduct
      (fun w => eqvB (f w) (stockRecAcc t w b₀))
      hfZero
      (fun l a r ih =>
        hB.trans
          (hfCongr (stockNonEmptyBehEqAddRemove (.node l a r) (fun h => h)))
          (hB.trans
            (hfStep (stockJoin l r))
            (Eq.subst
              (motive := fun z => eqvB (t (f (stockJoin l r))) z)
              (congrArg t (stockRecAccJoin t l r b₀))
              (tCongr ih))))
      x

/-! ## §3. Subtype `CanonicalStock`, Computable Normalization & Native `InitialUnfolding` -/

/-- Canonical right-spine normal forms inside `Stock TreeTag` (subtype predicate, not a fresh
clone inductive). -/
inductive IsCanonical : Stock TreeTag → Prop where
  | empty : IsCanonical .empty
  | step {r : Stock TreeTag} : IsCanonical r → IsCanonical (.node .empty .rightAttach r)

/-- Subtype of canonical right-spine trees inside `Stock TreeTag`. -/
def CanonicalStock : Type := { x : Stock TreeTag // IsCanonical x }

/-- Inclusion of canonical normal forms back into raw `Stock TreeTag`. -/
def canonicalEmbed (n : CanonicalStock) : Stock TreeTag := n.1

/-- Canonical zero element. -/
def canonicalZero : CanonicalStock := ⟨.empty, .empty⟩

/-- Canonical successor step. -/
def canonicalStep (n : CanonicalStock) : CanonicalStock :=
  ⟨.node .empty .rightAttach n.1, .step n.2⟩

theorem isCanonicalJoin {x y : Stock TreeTag} (hx : IsCanonical x) (hy : IsCanonical y) :
    IsCanonical (stockJoin x y) :=
  IsCanonical.rec (motive := fun w _ => IsCanonical (stockJoin w y))
    hy
    (fun _ ih => .step ih)
    hx

/-- Canonical addition defined by `stockJoin` restricted to `CanonicalStock`. -/
def canonicalAdd (m n : CanonicalStock) : CanonicalStock :=
  ⟨stockJoin m.1 n.1, isCanonicalJoin m.2 n.2⟩

theorem canonicalAddZeroLeft (n : CanonicalStock) :
    canonicalAdd canonicalZero n = n := rfl

theorem canonicalAddZeroRight (m : CanonicalStock) :
    canonicalAdd m canonicalZero = m :=
  Subtype.ext (stockJoinEmptyRight m.1)

theorem canonicalAddStepLeft (m n : CanonicalStock) :
    canonicalAdd (canonicalStep m) n = canonicalStep (canonicalAdd m n) := rfl

theorem canonicalAddStepRight (m n : CanonicalStock) :
    canonicalAdd m (canonicalStep n) = canonicalStep (canonicalAdd m n) :=
  Subtype.ext <|
    IsCanonical.rec
      (motive := fun w _ => stockJoin w (canonicalStep n).1 =
        Stock.node Stock.empty TreeTag.rightAttach (stockJoin w n.1))
      rfl
      (fun _ ih => congrArg (Stock.node Stock.empty TreeTag.rightAttach) ih)
      m.2

theorem canonicalAddAssoc (m n k : CanonicalStock) :
    canonicalAdd (canonicalAdd m n) k = canonicalAdd m (canonicalAdd n k) :=
  Subtype.ext (stockJoinAssoc m.1 n.1 k.1)

/-- Computable data-level predecessor on `Stock Tag` (returns `Option`, not `Prop`). -/
def stockPredOpt {Tag : Type u} : Stock Tag → Option (Stock Tag)
  | .empty => none
  | .node l _ r => some (stockJoin l r)

/-- Accessibility of `stockPredOpt`, proved purely from `stockDrainInduct` (zero `Nat`, zero
`sizeOf`). -/
theorem stockPredOptAcc {Tag : Type u} :
    ∀ x : Stock Tag, Acc (fun a b => stockPredOpt b = some a) x :=
  stockDrainInduct
    (fun x => Acc (fun a b => stockPredOpt b = some a) x)
    (Acc.intro Stock.empty fun _ h =>
      let isNone : Option (Stock Tag) → Prop
        | none => True
        | some _ => False
      False.elim (Eq.subst (motive := isNone) h trivial))
    (fun l a r ih =>
      Acc.intro (Stock.node l a r) fun y hy =>
        let unwrap : Option (Stock Tag) → Stock Tag
          | none => y
          | some w => w
        have hEq : stockJoin l r = y := congrArg unwrap hy
        Eq.subst (motive := Acc (fun u v => stockPredOpt v = some u)) hEq ih)

/-- Computable normalization from arbitrary raw `Stock TreeTag` to `CanonicalStock`, defined via
`WellFounded.fix` on `stockPredOptAcc`. -/
def normalizeStock : Stock TreeTag → CanonicalStock :=
  @WellFounded.fix (Stock TreeTag) (fun _ => CanonicalStock)
    (fun a b => stockPredOpt b = some a) ⟨stockPredOptAcc⟩
    (fun x rec =>
      match h : stockPredOpt x with
      | none => canonicalZero
      | some p => canonicalStep (rec p h))

/-- Unfolding equation for `normalizeStock`. -/
theorem normalizeStockUnfold (x : Stock TreeTag) :
    normalizeStock x =
      match stockPredOpt x with
      | none => canonicalZero
      | some p => canonicalStep (normalizeStock p) := by
  change WellFounded.fix _ _ x = _
  rw [WellFounded.fix_eq]
  cases stockPredOpt x with
  | none => rfl
  | some _ => rfl

theorem normalizeStockEmpty : normalizeStock .empty = canonicalZero :=
  normalizeStockUnfold .empty

theorem normalizeStockNode (l : Stock TreeTag) (a : TreeTag) (r : Stock TreeTag) :
    normalizeStock (.node l a r) = canonicalStep (normalizeStock (stockJoin l r)) :=
  normalizeStockUnfold (.node l a r)

/-- Exact coincidence between `WellFounded.fix`-based `normalizeStock` and `stockRecAcc`. -/
theorem normalizeStockEqRecAcc :
    ∀ x : Stock TreeTag, normalizeStock x = stockRecAcc canonicalStep x canonicalZero :=
  stockDrainInduct
    (fun x => normalizeStock x = stockRecAcc canonicalStep x canonicalZero)
    normalizeStockEmpty
    (fun l a r ih =>
      (normalizeStockNode l a r).trans
        ((congrArg canonicalStep ih).trans
          (stockRecAccRemove canonicalStep (.node l a r) (fun h => h) canonicalZero).symm))

/-- **Reduction Law 1:** Normalizing an embedded canonical state is the identity. -/
theorem normalizeEmbed (n : CanonicalStock) :
    normalizeStock (canonicalEmbed n) = n :=
  Subtype.ext <|
    IsCanonical.rec
      (motive := fun w _ => (normalizeStock w).1 = w)
      (congrArg Subtype.val normalizeStockEmpty)
      (fun {r} _ ih =>
        (congrArg Subtype.val (normalizeStockNode Stock.empty TreeTag.rightAttach r)).trans
          (congrArg (Stock.node Stock.empty TreeTag.rightAttach) ih))
      n.2

/-- **Reduction Law 2:** Every raw tree is behaviorally equivalent to its canonical normal form. -/
theorem embedNormalizeBehEq :
    ∀ x : Stock TreeTag, BehEq stockSys (canonicalEmbed (normalizeStock x)) x :=
  stockDrainInduct
    (fun x => BehEq stockSys (canonicalEmbed (normalizeStock x)) x)
    (behEqOfEq stockSys (congrArg canonicalEmbed normalizeStockEmpty))
    (fun l a r ih =>
      behEqTrans
        (behEqOfEq stockSys (congrArg canonicalEmbed (normalizeStockNode l a r)))
        (behEqTrans
          (behEqAdd ih .rightAttach)
          (behEqSymm (stockNonEmptyBehEqAddRemove (.node l a r) (fun h => h)))))

/-- **Reduction Law 3:** Normalization equality coincides exactly with `BehEq stockSys`. -/
theorem normalizeEqIffBehEq (x y : Stock TreeTag) :
    normalizeStock x = normalizeStock y ↔ BehEq stockSys x y :=
  ⟨fun h =>
    behEqTrans
      (behEqSymm (embedNormalizeBehEq x))
      (behEqTrans
        (behEqOfEq stockSys (congrArg canonicalEmbed h))
        (embedNormalizeBehEq y)),
   fun h =>
    (normalizeStockEqRecAcc x).trans
      ((stockRecAccCongr canonicalStep (fun hEq => congrArg canonicalStep hEq)
          x y h canonicalZero canonicalZero rfl).trans
        (normalizeStockEqRecAcc y).symm)⟩

/-- **Reduction Law 4:** Normalization turns every tag insertion into `canonicalStep`. -/
theorem normalizeAdd (t : TreeTag) (x : Stock TreeTag) :
    normalizeStock (stockAdd t x) = canonicalStep (normalizeStock x) :=
  (normalizeStockNode (stockSplit t x).1 t (stockSplit t x).2).trans
    (congrArg (fun w => canonicalStep (normalizeStock w)) (stockSplitJoin t x))

private theorem isCanonicalNodeRight {l r : Stock TreeTag} {a : TreeTag}
    (h : IsCanonical (.node l a r)) : IsCanonical r :=
  match h with
  | .step hr => hr

/-- Computable predecessor on `CanonicalStock` (eliminates `Stock`, not `IsCanonical`, into
`Option CanonicalStock`). -/
def canonicalPredOpt : CanonicalStock → Option CanonicalStock
  | ⟨.empty, _⟩ => none
  | ⟨.node _ _ r, h⟩ => some ⟨r, isCanonicalNodeRight h⟩

theorem canonicalPredOptZero : canonicalPredOpt canonicalZero = none := rfl

theorem canonicalPredOptStep (n : CanonicalStock) :
    canonicalPredOpt (canonicalStep n) = some n := rfl

/-- **Reduction Law 5:** Normalization intertwines `stockRemove` with `canonicalPredOpt`. -/
theorem normalizeRemove (x : Stock TreeTag) :
    normalizeStock (stockRemove x) =
      match canonicalPredOpt (normalizeStock x) with
      | none => canonicalZero
      | some p => p :=
  match x with
  | .empty =>
    normalizeStockEmpty.trans
      (congrArg (fun n => match canonicalPredOpt n with | none => canonicalZero | some p => p)
        normalizeStockEmpty.symm)
  | .node l a r =>
    congrArg (fun n => match canonicalPredOpt n with | none => canonicalZero | some p => p)
      (normalizeStockNode l a r).symm

/-- **Reduction Law 6:** Normalization sends `stockJoin` on *all* arbitrary raw trees `x y` to
`canonicalAdd`. -/
theorem normalizeJoin :
    ∀ x y : Stock TreeTag,
      normalizeStock (stockJoin x y) = canonicalAdd (normalizeStock x) (normalizeStock y) :=
  stockDrainInduct
    (fun x => ∀ y : Stock TreeTag,
      normalizeStock (stockJoin x y) = canonicalAdd (normalizeStock x) (normalizeStock y))
    (fun y =>
      (congrArg (fun n => canonicalAdd n (normalizeStock y)) normalizeStockEmpty).symm)
    (fun l a r ih y =>
      (normalizeStockNode l a (stockJoin r y)).trans <|
        (congrArg (fun w => canonicalStep (normalizeStock w)) (stockJoinAssoc l r y).symm).trans <|
          (congrArg canonicalStep (ih y)).trans <|
            (congrArg (fun n => canonicalAdd n (normalizeStock y)) (normalizeStockNode l a r)).symm)

theorem canonicalPredOptNoneEqZero (n : CanonicalStock) (h : canonicalPredOpt n = none) :
    n = canonicalZero :=
  match n, h with
  | ⟨.empty, _⟩, _ => rfl
  | ⟨.node _ _ _, _⟩, h =>
    let isNone : Option CanonicalStock → Prop
      | none => True
      | some _ => False
    False.elim (Eq.subst (motive := isNone) h.symm trivial)

theorem canonicalPredOptSomeEqStep (n p : CanonicalStock)
    (h : canonicalPredOpt n = some p) : n = canonicalStep p :=
  match n, h with
  | ⟨.empty, _⟩, h =>
    let isNone : Option CanonicalStock → Prop
      | none => True
      | some _ => False
    False.elim (Eq.subst (motive := isNone) h trivial)
  | ⟨.node _ _ r, hn⟩, h =>
    match hn with
    | .step hr =>
      let unwrap : Option CanonicalStock → CanonicalStock
        | none => p
        | some w => w
      have hEq : (⟨r, hr⟩ : CanonicalStock) = p := congrArg unwrap h
      congrArg canonicalStep hEq

theorem canonicalPredOptAcc (n : CanonicalStock) :
    Acc (fun a b => canonicalPredOpt b = some a) n :=
  let hGo : ∀ (x : Stock TreeTag) (hx : IsCanonical x),
      Acc (fun a b => canonicalPredOpt b = some a) ⟨x, hx⟩ :=
    fun _ hx =>
      IsCanonical.rec
        (motive := fun w hw => Acc (fun a b => canonicalPredOpt b = some a) ⟨w, hw⟩)
        (Acc.intro canonicalZero fun _ h =>
          let isNone : Option CanonicalStock → Prop
            | none => True
            | some _ => False
          False.elim (Eq.subst (motive := isNone) h trivial))
        (fun {r} hr ih =>
          Acc.intro (canonicalStep ⟨r, hr⟩) fun a ha =>
            let unwrap : Option CanonicalStock → CanonicalStock
              | none => a
              | some w => w
            have hEq : (⟨r, hr⟩ : CanonicalStock) = a := congrArg unwrap ha
            Eq.subst (motive := Acc (fun u v => canonicalPredOpt v = some u)) hEq ih)
        hx
  hGo n.1 n.2

/-- Strict `ComputableDecomp` on the canonical subtype `CanonicalStock`. -/
def canonicalStockComputableDecomp : ComputableDecomp CanonicalStock where
  zero := canonicalZero
  step := canonicalStep
  predOpt := canonicalPredOpt
  predZero := canonicalPredOptZero
  predStep := canonicalPredOptStep
  noneEqZero := canonicalPredOptNoneEqZero
  someEqStep := canonicalPredOptSomeEqStep
  acc := canonicalPredOptAcc

/-- **Native Initiality (§3):** Full Lawvere `InitialUnfolding CanonicalStock`, constructed from
`canonicalStockComputableDecomp` via `NumberGenesis.initialOfComputableDecomp`. -/
@[pillar P2 construction]
def canonicalStockInitial : InitialUnfolding CanonicalStock :=
  initialOfComputableDecomp canonicalStockComputableDecomp

/-- The derived addition `canonicalStockInitial.add` agrees pointwise with `canonicalAdd`. -/
theorem canonicalStockInitialAddEq (m n : CanonicalStock) :
    canonicalStockInitial.add m n = canonicalAdd m n :=
  canonicalStockInitial.induct (fun k => canonicalStockInitial.add m k = canonicalAdd m k)
    ((canonicalStockInitial.addZeroRight m).trans (canonicalAddZeroRight m).symm)
    (fun k ih =>
      (canonicalStockInitial.addStepRight m k).trans
        ((congrArg canonicalStep ih).trans (canonicalAddStepRight m k).symm))
    n

/-- Canonical unique setoid isomorphism connecting raw `(Stock TreeTag, BehEq stockSys)` to
`(CanonicalStock, Eq)`. -/
def stockToCanonicalIso :
    SetoidIso stockSetoidInitial (setoidInitialOfInitialUnfolding canonicalStockInitial) :=
  setoidInitialUniqueIso stockSetoidInitial (setoidInitialOfInitialUnfolding canonicalStockInitial)

end Dao.Core.Number.StockInitiality
