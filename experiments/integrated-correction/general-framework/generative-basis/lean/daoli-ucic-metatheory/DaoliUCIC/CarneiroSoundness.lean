import DaoliUCIC.ClassicalConsistency

set_option warningAsError true
set_option genInjectivity false
set_option backward.match.sparseCases false

/-! Aczel–Carneiro soundness and consistency results for `Daoli-μCIC`.

Architecture:
1. 3-element proof witness `star := {∅, {∅}, {{∅}}}` (never equal to any `singleton`,
   `upair`, or Kuratowski `pair`), `vTrue := {star}`, `cPropU := {∅, vTrue}`.
2. Hereditarily good sets `HGood` (`X ∈ cPropU ∨ star ∉ X` at every transitive member),
   with `cPair x y := pair (singleton x) (singleton y)` preserving `HGood` unconditionally.
3. Filtered bounded universe hierarchy `cSort 0 ∈v cSort 1 ∈v cSort 2 ∈v cSort 3` in
   `Val := AczelV.{3}`, closed under `cPi` via `ClassicalConsistency.piClosed_sort{1,2,3}`.
4. Unmarked total evaluator `cEval` on raw `Term` (no `Marked` annotations), proving
   `cEval_hGood` for every raw term given `EnvHGood ρ`, without a typing premise.
5. All 23 standard constants are semantically typed. Mutual bounded typing/conversion
   soundness is relative to `CEnvModel`. Bounded consistency is unconditional for
   `VerifiedEnv.withOr` and for the bounded checker on `VerifiedEnv.standard`; the
   standard declarative result assumes typed Eq/Acc index agreement. In the fixed
   `stdAtoms` evaluator two raw `Eq.rec` steps have equivalent sources but inequivalent
   reducts: semantic application chains alone do not enforce index agreement.
   Models with semantic iota (including `withOr`) extend across closed monomorphic
   bounded definitions/theorems (zero level/effect parameters, `MonoBody`, `ExtensionScope`).
   Unrestricted `Typing.HasType` consistency for `withOr` assumes a `CarneiroTower`.

Uses ONLY Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) —
zero custom axioms, zero `sorry`. All 12 core `DaoliUCIC` modules remain strictly `[]`. -/

namespace DaoliUCIC.CarneiroSoundness

open AczelV AczelConsistency AczelBoundedUniverses ClassicalConsistency

universe u

abbrev Val := AczelV.{3}

/-! ### 1. Three-element proof witness `star`, `cPropU`, and `HGood` -/

def v0At : AczelV.{u} := empty
def v1At : AczelV.{u} := singleton v0At
def v2At : AczelV.{u} := singleton v1At
def starAt : AczelV.{u} := insert v2At (upair v0At v1At)
def vTrueAt : AczelV.{u} := singleton starAt
def cPropUAt : AczelV.{u} := upair empty vTrueAt

abbrev v0 : Val := v0At.{3}
abbrev v1 : Val := v1At.{3}
abbrev v2 : Val := v2At.{3}
abbrev star : Val := starAt.{3}
abbrev vTrue : Val := vTrueAt.{3}
abbrev cPropU : Val := cPropUAt.{3}

def cPropAt (P : Prop) : AczelV.{u} :=
  AczelV.mk (ULift.{u} (PLift P)) (fun _ => starAt)

abbrev cProp (P : Prop) : Val := cPropAt.{3} P

theorem mem_starAt_iff {x : AczelV.{u}} :
    x ∈v starAt ↔ x ≈v v2At ∨ x ≈v v0At ∨ x ≈v v1At :=
  mem_insert_iff.trans (or_congr_right mem_upair_iff)

theorem v0At_mem_starAt : (v0At : AczelV.{u}) ∈v starAt :=
  mem_starAt_iff.mpr (.inr (.inl (equiv_refl _)))

theorem v1At_mem_starAt : (v1At : AczelV.{u}) ∈v starAt :=
  mem_starAt_iff.mpr (.inr (.inr (equiv_refl _)))

theorem v2At_mem_starAt : (v2At : AczelV.{u}) ∈v starAt :=
  mem_starAt_iff.mpr (.inl (equiv_refl _))

theorem v0At_not_equiv_v1At : ¬ (v0At : AczelV.{u}) ≈v v1At :=
  empty_not_equiv_singleton

theorem v0At_not_equiv_v2At : ¬ (v0At : AczelV.{u}) ≈v v2At := by
  intro h
  exact not_mem_empty v1At ((mem_congr_right h).mpr (mem_singleton_iff.mpr (equiv_refl _)))

theorem v1At_not_equiv_v2At : ¬ (v1At : AczelV.{u}) ≈v v2At :=
  fun h => v0At_not_equiv_v1At (singleton_equiv_iff.mp h)

theorem empty_not_equiv_starAt : ¬ (empty : AczelV.{u}) ≈v starAt := by
  intro h
  exact not_mem_empty v0At ((mem_congr_right h).mpr v0At_mem_starAt)

theorem starAt_not_equiv_empty : ¬ (starAt : AczelV.{u}) ≈v empty :=
  fun h => empty_not_equiv_starAt (equiv_symm h)

theorem singleton_not_equiv_starAt (a : AczelV.{u}) : ¬ singleton a ≈v starAt := by
  intro h
  have h0 : v0At ≈v a := mem_singleton_iff.mp ((mem_congr_right h).mpr v0At_mem_starAt)
  have h1 : v1At ≈v a := mem_singleton_iff.mp ((mem_congr_right h).mpr v1At_mem_starAt)
  exact v0At_not_equiv_v1At (equiv_trans h0 (equiv_symm h1))

theorem upair_not_equiv_starAt (a b : AczelV.{u}) : ¬ upair a b ≈v starAt := by
  intro h
  have h0 := mem_upair_iff.mp ((mem_congr_right h).mpr v0At_mem_starAt)
  have h1 := mem_upair_iff.mp ((mem_congr_right h).mpr v1At_mem_starAt)
  have h2 := mem_upair_iff.mp ((mem_congr_right h).mpr v2At_mem_starAt)
  cases h0 with
  | inl h0a =>
    cases h1 with
    | inl h1a => exact v0At_not_equiv_v1At (equiv_trans h0a (equiv_symm h1a))
    | inr h1b =>
      cases h2 with
      | inl h2a => exact v0At_not_equiv_v2At (equiv_trans h0a (equiv_symm h2a))
      | inr h2b => exact v1At_not_equiv_v2At (equiv_trans h1b (equiv_symm h2b))
  | inr h0b =>
    cases h1 with
    | inl h1a =>
      cases h2 with
      | inl h2a => exact v1At_not_equiv_v2At (equiv_trans h1a (equiv_symm h2a))
      | inr h2b => exact v0At_not_equiv_v2At (equiv_trans h0b (equiv_symm h2b))
    | inr h1b => exact v0At_not_equiv_v1At (equiv_trans h0b (equiv_symm h1b))

theorem pair_not_equiv_starAt (a b : AczelV.{u}) : ¬ pair a b ≈v starAt :=
  upair_not_equiv_starAt _ _

theorem vTrueAt_not_equiv_starAt : ¬ (vTrueAt : AczelV.{u}) ≈v starAt :=
  singleton_not_equiv_starAt _

theorem cPropUAt_not_equiv_starAt : ¬ (cPropUAt : AczelV.{u}) ≈v starAt :=
  upair_not_equiv_starAt _ _

theorem mem_cPropAt_iff {x : AczelV.{u}} {P : Prop} :
    x ∈v cPropAt P ↔ x ≈v starAt ∧ P := by
  constructor
  · intro ⟨h, hx⟩; exact ⟨hx, h.down.down⟩
  · intro ⟨hx, hp⟩; exact ⟨⟨⟨hp⟩⟩, hx⟩

theorem cPropAt_equiv_iff {P Q : Prop} : cPropAt.{u} P ≈v cPropAt.{u} Q ↔ (P ↔ Q) := by
  constructor
  · intro h
    constructor
    · intro hp
      exact (mem_cPropAt_iff.mp ((mem_congr_right h).mp (mem_cPropAt_iff.mpr ⟨equiv_refl _, hp⟩))).2
    · intro hq
      exact (mem_cPropAt_iff.mp ((mem_congr_right h).mpr (mem_cPropAt_iff.mpr ⟨equiv_refl _, hq⟩))).2
  · intro hpq
    exact ext.mp (fun _ => mem_cPropAt_iff.trans
      ((Iff.intro (fun ⟨hx, hp⟩ => ⟨hx, hpq.mp hp⟩) (fun ⟨hx, hq⟩ => ⟨hx, hpq.mpr hq⟩)).trans
        mem_cPropAt_iff.symm))

theorem cPropAt_false : cPropAt.{u} False ≈v empty :=
  ext.mp (fun _ => ⟨fun h => (mem_cPropAt_iff.mp h).2.elim, fun h => (not_mem_empty _ h).elim⟩)

theorem cPropAt_true : cPropAt.{u} True ≈v vTrueAt :=
  ext.mp (fun _ => mem_cPropAt_iff.trans
    ((Iff.intro (fun h => h.1) (fun h => ⟨h, True.intro⟩)).trans mem_singleton_iff.symm))

theorem mem_cPropUAt_iff {X : AczelV.{u}} :
    X ∈v cPropUAt ↔ X ≈v empty ∨ X ≈v vTrueAt := mem_upair_iff

theorem cPropAt_mem_cPropUAt (P : Prop) : cPropAt.{u} P ∈v cPropUAt := by
  apply mem_cPropUAt_iff.mpr
  cases Classical.em P with
  | inl hp =>
    exact .inr (equiv_trans (cPropAt_equiv_iff.mpr ⟨fun _ => True.intro, fun _ => hp⟩) cPropAt_true)
  | inr hnp =>
    exact .inl (equiv_trans (cPropAt_equiv_iff.mpr ⟨hnp, False.elim⟩) cPropAt_false)

theorem cPropAt_mem_iff_star {X : AczelV.{u}} (hX : X ∈v cPropUAt) {v : AczelV.{u}} :
    v ∈v X → v ≈v starAt ∧ starAt ∈v X := by
  intro hv
  cases mem_cPropUAt_iff.mp hX with
  | inl h0 => exact (not_mem_empty _ ((mem_congr_right h0).mp hv)).elim
  | inr h1 =>
    have hs : v ≈v starAt := mem_singleton_iff.mp ((mem_congr_right h1).mp hv)
    exact ⟨hs, (mem_congr_left hs).mp hv⟩

theorem mem_cPropU_of_star {X : AczelV.{u}} (hX : X ∈v cPropUAt) (hs : starAt ∈v X) :
    X ≈v vTrueAt := by
  cases mem_cPropUAt_iff.mp hX with
  | inl h0 => exact (not_mem_empty _ ((mem_congr_right h0).mp hs)).elim
  | inr h1 => exact h1

def StarFree (X : AczelV.{u}) : Prop := ¬ (starAt ∈v X)

def GoodVal (X : AczelV.{u}) : Prop := X ∈v cPropUAt ∨ StarFree X

theorem starFree_congr {X Y : AczelV.{u}} (h : X ≈v Y) : StarFree X ↔ StarFree Y :=
  not_congr (mem_congr_right h)

theorem goodVal_congr {X Y : AczelV.{u}} (h : X ≈v Y) : GoodVal X ↔ GoodVal Y :=
  or_congr (mem_congr_left h) (starFree_congr h)

theorem starFree_empty : StarFree (empty : AczelV.{u}) := not_mem_empty _

theorem starFree_v1At : StarFree (v1At : AczelV.{u}) := fun h =>
  starAt_not_equiv_empty (mem_singleton_iff.mp h)

theorem starFree_v2At : StarFree (v2At : AczelV.{u}) := fun h =>
  singleton_not_equiv_starAt v0At (equiv_symm (mem_singleton_iff.mp h))

theorem starFree_starAt : StarFree (starAt : AczelV.{u}) := not_mem_self _

theorem starFree_cPropUAt : StarFree (cPropUAt : AczelV.{u}) := by
  intro h
  cases mem_cPropUAt_iff.mp h with
  | inl h0 => exact starAt_not_equiv_empty h0
  | inr h1 => exact vTrueAt_not_equiv_starAt (equiv_symm h1)

theorem vTrueAt_not_mem_starAt : ¬ (vTrueAt : AczelV.{u}) ∈v starAt := by
  intro h
  have hs : starAt ∈v vTrueAt := mem_singleton_iff.mpr (equiv_refl _)
  cases mem_starAt_iff.mp h with
  | inl h2 => exact starFree_v2At ((mem_congr_right h2).mp hs)
  | inr h01 =>
    cases h01 with
    | inl h0 => exact starFree_empty ((mem_congr_right h0).mp hs)
    | inr h1 => exact starFree_v1At ((mem_congr_right h1).mp hs)

theorem starFree_pair (a b : AczelV.{u}) : StarFree (pair a b) := by
  intro h
  cases mem_upair_iff.mp h with
  | inl h1 => exact singleton_not_equiv_starAt a (equiv_symm h1)
  | inr h2 => exact upair_not_equiv_starAt a b (equiv_symm h2)

theorem starFree_piSet {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (he : FamilyExt A B) : StarFree (piSet A B) := by
  intro h
  have fg := (mem_piSet_iff he).mp h
  obtain ⟨x, y, _, _, hp⟩ := fg.edges empty v0At_mem_starAt
  exact AczelModelBoundary.pair_not_equiv_empty x y (equiv_symm hp)

/-- Hereditarily good sets: every transitive member is either in `cPropU` or `StarFree`. -/
def HGood : AczelV.{u} → Prop
  | .mk I f => GoodVal (.mk I f) ∧ ∀ i : I, HGood (f i)

theorem hGood_good {X : AczelV.{u}} (h : HGood X) : GoodVal X := by
  cases X; exact h.1

theorem hGood_congr {X Y : AczelV.{u}} (h : X ≈v Y) : HGood X ↔ HGood Y := by
  induction X generalizing Y with
  | mk I f ih =>
    cases Y with
    | mk J g =>
      constructor
      · intro ⟨hg, hc⟩
        refine ⟨(goodVal_congr h).mp hg, fun j => ?_⟩
        obtain ⟨i, hi⟩ := h.2 j
        exact (ih i hi).mp (hc i)
      · intro ⟨hg, hc⟩
        refine ⟨(goodVal_congr h).mpr hg, fun i => ?_⟩
        obtain ⟨j, hj⟩ := h.1 i
        exact (ih i hj).mpr (hc j)

theorem hGood_mem {X x : AczelV.{u}} (hX : HGood X) (hx : x ∈v X) : HGood x := by
  cases X with
  | mk I f =>
    obtain ⟨i, hi⟩ := hx
    exact (hGood_congr hi).mpr (hX.2 i)

theorem hGood_intro {X : AczelV.{u}} (hg : GoodVal X) (hc : ∀ x, x ∈v X → HGood x) :
    HGood X := by
  cases X with
  | mk I f => exact ⟨hg, fun i => hc (f i) (mem_child (.mk I f) i)⟩

theorem hGood_empty : HGood (empty : AczelV.{u}) :=
  hGood_intro (.inr starFree_empty) (fun _ h => (not_mem_empty _ h).elim)

theorem hGood_singleton {x : AczelV.{u}} (hx : HGood x) : HGood (singleton x) := by
  apply hGood_intro
  · cases Classical.em (x ≈v starAt) with
    | inl hs => exact .inl (mem_cPropUAt_iff.mpr (.inr (singleton_equiv_iff.mpr hs)))
    | inr hns => exact .inr (fun h => hns (equiv_symm (mem_singleton_iff.mp h)))
  · intro z hz
    exact (hGood_congr (mem_singleton_iff.mp hz)).mpr hx

theorem hGood_v1At : HGood (v1At : AczelV.{u}) := hGood_singleton hGood_empty
theorem hGood_v2At : HGood (v2At : AczelV.{u}) := hGood_singleton hGood_v1At

theorem hGood_upair {x y : AczelV.{u}} (hx : HGood x) (hy : HGood y)
    (hnx : ¬ x ≈v starAt) (hny : ¬ y ≈v starAt) : HGood (upair x y) := by
  apply hGood_intro
  · refine .inr (fun h => ?_)
    cases mem_upair_iff.mp h with
    | inl h1 => exact hnx (equiv_symm h1)
    | inr h2 => exact hny (equiv_symm h2)
  · intro z hz
    cases mem_upair_iff.mp hz with
    | inl h1 => exact (hGood_congr h1).mpr hx
    | inr h2 => exact (hGood_congr h2).mpr hy

theorem hGood_starAt : HGood (starAt : AczelV.{u}) := by
  apply hGood_intro (.inr starFree_starAt)
  intro z hz
  cases mem_starAt_iff.mp hz with
  | inl h2 => exact (hGood_congr h2).mpr hGood_v2At
  | inr h01 =>
    cases h01 with
    | inl h0 => exact (hGood_congr h0).mpr hGood_empty
    | inr h1 => exact (hGood_congr h1).mpr hGood_v1At

theorem hGood_vTrueAt : HGood (vTrueAt : AczelV.{u}) := hGood_singleton hGood_starAt

theorem hGood_cPropAt (P : Prop) : HGood (cPropAt.{u} P) :=
  hGood_intro (.inl (cPropAt_mem_cPropUAt P))
    (fun _ hx => (hGood_congr (mem_cPropAt_iff.mp hx).1).mpr hGood_starAt)

theorem hGood_cPropUAt : HGood (cPropUAt : AczelV.{u}) :=
  hGood_upair hGood_empty hGood_vTrueAt empty_not_equiv_starAt vTrueAt_not_equiv_starAt

theorem hGood_cPair {x y : AczelV.{u}} (hx : HGood x) (hy : HGood y) :
    HGood (pair (singleton x) (singleton y)) :=
  hGood_upair (hGood_singleton (hGood_singleton hx))
    (hGood_upair (hGood_singleton hx) (hGood_singleton hy)
      (singleton_not_equiv_starAt x) (singleton_not_equiv_starAt y))
    (singleton_not_equiv_starAt _) (upair_not_equiv_starAt _ _)

def IsHGoodType (X : AczelV.{u}) : Prop := HGood X ∧ ¬ (X ≈v starAt)

theorem isHGoodType_congr {X Y : AczelV.{u}} (h : X ≈v Y) :
    IsHGoodType X ↔ IsHGoodType Y :=
  and_congr (hGood_congr h)
    ⟨fun hx hy => hx (equiv_trans h hy), fun hy hx => hy (equiv_trans (equiv_symm h) hx)⟩

theorem isHGoodType_of_cPropU {X : AczelV.{u}} (h : X ∈v cPropUAt) : IsHGoodType X := by
  cases mem_cPropUAt_iff.mp h with
  | inl h0 => exact ⟨(hGood_congr h0).mpr hGood_empty,
      fun hs => empty_not_equiv_starAt (equiv_trans (equiv_symm h0) hs)⟩
  | inr h1 => exact ⟨(hGood_congr h1).mpr hGood_vTrueAt,
      fun hs => vTrueAt_not_equiv_starAt (equiv_trans (equiv_symm h1) hs)⟩

theorem isHGoodType_cPropUAt : IsHGoodType (cPropUAt : AczelV.{u}) :=
  ⟨hGood_cPropUAt, cPropUAt_not_equiv_starAt⟩

/-! ### 2. Lifting invariance and filtered universe hierarchy `cSort 0..3` -/

theorem liftV_insert (a s : AczelV.{u}) : liftV (insert a s) ≈v insert (liftV a) (liftV s) := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw, he⟩ := mem_liftV_iff.mp hz
    cases mem_insert_iff.mp hw with
    | inl ha => exact mem_insert_iff.mpr (.inl (equiv_trans he (liftV_equiv_iff.mpr ha)))
    | inr hs => exact mem_insert_iff.mpr (.inr ((mem_congr_left he).mpr (liftV_mem_iff.mpr hs)))
  · intro hz
    cases mem_insert_iff.mp hz with
    | inl ha => exact mem_liftV_iff.mpr ⟨a, mem_insert_iff.mpr (.inl (equiv_refl _)), ha⟩
    | inr hs =>
      obtain ⟨w, hw, he⟩ := mem_liftV_iff.mp hs
      exact mem_liftV_iff.mpr ⟨w, mem_insert_iff.mpr (.inr hw), he⟩

theorem liftV_v1At : liftV (v1At.{u}) ≈v v1At.{u+1} :=
  equiv_trans (liftV_singleton _) (singleton_equiv_iff.mpr liftV_empty)

theorem liftV_v2At : liftV (v2At.{u}) ≈v v2At.{u+1} :=
  equiv_trans (liftV_singleton _) (singleton_equiv_iff.mpr liftV_v1At)

theorem liftV_starAt : liftV (starAt.{u}) ≈v starAt.{u+1} := by
  unfold starAt
  apply equiv_trans (liftV_insert _ _)
  apply ext.mp
  intro z
  refine mem_insert_iff.trans (or_congr ?_ ?_ |>.trans mem_insert_iff.symm)
  · exact ⟨fun h => equiv_trans h liftV_v2At, fun h => equiv_trans h (equiv_symm liftV_v2At)⟩
  · exact mem_congr_right (equiv_trans (liftV_upair _ _) (upair_congr liftV_empty liftV_v1At))

theorem liftV_vTrueAt : liftV (vTrueAt.{u}) ≈v vTrueAt.{u+1} :=
  equiv_trans (liftV_singleton _) (singleton_equiv_iff.mpr liftV_starAt)

theorem liftV_cPropUAt : liftV (cPropUAt.{u}) ≈v cPropUAt.{u+1} :=
  equiv_trans (liftV_upair _ _) (upair_congr liftV_empty liftV_vTrueAt)

theorem liftV_mem_cPropUAt_iff {X : AczelV.{u}} :
    liftV X ∈v cPropUAt.{u+1} ↔ X ∈v cPropUAt.{u} :=
  (mem_congr_right (equiv_symm liftV_cPropUAt)).trans liftV_mem_iff

theorem liftV_starFree_iff {X : AczelV.{u}} : StarFree (liftV X) ↔ StarFree X := by
  constructor
  · intro h hs; exact h ((mem_congr_left liftV_starAt).mp (liftV_mem_iff.mpr hs))
  · intro h hs; exact h (liftV_mem_iff.mp ((mem_congr_left liftV_starAt).mpr hs))

theorem liftV_hGood_iff {X : AczelV.{u}} : HGood (liftV X) ↔ HGood X := by
  induction X with
  | mk I f ih =>
    constructor
    · intro ⟨hg, hc⟩
      refine ⟨?_, fun i => (ih i).mp (hc ⟨i⟩)⟩
      cases hg with
      | inl hp => exact .inl (liftV_mem_cPropUAt_iff.mp hp)
      | inr hs => exact .inr (liftV_starFree_iff.mp hs)
    · intro ⟨hg, hc⟩
      refine ⟨?_, fun i => (ih i.down).mpr (hc i.down)⟩
      cases hg with
      | inl hp => exact .inl (liftV_mem_cPropUAt_iff.mpr hp)
      | inr hs => exact .inr (liftV_starFree_iff.mpr hs)

theorem liftV_isHGoodType_iff {X : AczelV.{u}} : IsHGoodType (liftV X) ↔ IsHGoodType X :=
  and_congr liftV_hGood_iff
    ⟨fun h hx => h (equiv_trans (liftV_equiv_iff.mpr hx) liftV_starAt),
     fun h hx => h (liftV_equiv_iff.mp (equiv_trans hx (equiv_symm liftV_starAt)))⟩

def filterV (P : AczelV.{u} → Prop) (S : AczelV.{u}) : AczelV.{u} :=
  AczelV.mk { i : S.Index // P (S.child i) } (fun p => S.child p.val)

theorem mem_filterV_iff {P : AczelV.{u} → Prop}
    (hP : ∀ x y, x ≈v y → (P x ↔ P y)) {x S : AczelV.{u}} :
    x ∈v filterV P S ↔ x ∈v S ∧ P x := by
  constructor
  · intro ⟨i, hi⟩
    exact ⟨mem_iff.mpr ⟨i.val, hi⟩, (hP _ _ hi).mpr i.property⟩
  · intro ⟨hx, hp⟩
    obtain ⟨i, hi⟩ := mem_iff.mp hx
    exact ⟨⟨i, (hP _ _ hi).mp hp⟩, hi⟩

theorem liftV_filterV {P : AczelV.{u} → Prop} {Q : AczelV.{u+1} → Prop}
    (hP : ∀ x y, x ≈v y → (P x ↔ P y)) (hQ : ∀ x y, x ≈v y → (Q x ↔ Q y))
    (hPQ : ∀ a, Q (liftV a) ↔ P a) (S : AczelV.{u}) :
    liftV (filterV P S) ≈v filterV Q (liftV S) := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw, he⟩ := mem_liftV_iff.mp hz
    obtain ⟨hws, hwp⟩ := (mem_filterV_iff hP).mp hw
    exact (mem_filterV_iff hQ).mpr
      ⟨(mem_congr_left he).mpr (liftV_mem_iff.mpr hws), (hQ _ _ he).mpr ((hPQ w).mpr hwp)⟩
  · intro hz
    obtain ⟨hzs, hzq⟩ := (mem_filterV_iff hQ).mp hz
    obtain ⟨w, hws, he⟩ := mem_liftV_iff.mp hzs
    have hwp := (hPQ w).mp ((hQ _ _ he).mp hzq)
    exact mem_liftV_iff.mpr ⟨w, (mem_filterV_iff hP).mpr ⟨hws, hwp⟩, he⟩

def cSort0 : Val := cPropU
def cSort1 : Val := filterV IsHGoodType sort1
def cSort2 : Val := filterV IsHGoodType sort2
def cSort3 : Val := filterV IsHGoodType sort3

def cSort (n : Nat) : Val :=
  match n with
  | 0 => cSort0
  | 1 => cSort1
  | 2 => cSort2
  | _ + 3 => cSort3

theorem mem_cSort1_iff {X : Val} : X ∈v cSort1 ↔ X ∈v sort1 ∧ IsHGoodType X :=
  mem_filterV_iff (fun _ _ => isHGoodType_congr)

theorem mem_cSort2_iff {X : Val} : X ∈v cSort2 ↔ X ∈v sort2 ∧ IsHGoodType X :=
  mem_filterV_iff (fun _ _ => isHGoodType_congr)

theorem mem_cSort3_iff {X : Val} : X ∈v cSort3 ↔ X ∈v sort3 ∧ IsHGoodType X :=
  mem_filterV_iff (fun _ _ => isHGoodType_congr)

theorem cSort_mem_isHGoodType {n : Nat} {X : Val} (h : X ∈v cSort n) : IsHGoodType X := by
  cases n with
  | zero => exact isHGoodType_of_cPropU h
  | succ n =>
    cases n with
    | zero => exact (mem_cSort1_iff.mp h).2
    | succ n =>
      cases n with
      | zero => exact (mem_cSort2_iff.mp h).2
      | succ _ => exact (mem_cSort3_iff.mp h).2

theorem cPropU_mem_sort1 : cPropU ∈v sort1 := by
  have h0 : liftV (liftV (liftV (cPropUAt.{0}))) ≈v cPropU :=
    equiv_trans (liftV_equiv_iff.mpr (equiv_trans (liftV_equiv_iff.mpr liftV_cPropUAt) liftV_cPropUAt))
      liftV_cPropUAt
  exact (mem_congr_left h0).mp (liftV_mem_iff.mpr (liftV_mem_iff.mpr (liftV_mem_typeU _)))

theorem vTrue_mem_sort1 : vTrue ∈v sort1 :=
  Plane1Closure.sort1_transitive (mem_cPropUAt_iff.mpr (.inr (equiv_refl _))) cPropU_mem_sort1

theorem empty_mem_sort1 : (empty : Val) ∈v sort1 :=
  Plane1Closure.sort1_transitive (mem_cPropUAt_iff.mpr (.inl (equiv_refl _))) cPropU_mem_sort1

theorem cSort0_sub_cSort1 {X : Val} (h : X ∈v cSort0) : X ∈v cSort1 :=
  mem_cSort1_iff.mpr ⟨Plane1Closure.sort1_transitive h cPropU_mem_sort1, isHGoodType_of_cPropU h⟩

theorem cSort1_sub_cSort2 {X : Val} (h : X ∈v cSort1) : X ∈v cSort2 :=
  mem_cSort2_iff.mpr
    ⟨Plane1Closure.sortVal_cumulative ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      (mem_cSort1_iff.mp h).1, (mem_cSort1_iff.mp h).2⟩

theorem cSort2_sub_cSort3 {X : Val} (h : X ∈v cSort2) : X ∈v cSort3 :=
  mem_cSort3_iff.mpr
    ⟨Plane1Closure.sortVal_cumulative ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
      (mem_cSort2_iff.mp h).1, (mem_cSort2_iff.mp h).2⟩

theorem cSort_cumulative {m n : Nat} (hmn : m ≤ n) {X : Val} (h : X ∈v cSort m) :
    X ∈v cSort n := by
  induction hmn with
  | refl => exact h
  | step hle ih =>
    rename_i k
    cases k with
    | zero => exact cSort0_sub_cSort1 ih
    | succ k =>
      cases k with
      | zero => exact cSort1_sub_cSort2 ih
      | succ k =>
        cases k with
        | zero => exact cSort2_sub_cSort3 ih
        | succ _ => exact ih

theorem isHGoodType_cSort (n : Nat) : IsHGoodType (cSort n) := by
  have hv : vTrue ∈v cSort n :=
    cSort_cumulative (Nat.zero_le n) (mem_cPropUAt_iff.mpr (.inr (equiv_refl _)))
  refine ⟨hGood_intro (.inr fun hs => (cSort_mem_isHGoodType hs).2 (equiv_refl _))
    (fun x hx => (cSort_mem_isHGoodType hx).1), ?_⟩
  intro h
  exact vTrueAt_not_mem_starAt ((mem_congr_right h).mp hv)

theorem cSort0_mem_cSort1 : cSort0 ∈v cSort1 :=
  mem_cSort1_iff.mpr ⟨cPropU_mem_sort1, isHGoodType_cPropUAt⟩

theorem cSort1_mem_cSort2 : cSort1 ∈v cSort2 := by
  refine mem_cSort2_iff.mpr ⟨?_, isHGoodType_cSort 1⟩
  have h1 : liftV (filterV IsHGoodType (typeU : AczelV.{1})) ≈v
      filterV IsHGoodType (liftV (typeU : AczelV.{1})) :=
    liftV_filterV (fun _ _ => isHGoodType_congr) (fun _ _ => isHGoodType_congr)
      (fun _ => liftV_isHGoodType_iff) _
  have h2 : liftV (liftV (filterV IsHGoodType (typeU : AczelV.{1}))) ≈v cSort1 :=
    equiv_trans (liftV_equiv_iff.mpr h1)
      (liftV_filterV (fun _ _ => isHGoodType_congr) (fun _ _ => isHGoodType_congr)
        (fun _ => liftV_isHGoodType_iff) _)
  exact (mem_congr_left h2).mp (liftV_mem_iff.mpr (liftV_mem_typeU _))

theorem cSort2_mem_cSort3 : cSort2 ∈v cSort3 := by
  refine mem_cSort3_iff.mpr ⟨?_, isHGoodType_cSort 2⟩
  have h1 : liftV (filterV IsHGoodType (typeU : AczelV.{2})) ≈v cSort2 :=
    liftV_filterV (fun _ _ => isHGoodType_congr) (fun _ _ => isHGoodType_congr)
      (fun _ => liftV_isHGoodType_iff) _
  exact (mem_congr_left h1).mp (liftV_mem_typeU _)

theorem cSort_mem_succ {n : Nat} (hn : n ≤ 2) : cSort n ∈v cSort (n + 1) := by
  cases n with
  | zero => exact cSort0_mem_cSort1
  | succ n =>
    cases n with
    | zero => exact cSort1_mem_cSort2
    | succ n =>
      cases n with
      | zero => exact cSort2_mem_cSort3
      | succ k => exact (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn))).elim

/-! ### 3. Singleton-wrapped graphs (`cPiSet`, `cMapGraph`, `cReadGraph`) and `cPi`/`cLam`/`cApp` -/

def wrapSingle (A : AczelV.{u}) : AczelV.{u} :=
  AczelV.mk A.Index (fun i => singleton (A.child i))

def unionV (S : AczelV.{u}) : AczelV.{u} :=
  AczelV.mk ((i : S.Index) × (S.child i).Index) (fun p => (S.child p.1).child p.2)

theorem mem_wrapSingle_iff {z A : AczelV.{u}} :
    z ∈v wrapSingle A ↔ ∃ x, x ∈v A ∧ z ≈v singleton x := by
  constructor
  · intro ⟨i, hi⟩; exact ⟨A.child i, mem_child A i, hi⟩
  · intro ⟨x, hx, he⟩
    obtain ⟨i, hi⟩ := mem_iff.mp hx
    exact ⟨i, equiv_trans he (singleton_equiv_iff.mpr hi)⟩

theorem wrapSingle_congr {A B : AczelV.{u}} (h : A ≈v B) : wrapSingle A ≈v wrapSingle B := by
  apply ext.mp
  intro z
  exact mem_wrapSingle_iff.trans
    ((Iff.intro
      (fun ⟨x, hx, he⟩ => ⟨x, (mem_congr_right h).mp hx, he⟩)
      (fun ⟨x, hx, he⟩ => ⟨x, (mem_congr_right h).mpr hx, he⟩)).trans mem_wrapSingle_iff.symm)

theorem liftV_wrapSingle (A : AczelV.{u}) : liftV (wrapSingle A) ≈v wrapSingle (liftV A) := by
  cases A with
  | mk I f => exact ⟨fun i => ⟨i, liftV_singleton (f i.down)⟩,
      fun i => ⟨i, liftV_singleton (f i.down)⟩⟩

theorem wrapSingle_small_typeU {A : AczelV.{u+1}} (h : A ∈v typeU) : wrapSingle A ∈v typeU := by
  obtain ⟨a, ha⟩ := mem_typeU_iff.mp h
  exact mem_typeU_iff.mpr ⟨wrapSingle a, equiv_trans (wrapSingle_congr ha) (equiv_symm (liftV_wrapSingle a))⟩

theorem wrapSingle_small_lift {U : AczelV.{u}} (h : ∀ a, a ∈v U → wrapSingle a ∈v U)
    {A : AczelV.{u+1}} (hA : A ∈v liftV U) : wrapSingle A ∈v liftV U := by
  obtain ⟨a, ha, he⟩ := mem_liftV_iff.mp hA
  exact mem_liftV_iff.mpr ⟨wrapSingle a, h a ha,
    equiv_trans (wrapSingle_congr he) (equiv_symm (liftV_wrapSingle a))⟩

theorem wrapSingle_small_sortVal (k : Fin 4) (hk : k.val ≠ 0) {A : Val}
    (hA : A ∈v sortVal k) : wrapSingle A ∈v sortVal k := by
  match k with
  | ⟨0, _⟩ => exact (hk rfl).elim
  | ⟨1, _⟩ => exact wrapSingle_small_lift (fun _ => wrapSingle_small_lift (fun _ => wrapSingle_small_typeU)) hA
  | ⟨2, _⟩ => exact wrapSingle_small_lift (fun _ => wrapSingle_small_typeU) hA
  | ⟨3, _⟩ => exact wrapSingle_small_typeU hA
  | ⟨n+4, hn⟩ =>
    exact (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn))))).elim

theorem mem_unionV_iff {x S : AczelV.{u}} :
    x ∈v unionV S ↔ ∃ y, y ∈v S ∧ x ∈v y := by
  constructor
  · intro ⟨⟨i, j⟩, he⟩; exact ⟨S.child i, mem_child S i, mem_iff.mpr ⟨j, he⟩⟩
  · intro ⟨y, hy, hx⟩
    obtain ⟨i, hi⟩ := mem_iff.mp hy
    obtain ⟨j, hj⟩ := mem_iff.mp ((mem_congr_right hi).mp hx)
    exact ⟨⟨i, j⟩, hj⟩

theorem unionV_congr {S T : AczelV.{u}} (h : S ≈v T) : unionV S ≈v unionV T := by
  apply ext.mp
  intro x
  exact mem_unionV_iff.trans
    ((Iff.intro
      (fun ⟨y, hy, hx⟩ => ⟨y, (mem_congr_right h).mp hy, hx⟩)
      (fun ⟨y, hy, hx⟩ => ⟨y, (mem_congr_right h).mpr hy, hx⟩)).trans mem_unionV_iff.symm)

theorem unionV_singleton (x : AczelV.{u}) : unionV (singleton x) ≈v x := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := mem_unionV_iff.mp hz
    exact (mem_congr_right (mem_singleton_iff.mp hy)).mp hzy
  · intro hz
    exact mem_unionV_iff.mpr ⟨x, mem_singleton_iff.mpr (equiv_refl _), hz⟩

def cPiSet (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}) : AczelV.{u} :=
  piSet (wrapSingle A) (fun sx => wrapSingle (B (unionV sx)))

theorem cPiSet_familyExt {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}} (extB : FamilyExt A B) :
    FamilyExt (wrapSingle A) (fun sx => wrapSingle (B (unionV sx))) := by
  intro sx sy hsx hsy hxy
  obtain ⟨x, hx, hxe⟩ := mem_wrapSingle_iff.mp hsx
  obtain ⟨y, hy, hye⟩ := mem_wrapSingle_iff.mp hsy
  have hux : unionV sx ≈v x := equiv_trans (unionV_congr hxe) (unionV_singleton x)
  have huy : unionV sy ≈v y := equiv_trans (unionV_congr hye) (unionV_singleton y)
  have h1 := extB (unionV sx) (unionV sy) ((mem_congr_left hux).mpr hx)
    ((mem_congr_left huy).mpr hy) (unionV_congr hxy)
  exact wrapSingle_congr h1

theorem cPiSet_congr {A A' : AczelV.{u}} {B B' : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (extB' : FamilyExt A' B')
    (hA : A ≈v A') (hB : ∀ x, x ∈v A → B x ≈v B' x) :
    cPiSet A B ≈v cPiSet A' B' := by
  apply piSet_congr (cPiSet_familyExt extB) (cPiSet_familyExt extB') (wrapSingle_congr hA)
  intro sx hsx
  obtain ⟨x, hx, hxe⟩ := mem_wrapSingle_iff.mp hsx
  have hux : unionV sx ≈v x := equiv_trans (unionV_congr hxe) (unionV_singleton x)
  exact wrapSingle_congr (hB (unionV sx) ((mem_congr_left hux).mpr hx))

theorem cPiSet_hGood {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (hA : HGood A) (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → HGood (B x)) :
    HGood (cPiSet A B) := by
  have extW := cPiSet_familyExt extB
  apply hGood_intro (.inr (starFree_piSet extW))
  intro f hf
  have fg := (mem_piSet_iff extW).mp hf
  apply hGood_intro
  · refine .inr (fun hs => ?_)
    obtain ⟨sx, sy, _, _, hp⟩ := fg.edges starAt hs
    exact pair_not_equiv_starAt sx sy (equiv_symm hp)
  · intro z hz
    obtain ⟨sx, sy, hsx, hsy, hp⟩ := fg.edges z hz
    obtain ⟨x, hx, hxe⟩ := mem_wrapSingle_iff.mp hsx
    obtain ⟨y, hy, hye⟩ := mem_wrapSingle_iff.mp hsy
    have hux : unionV sx ≈v x := equiv_trans (unionV_congr hxe) (unionV_singleton x)
    have hBx : HGood (B (unionV sx)) := hB _ ((mem_congr_left hux).mpr hx)
    have hyGood : HGood y := hGood_mem hBx hy
    have hp' : z ≈v pair (singleton x) (singleton y) :=
      equiv_trans hp (pair_equiv_iff.mpr ⟨hxe, hye⟩)
    exact (hGood_congr hp').mpr (hGood_cPair (hGood_mem hA hx) hyGood)

theorem cPiSet_not_equiv_starAt {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (hne : ∃ x, x ∈v A) : ¬ cPiSet A B ≈v starAt := by
  intro h
  have h0 : empty ∈v cPiSet A B := (mem_congr_right h).mpr v0At_mem_starAt
  have fg := (mem_piSet_iff (cPiSet_familyExt extB)).mp h0
  obtain ⟨x, hx⟩ := hne
  obtain ⟨sy, hsy⟩ := fg.total (singleton x) (mem_wrapSingle_iff.mpr ⟨x, hx, equiv_refl _⟩)
  exact not_mem_empty _ hsy

def ExtOn (A : AczelV.{u}) (f : AczelV.{u} → AczelV.{u}) : Prop :=
  ∀ x y, x ∈v A → y ∈v A → x ≈v y → f x ≈v f y

def cMapGraph (A : AczelV.{u}) (f : AczelV.{u} → AczelV.{u}) : AczelV.{u} :=
  AczelV.mk A.Index (fun i => pair (singleton (A.child i)) (singleton (f (A.child i))))

theorem mem_cMapGraph_iff {A z : AczelV.{u}} {f : AczelV.{u} → AczelV.{u}}
    (ef : ExtOn A f) :
    z ∈v cMapGraph A f ↔ ∃ x, x ∈v A ∧ z ≈v pair (singleton x) (singleton (f x)) := by
  constructor
  · intro ⟨i, hi⟩
    exact ⟨A.child i, mem_child A i, hi⟩
  · intro ⟨x, hx, hz⟩
    obtain ⟨i, hi⟩ := mem_iff.mp hx
    have hfx : f x ≈v f (A.child i) := ef x (A.child i) hx (mem_child A i) hi
    exact ⟨i, equiv_trans hz (pair_equiv_iff.mpr ⟨singleton_equiv_iff.mpr hi, singleton_equiv_iff.mpr hfx⟩)⟩

theorem cMapGraph_congr {A A' : AczelV.{u}} {f f' : AczelV.{u} → AczelV.{u}}
    (ef : ExtOn A f) (ef' : ExtOn A' f')
    (hA : A ≈v A') (hf : ∀ x, x ∈v A → f x ≈v f' x) :
    cMapGraph A f ≈v cMapGraph A' f' := by
  apply ext.mp
  intro z
  apply (mem_cMapGraph_iff ef).trans
  apply Iff.trans _ (mem_cMapGraph_iff ef').symm
  constructor
  · intro ⟨x, hx, hz⟩
    exact ⟨x, (mem_congr_right hA).mp hx, equiv_trans hz
      (pair_equiv_iff.mpr ⟨equiv_refl _, singleton_equiv_iff.mpr (hf x hx)⟩)⟩
  · intro ⟨x, hx, hz⟩
    have hx' := (mem_congr_right hA).mpr hx
    exact ⟨x, hx', equiv_trans hz
      (pair_equiv_iff.mpr ⟨equiv_refl _, singleton_equiv_iff.mpr (equiv_symm (hf x hx'))⟩)⟩

theorem cMapGraph_hGood {A : AczelV.{u}} {f : AczelV.{u} → AczelV.{u}}
    (hA : HGood A) (hf : ∀ x, x ∈v A → HGood (f x)) : HGood (cMapGraph A f) := by
  apply hGood_intro
  · refine .inr (fun hs => ?_)
    obtain ⟨i, hi⟩ := hs
    exact pair_not_equiv_starAt _ _ (equiv_symm hi)
  · intro z hz
    obtain ⟨i, hi⟩ := hz
    exact (hGood_congr hi).mpr (hGood_cPair (hGood_mem hA (mem_child A i)) (hf _ (mem_child A i)))

theorem cMapGraph_not_equiv_starAt {A : AczelV.{u}} {f : AczelV.{u} → AczelV.{u}} :
    ¬ cMapGraph A f ≈v starAt := by
  intro h
  have h0 : empty ∈v cMapGraph A f := (mem_congr_right h).mpr v0At_mem_starAt
  obtain ⟨i, hi⟩ := h0
  exact AczelModelBoundary.pair_not_equiv_empty _ _ (equiv_symm hi)

theorem cMapGraph_mem_cPiSet {A : AczelV.{u}} {B f : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (ef : ExtOn A f) (hf : ∀ x, x ∈v A → f x ∈v B x) :
    cMapGraph A f ∈v cPiSet A B := by
  apply (mem_piSet_iff (cPiSet_familyExt extB)).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, hze⟩ := (mem_cMapGraph_iff ef).mp hz
    have hux : unionV (singleton x) ≈v x := unionV_singleton x
    have hfx : f x ∈v B (unionV (singleton x)) :=
      (mem_congr_right (extB (unionV (singleton x)) x ((mem_congr_left hux).mpr hx) hx hux)).mpr (hf x hx)
    exact ⟨singleton x, singleton (f x), mem_wrapSingle_iff.mpr ⟨x, hx, equiv_refl _⟩,
      mem_wrapSingle_iff.mpr ⟨f x, hfx, equiv_refl _⟩, hze⟩
  · intro sx hsx
    obtain ⟨x, hx, hxe⟩ := mem_wrapSingle_iff.mp hsx
    refine ⟨singleton (f x), ?_⟩
    exact (mem_cMapGraph_iff ef).mpr ⟨x, hx, pair_equiv_iff.mpr ⟨hxe, equiv_refl _⟩⟩
  · intro sx sy₁ sy₂ h1 h2
    obtain ⟨x₁, hx₁, he₁⟩ := (mem_cMapGraph_iff ef).mp h1
    obtain ⟨x₂, hx₂, he₂⟩ := (mem_cMapGraph_iff ef).mp h2
    have p1 := pair_equiv_iff.mp he₁
    have p2 := pair_equiv_iff.mp he₂
    have hx12 : x₁ ≈v x₂ := singleton_equiv_iff.mp (equiv_trans (equiv_symm p1.1) p2.1)
    exact equiv_trans p1.2 (equiv_trans (singleton_equiv_iff.mpr (ef x₁ x₂ hx₁ hx₂ hx12)) (equiv_symm p2.2))

def UniqueApp (g x y : AczelV.{u}) : Prop :=
  AppRel g (singleton x) (singleton y) ∧
    ∀ y', AppRel g (singleton x) (singleton y') → y' ≈v y

theorem uniqueApp_congr {g g' x x' y y' : AczelV.{u}}
    (hg : g ≈v g') (hx : x ≈v x') (hy : y ≈v y') :
    UniqueApp g x y ↔ UniqueApp g' x' y' := by
  have hApp : ∀ z, AppRel g (singleton x) (singleton z) ↔ AppRel g' (singleton x') (singleton z) :=
    fun z => app_congr hg (singleton_equiv_iff.mpr hx) (equiv_refl _)
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨(app_congr hg (singleton_equiv_iff.mpr hx) (singleton_equiv_iff.mpr hy)).mp h1,
      fun y'' hy'' => equiv_trans (h2 y'' ((hApp y'').mpr hy'')) hy⟩
  · intro ⟨h1, h2⟩
    refine ⟨(app_congr hg (singleton_equiv_iff.mpr hx) (singleton_equiv_iff.mpr hy)).mpr h1,
      fun y'' hy'' => equiv_trans (h2 y'' ((hApp y'').mp hy'')) (equiv_symm hy)⟩

def cReadGraph (g x : AczelV.{u}) : AczelV.{u} :=
  let U := unionV (unionV (unionV g))
  AczelV.mk { p : (i : U.Index) × (U.child i).Index // UniqueApp g x (U.child p.1) }
    (fun p => (U.child p.val.1).child p.val.2)

theorem mem_cReadGraph_iff {g x z : AczelV.{u}} :
    z ∈v cReadGraph g x ↔ ∃ y, UniqueApp g x y ∧ z ∈v y := by
  let U := unionV (unionV (unionV g))
  constructor
  · intro ⟨⟨⟨i, j⟩, hu⟩, hz⟩
    exact ⟨U.child i, hu, mem_iff.mpr ⟨j, hz⟩⟩
  · intro ⟨y, hu, hzy⟩
    have hp : pair (singleton x) (singleton y) ∈v g := hu.1
    have h1 : upair (singleton x) (singleton y) ∈v unionV g :=
      mem_unionV_iff.mpr ⟨pair (singleton x) (singleton y), hp,
        mem_upair_iff.mpr (.inr (equiv_refl _))⟩
    have h2 : singleton y ∈v unionV (unionV g) :=
      mem_unionV_iff.mpr ⟨upair (singleton x) (singleton y), h1,
        mem_upair_iff.mpr (.inr (equiv_refl _))⟩
    have h3 : y ∈v U :=
      mem_unionV_iff.mpr ⟨singleton y, h2, mem_singleton_iff.mpr (equiv_refl _)⟩
    obtain ⟨i, hi⟩ := mem_iff.mp h3
    obtain ⟨j, hj⟩ := mem_iff.mp ((mem_congr_right hi).mp hzy)
    exact ⟨⟨⟨i, j⟩, (uniqueApp_congr (equiv_refl _) (equiv_refl _) hi).mp hu⟩, hj⟩

theorem cReadGraph_congr {g g' x x' : AczelV.{u}} (hg : g ≈v g') (hx : x ≈v x') :
    cReadGraph g x ≈v cReadGraph g' x' := by
  apply ext.mp
  intro z
  exact mem_cReadGraph_iff.trans
    ((Iff.intro
      (fun ⟨y, hu, hz⟩ => ⟨y, (uniqueApp_congr hg hx (equiv_refl y)).mp hu, hz⟩)
      (fun ⟨y, hu, hz⟩ => ⟨y, (uniqueApp_congr hg hx (equiv_refl y)).mpr hu, hz⟩)).trans
      mem_cReadGraph_iff.symm)

theorem cReadGraph_of_unique {g x y : AczelV.{u}} (hu : UniqueApp g x y) :
    cReadGraph g x ≈v y := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨y', hu', hzy'⟩ := mem_cReadGraph_iff.mp hz
    exact (mem_congr_right (hu.2 y' hu'.1)).mp hzy'
  · intro hz
    exact mem_cReadGraph_iff.mpr ⟨y, hu, hz⟩

theorem cReadGraph_hGood {g x : AczelV.{u}} (hg : HGood g) : HGood (cReadGraph g x) := by
  cases Classical.em (∃ y, UniqueApp g x y) with
  | inl hex =>
    obtain ⟨y, hu⟩ := hex
    have hp : HGood (pair (singleton x) (singleton y)) := hGood_mem hg hu.1
    have hu1 : HGood (upair (singleton x) (singleton y)) :=
      hGood_mem hp (mem_upair_iff.mpr (.inr (equiv_refl _)))
    have hs1 : HGood (singleton y) := hGood_mem hu1 (mem_upair_iff.mpr (.inr (equiv_refl _)))
    have hy : HGood y := hGood_mem hs1 (mem_singleton_iff.mpr (equiv_refl _))
    exact (hGood_congr (cReadGraph_of_unique hu)).mpr hy
  | inr hne =>
    have he : cReadGraph g x ≈v empty := ext.mp fun z =>
      ⟨fun hz => let ⟨y, hu, _⟩ := mem_cReadGraph_iff.mp hz; (hne ⟨y, hu⟩).elim,
       fun hz => (not_mem_empty _ hz).elim⟩
    exact (hGood_congr he).mpr hGood_empty

theorem cReadGraph_cMapGraph {A x : AczelV.{u}} {f : AczelV.{u} → AczelV.{u}}
    (ef : ExtOn A f) (hx : x ∈v A) : cReadGraph (cMapGraph A f) x ≈v f x := by
  apply cReadGraph_of_unique
  refine ⟨(mem_cMapGraph_iff ef).mpr ⟨x, hx, equiv_refl _⟩, fun y' hy' => ?_⟩
  obtain ⟨x', hx', hp⟩ := (mem_cMapGraph_iff ef).mp hy'
  have p := pair_equiv_iff.mp hp
  have hxx' : x ≈v x' := singleton_equiv_iff.mp p.1
  have hyfx' : y' ≈v f x' := singleton_equiv_iff.mp p.2
  exact equiv_trans hyfx' (ef x' x hx' hx (equiv_symm hxx'))

theorem cReadGraph_mem_cPiSet {A g x : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (hg : g ∈v cPiSet A B) (hx : x ∈v A) :
    UniqueApp g x (cReadGraph g x) ∧ cReadGraph g x ∈v B x := by
  have extW := cPiSet_familyExt extB
  have fg := (mem_piSet_iff extW).mp hg
  obtain ⟨sy, hsy⟩ := fg.total (singleton x) (mem_wrapSingle_iff.mpr ⟨x, hx, equiv_refl _⟩)
  have ht := (fg.app_typed extW hsy).2
  obtain ⟨y, hy, hye⟩ := mem_wrapSingle_iff.mp ht
  have hux : unionV (singleton x) ≈v x := unionV_singleton x
  have hyBx : y ∈v B x :=
    (mem_congr_right (extB (unionV (singleton x)) x ((mem_congr_left hux).mpr hx) hx hux)).mp hy
  have hApp : AppRel g (singleton x) (singleton y) :=
    (app_congr (equiv_refl _) (equiv_refl _) hye).mp hsy
  have hu : UniqueApp g x y := ⟨hApp, fun y' hy' =>
    singleton_equiv_iff.mp (fg.unique (singleton x) (singleton y') (singleton y) hy' hApp)⟩
  have hrg : cReadGraph g x ≈v y := cReadGraph_of_unique hu
  exact ⟨(uniqueApp_congr (equiv_refl _) (equiv_refl _) hrg).mpr hu,
    (mem_congr_left hrg).mpr hyBx⟩

theorem cMapGraph_cReadGraph {A g : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (hg : g ∈v cPiSet A B) :
    cMapGraph A (fun x => cReadGraph g x) ≈v g := by
  have extW := cPiSet_familyExt extB
  have fg := (mem_piSet_iff extW).mp hg
  have ef : ExtOn A (fun x => cReadGraph g x) := fun _ _ _ _ h => cReadGraph_congr (equiv_refl g) h
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, hze⟩ := (mem_cMapGraph_iff ef).mp hz
    exact (mem_congr_left hze).mpr (cReadGraph_mem_cPiSet extB hg hx).1.1
  · intro hz
    obtain ⟨sx, sy, hsx, hsy, hze⟩ := fg.edges z hz
    obtain ⟨x, hx, hxe⟩ := mem_wrapSingle_iff.mp hsx
    obtain ⟨y, _, hye⟩ := mem_wrapSingle_iff.mp hsy
    have hApp : AppRel g (singleton x) (singleton y) :=
      (mem_congr_left (equiv_trans hze (pair_equiv_iff.mpr ⟨hxe, hye⟩))).mp hz
    have hu := (cReadGraph_mem_cPiSet extB hg hx).1
    have hyr : y ≈v cReadGraph g x := hu.2 y hApp
    have hp : z ≈v pair (singleton x) (singleton (cReadGraph g x)) :=
      equiv_trans hze (pair_equiv_iff.mpr ⟨hxe, equiv_trans hye (singleton_equiv_iff.mpr hyr)⟩)
    exact (mem_cMapGraph_iff ef).mpr ⟨x, hx, hp⟩

/-! ### 4. Unmarked semantic operators `cPi`, `cLam`, `cApp` -/

open Classical in
noncomputable def cPi (A : Val) (B : Val → Val) : Val :=
  if ∀ x, x ∈v A → B x ∈v cPropU then
    cProp (∀ x, x ∈v A → star ∈v B x)
  else
    cPiSet A B

open Classical in
noncomputable def cLam (A : Val) (f : Val → Val) : Val :=
  if ∀ x, x ∈v A → f x ≈v star then
    star
  else
    cMapGraph A f

open Classical in
noncomputable def cApp (g x : Val) : Val :=
  if g ≈v star then star else cReadGraph g x

theorem cPi_congr {A A' : Val} {B B' : Val → Val}
    (extB : FamilyExt A B) (extB' : FamilyExt A' B')
    (hA : A ≈v A') (hB : ∀ x, x ∈v A → B x ≈v B' x) :
    cPi A B ≈v cPi A' B' := by
  have hiff : (∀ x, x ∈v A → B x ∈v cPropU) ↔ (∀ x, x ∈v A' → B' x ∈v cPropU) := by
    constructor
    · intro h x hx
      have hx' := (mem_congr_right hA).mpr hx
      exact (mem_congr_left (hB x hx')).mp (h x hx')
    · intro h x hx
      exact (mem_congr_left (hB x hx)).mpr (h x ((mem_congr_right hA).mp hx))
  unfold cPi
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropU
  · rw [if_pos hp, if_pos (hiff.mp hp)]
    apply cPropAt_equiv_iff.mpr
    constructor
    · intro h x hx
      have hx' := (mem_congr_right hA).mpr hx
      exact (mem_congr_right (hB x hx')).mp (h x hx')
    · intro h x hx
      exact (mem_congr_right (hB x hx)).mpr (h x ((mem_congr_right hA).mp hx))
  · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
    exact cPiSet_congr extB extB' hA hB

theorem cLam_congr {A A' : Val} {f f' : Val → Val}
    (ef : ExtOn A f) (ef' : ExtOn A' f')
    (hA : A ≈v A') (hf : ∀ x, x ∈v A → f x ≈v f' x) :
    cLam A f ≈v cLam A' f' := by
  have hiff : (∀ x, x ∈v A → f x ≈v star) ↔ (∀ x, x ∈v A' → f' x ≈v star) := by
    constructor
    · intro h x hx
      have hx' := (mem_congr_right hA).mpr hx
      exact equiv_trans (equiv_symm (hf x hx')) (h x hx')
    · intro h x hx
      exact equiv_trans (hf x hx) (h x ((mem_congr_right hA).mp hx))
  unfold cLam
  by_cases hs : ∀ x, x ∈v A → f x ≈v star
  · rw [if_pos hs, if_pos (hiff.mp hs)]; exact equiv_refl _
  · rw [if_neg hs, if_neg (fun h => hs (hiff.mpr h))]
    exact cMapGraph_congr ef ef' hA hf

theorem cApp_congr {g g' x x' : Val} (hg : g ≈v g') (hx : x ≈v x') :
    cApp g x ≈v cApp g' x' := by
  unfold cApp
  have hiff : g ≈v star ↔ g' ≈v star :=
    ⟨fun h => equiv_trans (equiv_symm hg) h, fun h => equiv_trans hg h⟩
  by_cases hs : g ≈v star
  · rw [if_pos hs, if_pos (hiff.mp hs)]; exact equiv_refl _
  · rw [if_neg hs, if_neg (fun h => hs (hiff.mpr h))]
    exact cReadGraph_congr hg hx

theorem cPi_hGood {A : Val} {B : Val → Val}
    (hA : HGood A) (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → HGood (B x)) :
    HGood (cPi A B) := by
  unfold cPi
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropU
  · rw [if_pos hp]; exact hGood_cPropAt _
  · rw [if_neg hp]; exact cPiSet_hGood hA extB hB

theorem cLam_hGood {A : Val} {f : Val → Val}
    (hA : HGood A) (hf : ∀ x, x ∈v A → HGood (f x)) :
    HGood (cLam A f) := by
  unfold cLam
  by_cases hs : ∀ x, x ∈v A → f x ≈v star
  · rw [if_pos hs]; exact hGood_starAt
  · rw [if_neg hs]; exact cMapGraph_hGood hA hf

theorem cApp_hGood {g x : Val} (hg : HGood g) : HGood (cApp g x) := by
  unfold cApp
  by_cases hs : g ≈v star
  · rw [if_pos hs]; exact hGood_starAt
  · rw [if_neg hs]; exact cReadGraph_hGood hg

private theorem sortVal_piClosed (k : Fin 4) (hk : k.val ≠ 0) : PiClosed (sortVal k) := by
  match k with
  | ⟨0, _⟩ => exact (hk rfl).elim
  | ⟨1, _⟩ => exact piClosed_sort1
  | ⟨2, _⟩ => exact piClosed_sort2
  | ⟨3, _⟩ => exact piClosed_sort3
  | ⟨n+4, hn⟩ =>
    exact (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn))))).elim

private theorem mem_cSort_pos {k : Fin 4} (hk : k.val ≠ 0) {X : Val} :
    X ∈v cSort k.val ↔ X ∈v sortVal k ∧ IsHGoodType X := by
  match k with
  | ⟨0, _⟩ => exact (hk rfl).elim
  | ⟨1, _⟩ => exact mem_cSort1_iff
  | ⟨2, _⟩ => exact mem_cSort2_iff
  | ⟨3, _⟩ => exact mem_cSort3_iff
  | ⟨n+4, hn⟩ =>
    exact (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn))))).elim

def imaxNat (a b : Nat) : Nat := if b = 0 then 0 else max a b

theorem imaxNat_eval (ν : Nat → Nat) (u₁ u₂ : Level) :
    (Level.imax u₁ u₂).eval ν = imaxNat (u₁.eval ν) (u₂.eval ν) := by
  change (match u₂.eval ν with | 0 => 0 | n + 1 => Nat.max (u₁.eval ν) (n + 1)) =
    if u₂.eval ν = 0 then 0 else max (u₁.eval ν) (u₂.eval ν)
  cases u₂.eval ν with
  | zero => rfl
  | succ n => rfl

theorem cPi_formation {i j : Nat} (hi : i ≤ 3) (hj : j ≤ 3) {A : Val} {B : Val → Val}
    (hA : A ∈v cSort i) (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → B x ∈v cSort j) :
    cPi A B ∈v cSort (imaxNat i j) := by
  unfold cPi imaxNat
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropU
  · rw [if_pos hp]
    exact cSort_cumulative (Nat.zero_le _) (cPropAt_mem_cPropUAt _)
  · rw [if_neg hp]
    have hj0 : j ≠ 0 := by
      intro hz; subst hz; exact hp hB
    rw [if_neg hj0]
    let m := max i j
    have hm_le : m ≤ 3 := Nat.max_le.mpr ⟨hi, hj⟩
    have hm_pos : m ≠ 0 := fun h => hj0 (Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_right i j))
    let mf : Fin 4 := ⟨m, Nat.lt_succ_of_le hm_le⟩
    have hAm : A ∈v cSort m := cSort_cumulative (Nat.le_max_left i j) hA
    have hBm : ∀ x, x ∈v A → B x ∈v cSort m :=
      fun x hx => cSort_cumulative (Nat.le_max_right i j) (hB x hx)
    have hAs : A ∈v sortVal mf := ((mem_cSort_pos (k := mf) hm_pos).mp hAm).1
    have hBs : ∀ x, x ∈v A → B x ∈v sortVal mf :=
      fun x hx => ((mem_cSort_pos (k := mf) hm_pos).mp (hBm x hx)).1
    have hne : ∃ x, x ∈v A := by
      apply Classical.byContradiction
      intro hno
      exact hp (fun x hx => (hno ⟨x, hx⟩).elim)
    have hpiSort : cPiSet A B ∈v sortVal mf := by
      apply sortVal_piClosed mf hm_pos _ _ (wrapSingle_small_sortVal mf hm_pos hAs)
        (cPiSet_familyExt extB)
      intro sx hsx
      obtain ⟨x, hx, hxe⟩ := mem_wrapSingle_iff.mp hsx
      have hux : unionV sx ≈v x := equiv_trans (unionV_congr hxe) (unionV_singleton x)
      exact wrapSingle_small_sortVal mf hm_pos (hBs _ ((mem_congr_left hux).mpr hx))
    have hgood : HGood (cPiSet A B) :=
      cPiSet_hGood (cSort_mem_isHGoodType hA).1 extB (fun x hx => (cSort_mem_isHGoodType (hB x hx)).1)
    exact (mem_cSort_pos (k := mf) hm_pos).mpr ⟨hpiSort, hgood, cPiSet_not_equiv_starAt extB hne⟩

theorem cLam_mem_cPi {A : Val} {B f : Val → Val}
    (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → HGood (B x))
    (ef : ExtOn A f) (hf : ∀ x, x ∈v A → f x ∈v B x) :
    cLam A f ∈v cPi A B := by
  unfold cPi cLam
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropU
  · rw [if_pos hp]
    have hstar : ∀ x, x ∈v A → f x ≈v star :=
      fun x hx => (cPropAt_mem_iff_star (hp x hx) (hf x hx)).1
    rw [if_pos hstar]
    exact mem_cPropAt_iff.mpr ⟨equiv_refl _, fun x hx => (cPropAt_mem_iff_star (hp x hx) (hf x hx)).2⟩
  · rw [if_neg hp]
    have hns : ¬ (∀ x, x ∈v A → f x ≈v star) := by
      intro hall
      apply hp
      intro x hx
      cases hGood_good (hB x hx) with
      | inl hpx => exact hpx
      | inr hsf => exact (hsf ((mem_congr_left (hall x hx)).mp (hf x hx))).elim
    rw [if_neg hns]
    exact cMapGraph_mem_cPiSet extB ef hf

theorem cApp_mem {A g a : Val} {B : Val → Val}
    (extB : FamilyExt A B) (hg : g ∈v cPi A B) (ha : a ∈v A) :
    cApp g a ∈v B a := by
  unfold cPi at hg
  unfold cApp
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropU
  · rw [if_pos hp] at hg
    have ⟨hgs, hall⟩ := mem_cPropAt_iff.mp hg
    rw [if_pos hgs]
    exact hall a ha
  · rw [if_neg hp] at hg
    have hns : ¬ (g ≈v star) := fun hs =>
      starFree_piSet (cPiSet_familyExt extB) ((mem_congr_left hs).mp hg)
    rw [if_neg hns]
    exact (cReadGraph_mem_cPiSet extB hg ha).2

theorem cApp_cLam_beta {A A' a : Val} {B' f : Val → Val}
    (extB' : FamilyExt A' B') (ef : ExtOn A f)
    (hlam : cLam A f ∈v cPi A' B') (ha : a ∈v A') (hfa : f a ∈v B' a) :
    cApp (cLam A f) a ≈v f a := by
  unfold cPi at hlam
  unfold cApp
  by_cases hp : ∀ x, x ∈v A' → B' x ∈v cPropU
  · rw [if_pos hp] at hlam
    have hgs := (mem_cPropAt_iff.mp hlam).1
    rw [if_pos hgs]
    exact equiv_symm (cPropAt_mem_iff_star (hp a ha) hfa).1
  · rw [if_neg hp] at hlam
    have hns : ¬ (cLam A f ≈v star) := fun hs =>
      starFree_piSet (cPiSet_familyExt extB') ((mem_congr_left hs).mp hlam)
    rw [if_neg hns]
    have hmg : cLam A f = cMapGraph A f := by
      unfold cLam at hns ⊢
      by_cases hs : ∀ x, x ∈v A → f x ≈v star
      · rw [if_pos hs] at hns; exact (hns (equiv_refl _)).elim
      · rw [if_neg hs]
    rw [hmg] at hlam ⊢
    have hu := (cReadGraph_mem_cPiSet extB' hlam ha).1
    obtain ⟨x, hx, hpair⟩ := (mem_cMapGraph_iff ef).mp hu.1
    have pe := pair_equiv_iff.mp hpair
    have hax : a ≈v x := singleton_equiv_iff.mp pe.1
    have hry : cReadGraph (cMapGraph A f) a ≈v f x := singleton_equiv_iff.mp pe.2
    exact equiv_trans hry (ef x a hx ((mem_congr_left hax).mpr hx) (equiv_symm hax))

theorem cApp_cLam_direct {A a : Val} {f : Val → Val}
    (ef : ExtOn A f) (ha : a ∈v A) :
    cApp (cLam A f) a ≈v f a := by
  unfold cLam cApp
  by_cases hs : ∀ x, x ∈v A → f x ≈v star
  · rw [if_pos hs, if_pos (equiv_refl _)]
    exact equiv_symm (hs a ha)
  · rw [if_neg hs, if_neg cMapGraph_not_equiv_starAt]
    exact cReadGraph_cMapGraph ef ha

theorem cEta_equiv {A g : Val} {B : Val → Val}
    (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → HGood (B x)) (hg : g ∈v cPi A B) :
    g ≈v cLam A (fun x => cApp g x) := by
  unfold cPi at hg
  unfold cLam
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropU
  · rw [if_pos hp] at hg
    have hgs := (mem_cPropAt_iff.mp hg).1
    have hall : ∀ x, x ∈v A → cApp g x ≈v star := fun x _ => by
      unfold cApp; rw [if_pos hgs]; exact equiv_refl _
    rw [if_pos hall]
    exact hgs
  · rw [if_neg hp] at hg
    have hns : ¬ (g ≈v star) := fun hs =>
      starFree_piSet (cPiSet_familyExt extB) ((mem_congr_left hs).mp hg)
    have hca : ∀ x, cApp g x = cReadGraph g x := fun x => by unfold cApp; rw [if_neg hns]
    have hnotall : ¬ (∀ x, x ∈v A → cApp g x ≈v star) := by
      intro hall
      apply hp
      intro x hx
      cases hGood_good (hB x hx) with
      | inl hpx => exact hpx
      | inr hsf =>
        have hr := (cReadGraph_mem_cPiSet extB hg hx).2
        have hst : cReadGraph g x ≈v star := hca x ▸ hall x hx
        exact (hsf ((mem_congr_left hst).mp hr)).elim
    rw [if_neg hnotall]
    have hmg : cMapGraph A (fun x => cApp g x) ≈v cMapGraph A (fun x => cReadGraph g x) :=
      cMapGraph_congr (fun _ _ _ _ h => cApp_congr (equiv_refl g) h)
        (fun _ _ _ _ h => cReadGraph_congr (equiv_refl g) h) (equiv_refl A)
        (fun x _ => hca x ▸ equiv_refl _)
    exact equiv_symm (equiv_trans hmg (cMapGraph_cReadGraph extB hg))

/-! ### 5. Total unmarked evaluator `cEval` on raw `Term` -/

structure CAtoms where
  const : ConstId → List Nat → Val
  hGood : ∀ cid ns, HGood (const cid ns)

abbrev EnvVal := Nat → Val

def envExtend (ρ : EnvVal) (v : Val) : EnvVal
  | 0 => v
  | i + 1 => ρ i

def envDrop (k : Nat) (ρ : EnvVal) : EnvVal := fun i => ρ (i + k)

def EnvEquiv (ρ₁ ρ₂ : EnvVal) : Prop := ∀ i, ρ₁ i ≈v ρ₂ i

def EnvHGood (ρ : EnvVal) : Prop := ∀ i, HGood (ρ i)

theorem envExtend_congr {ρ₁ ρ₂ : EnvVal} {v₁ v₂ : Val}
    (hρ : EnvEquiv ρ₁ ρ₂) (hv : v₁ ≈v v₂) : EnvEquiv (envExtend ρ₁ v₁) (envExtend ρ₂ v₂) := by
  intro i
  cases i with
  | zero => exact hv
  | succ i => exact hρ i

theorem envExtend_hGood {ρ : EnvVal} {v : Val} (hρ : EnvHGood ρ) (hv : HGood v) :
    EnvHGood (envExtend ρ v) := by
  intro i
  cases i with
  | zero => exact hv
  | succ i => exact hρ i

def evalLevel (l : Level) : Nat := l.eval (fun _ => 0)

noncomputable def cEval (M : CAtoms) : EnvVal → Term → Val
  | _, .sort l => cSort (evalLevel l)
  | ρ, .var i => ρ i
  | _, .const cid ls _ => M.const cid (ls.map evalLevel)
  | ρ, .pi _ _ _ a b => cPi (cEval M ρ a) (fun x => cEval M (envExtend ρ x) b)
  | ρ, .lam _ _ _ a b => cLam (cEval M ρ a) (fun x => cEval M (envExtend ρ x) b)
  | ρ, .app f a => cApp (cEval M ρ f) (cEval M ρ a)
  | ρ, .letIn _ v b => cEval M (envExtend ρ (cEval M ρ v)) b

theorem cEval_congr (M : CAtoms) (t : Term) :
    ∀ {ρ₁ ρ₂ : EnvVal}, EnvEquiv ρ₁ ρ₂ → cEval M ρ₁ t ≈v cEval M ρ₂ t := by
  induction t with
  | sort _ => intro _ _ _; exact equiv_refl _
  | var i => intro _ _ h; exact h i
  | const _ _ _ => intro _ _ _; exact equiv_refl _
  | pi _ _ _ a b iha ihb =>
    intro ρ₁ ρ₂ h
    exact cPi_congr (fun _ _ _ _ hx => ihb (envExtend_congr (fun _ => equiv_refl _) hx))
      (fun _ _ _ _ hx => ihb (envExtend_congr (fun _ => equiv_refl _) hx))
      (iha h) (fun x _ => ihb (envExtend_congr h (equiv_refl x)))
  | lam _ _ _ a b iha ihb =>
    intro ρ₁ ρ₂ h
    exact cLam_congr (fun _ _ _ _ hx => ihb (envExtend_congr (fun _ => equiv_refl _) hx))
      (fun _ _ _ _ hx => ihb (envExtend_congr (fun _ => equiv_refl _) hx))
      (iha h) (fun x _ => ihb (envExtend_congr h (equiv_refl x)))
  | app f a ihf iha =>
    intro ρ₁ ρ₂ h
    exact cApp_congr (ihf h) (iha h)
  | letIn _ v b _ ihv ihb =>
    intro ρ₁ ρ₂ h
    exact ihb (envExtend_congr h (ihv h))

theorem cEval_familyExt (M : CAtoms) (ρ : EnvVal) (b : Term) (A : Val) :
    FamilyExt A (fun x => cEval M (envExtend ρ x) b) :=
  fun _ _ _ _ h => cEval_congr M b (envExtend_congr (fun _ => equiv_refl _) h)

theorem cEval_extOn (M : CAtoms) (ρ : EnvVal) (b : Term) (A : Val) :
    ExtOn A (fun x => cEval M (envExtend ρ x) b) :=
  cEval_familyExt M ρ b A

theorem cEval_hGood (M : CAtoms) (t : Term) :
    ∀ {ρ : EnvVal}, EnvHGood ρ → HGood (cEval M ρ t) := by
  induction t with
  | sort l => intro _ _; exact (isHGoodType_cSort (evalLevel l)).1
  | var i => intro ρ h; exact h i
  | const cid ls _ => intro _ _; exact M.hGood cid (ls.map evalLevel)
  | pi _ _ _ a b iha ihb =>
    intro ρ h
    have hA := iha h
    exact cPi_hGood hA (cEval_familyExt M ρ b _)
      (fun x hx => ihb (envExtend_hGood h (hGood_mem hA hx)))
  | lam _ _ _ a b iha ihb =>
    intro ρ h
    have hA := iha h
    exact cLam_hGood hA (fun x hx => ihb (envExtend_hGood h (hGood_mem hA hx)))
  | app f a ihf _ =>
    intro ρ h
    exact cApp_hGood (ihf h)
  | letIn _ v b _ ihv ihb =>
    intro ρ h
    exact ihb (envExtend_hGood h (ihv h))

theorem cEval_rename (M : CAtoms) (t : Term) :
    ∀ (σ : Nat → Nat) (ρ : EnvVal),
      cEval M ρ (t.rename σ) ≈v cEval M (fun i => ρ (σ i)) t := by
  induction t with
  | sort _ => intro _ _; exact equiv_refl _
  | var _ => intro _ _; exact equiv_refl _
  | const _ _ _ => intro _ _; exact equiv_refl _
  | pi _ _ _ a b iha ihb =>
    intro σ ρ
    apply cPi_congr (cEval_familyExt M ρ _ _) (cEval_familyExt M (fun i => ρ (σ i)) b _) (iha σ ρ)
    intro x _
    refine equiv_trans (ihb (Term.upRen σ) (envExtend ρ x)) (cEval_congr M b ?_)
    intro i; cases i <;> exact equiv_refl _
  | lam _ _ _ a b iha ihb =>
    intro σ ρ
    apply cLam_congr (cEval_extOn M ρ _ _) (cEval_extOn M (fun i => ρ (σ i)) b _) (iha σ ρ)
    intro x _
    refine equiv_trans (ihb (Term.upRen σ) (envExtend ρ x)) (cEval_congr M b ?_)
    intro i; cases i <;> exact equiv_refl _
  | app f a ihf iha =>
    intro σ ρ; exact cApp_congr (ihf σ ρ) (iha σ ρ)
  | letIn _ v b _ ihv ihb =>
    intro σ ρ
    refine equiv_trans (ihb (Term.upRen σ) (envExtend ρ (cEval M ρ (v.rename σ)))) (cEval_congr M b ?_)
    intro i
    cases i with
    | zero => exact ihv σ ρ
    | succ i => exact equiv_refl _

theorem cEval_bind (M : CAtoms) (t : Term) :
    ∀ (σ : Nat → Term) (ρ : EnvVal),
      cEval M ρ (t.bind σ) ≈v cEval M (fun i => cEval M ρ (σ i)) t := by
  induction t with
  | sort _ => intro _ _; exact equiv_refl _
  | var _ => intro _ _; exact equiv_refl _
  | const _ _ _ => intro _ _; exact equiv_refl _
  | pi _ _ _ a b iha ihb =>
    intro σ ρ
    apply cPi_congr (cEval_familyExt M ρ _ _)
      (cEval_familyExt M (fun i => cEval M ρ (σ i)) b _) (iha σ ρ)
    intro x _
    refine equiv_trans (ihb (Term.upSub σ) (envExtend ρ x)) (cEval_congr M b ?_)
    intro i
    cases i with
    | zero => exact equiv_refl _
    | succ i =>
      change cEval M (envExtend ρ x) ((σ i).rename Nat.succ) ≈v cEval M ρ (σ i)
      exact equiv_trans (cEval_rename M (σ i) Nat.succ (envExtend ρ x))
        (cEval_congr M (σ i) (fun _ => equiv_refl _))
  | lam _ _ _ a b iha ihb =>
    intro σ ρ
    apply cLam_congr (cEval_extOn M ρ _ _)
      (cEval_extOn M (fun i => cEval M ρ (σ i)) b _) (iha σ ρ)
    intro x _
    refine equiv_trans (ihb (Term.upSub σ) (envExtend ρ x)) (cEval_congr M b ?_)
    intro i
    cases i with
    | zero => exact equiv_refl _
    | succ i =>
      change cEval M (envExtend ρ x) ((σ i).rename Nat.succ) ≈v cEval M ρ (σ i)
      exact equiv_trans (cEval_rename M (σ i) Nat.succ (envExtend ρ x))
        (cEval_congr M (σ i) (fun _ => equiv_refl _))
  | app f a ihf iha =>
    intro σ ρ; exact cApp_congr (ihf σ ρ) (iha σ ρ)
  | letIn _ v b _ ihv ihb =>
    intro σ ρ
    refine equiv_trans (ihb (Term.upSub σ) (envExtend ρ (cEval M ρ (v.bind σ)))) (cEval_congr M b ?_)
    intro i
    cases i with
    | zero => exact ihv σ ρ
    | succ i =>
      change cEval M (envExtend ρ _) ((σ i).rename Nat.succ) ≈v cEval M ρ (σ i)
      exact equiv_trans (cEval_rename M (σ i) Nat.succ (envExtend ρ _))
        (cEval_congr M (σ i) (fun _ => equiv_refl _))

theorem cEval_substTop (M : CAtoms) (ρ : EnvVal) (b arg : Term) :
    cEval M ρ (b.substTop arg) ≈v cEval M (envExtend ρ (cEval M ρ arg)) b := by
  refine equiv_trans (cEval_bind M b (Term.replace 0 arg) ρ) (cEval_congr M b ?_)
  intro i
  cases i with
  | zero => exact equiv_refl _
  | succ i => exact equiv_refl _

theorem cEval_shift (M : CAtoms) (ρ : EnvVal) (k : Nat) (t : Term) :
    cEval M ρ (t.shift k 0) ≈v cEval M (envDrop k ρ) t := by
  refine equiv_trans (cEval_rename M t (Term.shiftIndex k 0) ρ) (cEval_congr M t ?_)
  intro i
  exact equiv_refl _

noncomputable def cApps (f : Val) : List Val → Val
  | [] => f
  | a :: as => cApps (cApp f a) as

inductive ListEquiv : List Val → List Val → Prop where
  | nil : ListEquiv [] []
  | cons : x ≈v y → ListEquiv xs ys → ListEquiv (x :: xs) (y :: ys)

theorem cApps_congr {f f' : Val} (hf : f ≈v f') :
    ∀ {xs ys : List Val}, ListEquiv xs ys → cApps f xs ≈v cApps f' ys
  | [], [], .nil => hf
  | _ :: _, _ :: _, .cons hxy hrest => cApps_congr (cApp_congr hf hxy) hrest

theorem cApps_append (f : Val) (xs ys : List Val) :
    cApps f (xs ++ ys) = cApps (cApps f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (cApp f x)

theorem cEval_mkApps (M : CAtoms) (ρ : EnvVal) (f : Term) (args : List Term) :
    cEval M ρ (f.mkApps args) = cApps (cEval M ρ f) (args.map (cEval M ρ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih => exact ih (.app f a)

/-! ### 6. Mutual Soundness (`HasTypeLe 2` & `DefEqLe 2`) and `Def`/`Thm` Extensions -/

def CtxValid (M : CAtoms) (ctx : Ctx) (ρ : EnvVal) : Prop :=
  EnvHGood ρ ∧
  ∀ i entry, Ctx.lookup ctx i = some entry →
    ρ i ∈v cEval M (envDrop (i + 1) ρ) entry.ty ∧
    (∀ val, entry.val = some val → ρ i ≈v cEval M (envDrop (i + 1) ρ) val)

theorem ctxValid_nil (M : CAtoms) : CtxValid M [] (fun _ => empty) :=
  ⟨fun _ => hGood_empty, fun _ _ h => by cases h⟩

theorem ctxValid_extend (M : CAtoms) {ctx : Ctx} {ρ : EnvVal} {dom : Term}
    {de : TaintEffect} {oval : Option Term} {v : Val}
    (hctx : CtxValid M ctx ρ) (hv : v ∈v cEval M ρ dom) (hvg : HGood v)
    (hval : ∀ val, oval = some val → v ≈v cEval M ρ val) :
    CtxValid M (⟨dom, de, oval⟩ :: ctx) (envExtend ρ v) := by
  refine ⟨envExtend_hGood hctx.1 hvg, fun i entry hi => ?_⟩
  cases i with
  | zero =>
    cases Option.some.inj hi
    exact ⟨hv, hval⟩
  | succ i =>
    exact hctx.2 i entry hi

/-- Application-spine typing invariant carried uniformly through mutual soundness. -/
def AppChainValid (M : CAtoms) (ρ : EnvVal) : Term → Val → Prop
  | .app f a, T =>
      cEval M ρ (.app f a) ∈v T ∧
      ∃ A' B', FamilyExt A' B' ∧ (∀ x, x ∈v A' → HGood (B' x)) ∧
        AppChainValid M ρ f (cPi A' B') ∧
        AppChainValid M ρ a A' ∧
        B' (cEval M ρ a) ≈v T
  | e, T => cEval M ρ e ∈v T

theorem appChainValid_mem {M : CAtoms} {ρ : EnvVal} {e : Term} {T : Val}
    (h : AppChainValid M ρ e T) : cEval M ρ e ∈v T := by
  cases e <;> first | exact h | exact h.1

theorem appChainValid_congr {M : CAtoms} {ρ : EnvVal} {e : Term} {T₁ T₂ : Val}
    (hT : T₁ ≈v T₂) (h : AppChainValid M ρ e T₁) : AppChainValid M ρ e T₂ := by
  cases e with
  | app f a =>
    obtain ⟨hm, A', B', extB', hB', hf, ha, heq⟩ := h
    exact ⟨(mem_congr_right hT).mp hm, A', B', extB', hB', hf, ha, equiv_trans heq hT⟩
  | sort _ | var _ | const _ _ _ | pi _ _ _ _ _ | lam _ _ _ _ _ | letIn _ _ _ =>
    exact (mem_congr_right hT).mp h

def TyMotive (M : CAtoms) (ctx : Ctx) (e T : Term) : Prop :=
  ∀ ρ, CtxValid M ctx ρ → AppChainValid M ρ e (cEval M ρ T)

def EqMotive (M : CAtoms) (ctx : Ctx) (a b : Term) : Prop :=
  ∀ ρ, CtxValid M ctx ρ → cEval M ρ a ≈v cEval M ρ b

/-- Data-elimination beta extraction from an application spine: when the result
type is not a proposition, the argument must inhabit the lambda's own domain and
`cApp` computes directly. -/
theorem cApp_cLam_data {D A' a : Val} {B' f : Val → Val}
    (extB' : FamilyExt A' B') (ef : ExtOn D f)
    (hlam : cLam D f ∈v cPi A' B') (ha : a ∈v A') (hnp : ¬ B' a ∈v cPropU) :
    a ∈v D ∧ cApp (cLam D f) a ≈v f a ∧ f a ∈v B' a := by
  have hnotProp : ¬ (∀ x, x ∈v A' → B' x ∈v cPropU) := fun hall => hnp (hall a ha)
  unfold cPi at hlam
  rw [if_neg hnotProp] at hlam
  have hns : ¬ (cLam D f ≈v star) := fun hs =>
    starFree_piSet (cPiSet_familyExt extB') ((mem_congr_left hs).mp hlam)
  have hmg : cLam D f = cMapGraph D f := by
    unfold cLam at hns ⊢
    by_cases hs : ∀ x, x ∈v D → f x ≈v star
    · rw [if_pos hs] at hns; exact (hns (equiv_refl _)).elim
    · rw [if_neg hs]
  rw [hmg] at hlam
  have ⟨hu, hmem⟩ := cReadGraph_mem_cPiSet extB' hlam ha
  obtain ⟨x, hx, hpair⟩ := (mem_cMapGraph_iff ef).mp hu.1
  have pe := pair_equiv_iff.mp hpair
  have hax : a ≈v x := singleton_equiv_iff.mp pe.1
  have haD : a ∈v D := (mem_congr_left hax).mpr hx
  have hrf : cReadGraph (cMapGraph D f) a ≈v f a :=
    equiv_trans (singleton_equiv_iff.mp pe.2) (ef x a hx haD (equiv_symm hax))
  have hca : cApp (cLam D f) a = cReadGraph (cMapGraph D f) a := by
    unfold cApp; rw [if_neg hns, hmg]
  exact ⟨haD, hca ▸ hrf, (mem_congr_left hrf).mp hmem⟩

theorem cPi_mem_cPropU_cod {A g a : Val} {B : Val → Val}
    (extB : FamilyExt A B) (hg : g ∈v cPi A B) (hp : cPi A B ∈v cPropU) (ha : a ∈v A) :
    B a ∈v cPropU := by
  by_cases hall : ∀ x, x ∈v A → B x ∈v cPropU
  · exact hall a ha
  · unfold cPi at hg hp
    rw [if_neg hall] at hg hp
    exact (starFree_piSet (cPiSet_familyExt extB) (cPropAt_mem_iff_star hp hg).2).elim

/-- Unrolling `AppChainValid` along an iterated application `f.mkApps args` when the
final result type is not in `cPropU` certifies every argument is data-applied. -/
theorem appChain_step_not_prop {M : CAtoms} {ρ : EnvVal} {f a : Term} {T : Val}
    (h : AppChainValid M ρ (.app f a) T) (hnp : ¬ T ∈v cPropU) :
    ∃ A' B', FamilyExt A' B' ∧ (∀ x, x ∈v A' → HGood (B' x)) ∧
      AppChainValid M ρ f (cPi A' B') ∧ AppChainValid M ρ a A' ∧
      B' (cEval M ρ a) ≈v T ∧ ¬ (cPi A' B' ∈v cPropU) ∧ ¬ (B' (cEval M ρ a) ∈v cPropU) := by
  obtain ⟨_, A', B', extB', hB', hf, ha, hBa⟩ := h
  have hnpB : ¬ (B' (cEval M ρ a) ∈v cPropU) := fun hbp => hnp ((mem_congr_left hBa).mp hbp)
  have hnpPi : ¬ (cPi A' B' ∈v cPropU) := fun hpp =>
    hnpB (cPi_mem_cPropU_cod extB' (appChainValid_mem hf) hpp (appChainValid_mem ha))
  exact ⟨A', B', extB', hB', hf, ha, hBa, hnpPi, hnpB⟩

/-- Semantic model obligations for an environment at source bound 2. -/
structure CEnvModel (M : CAtoms) (env : Env) : Prop where
  constTyped :
    ∀ {cid decl ls es instTy},
      env.lookup cid = some decl →
      decl.declaredEff.validate decl.effParams = true →
      ls.length = decl.levelParams → es.length = decl.effParams →
      (∀ l, l ∈ ls → l.inScope 0 = true) →
      (∀ l, l ∈ ls → evalLevel l ≤ 3) →
      (∀ e, e ∈ es → EffectWF e) →
      decl.ty.instLevelsAndEffs ls es = some instTy →
      ∀ ρ, EnvHGood ρ → M.const cid (ls.map evalLevel) ∈v cEval M ρ instTy
  deltaSound :
    ∀ {cid decl val ls es result},
      env.lookup cid = some decl →
      decl.kind = .def_ val true →
      val.instLevelsAndEffs ls es = some result →
      (∀ l, l ∈ ls → evalLevel l ≤ 3) →
      ∀ ρ, EnvHGood ρ → M.const cid (ls.map evalLevel) ≈v cEval M ρ result
  iotaSound :
    ∀ {rd cd : Decl} {ri : RecInfo} {ci : CtorInfo}
      {ls cls : List Level} {es : List TaintEffect}
      {rfs : List RecFieldInfo}
      {params minors indices fields ihs : List Term} {motive minor T : Term}
      {ctx : Ctx} {ρ : EnvVal},
      env.lookup rd.id = some rd → rd.kind = .recursor ri →
      env.lookup cd.id = some cd → cd.kind = .ctor ci →
      cls = ls.take cd.levelParams →
      Term.mapOption (instantiateRecField cls es) ci.recFields = some rfs →
      ci.indId = ri.indId → lookupItem ri.ctorIds ci.ctorIdx = some cd.id →
      params.length = ri.numParams → ci.numParams = ri.numParams →
      minors.length = ri.numMinors → indices.length = ri.numIndices →
      fields.length = ci.fields.length → lookupItem minors ci.ctorIdx = some minor →
      Term.mapOption
        (mkRecIH ((Term.const rd.id ls es).mkApps (params ++ [motive] ++ minors)) params fields)
        rfs = some ihs →
      ∀ {rTy cTy er ec e₁ e₂},
      HasTypeLe 2 env ctx (.const rd.id ls es) rTy er →
      HasTypeLe 2 env ctx (.const cd.id cls es) cTy ec →
      HasTypeLe 2 env ctx ((Term.const rd.id ls es).mkApps
        (params ++ [motive] ++ minors ++ indices ++
          [(Term.const cd.id cls es).mkApps (params ++ fields)])) T e₁ →
      HasTypeLe 2 env ctx (minor.mkApps (fields ++ ihs)) T e₂ →
      (∀ l, l ∈ ls → evalLevel l ≤ 3) →
      CtxValid M ctx ρ →
      AppChainValid M ρ
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)])) (cEval M ρ T) →
      AppChainValid M ρ (minor.mkApps (fields ++ ihs)) (cEval M ρ T) →
      cEval M ρ
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)])) ≈v
      cEval M ρ (minor.mkApps (fields ++ ihs))

private theorem typingLevelsLe_terms {b ctx e T} (h : typingLevelsLe b ctx e T = true) :
    termLevelsLe (b + 1) e = true ∧ termLevelsLe (b + 1) T = true := by
  unfold typingLevelsLe at h
  have h1 := and_true.mp h
  have h2 := and_true.mp h1.1
  exact ⟨h2.2, h1.2⟩

private theorem conversionLevelsLe_terms {b ctx x y T} (h : conversionLevelsLe b ctx x y T = true) :
    termLevelsLe (b + 1) x = true ∧ termLevelsLe (b + 1) y = true ∧ termLevelsLe (b + 1) T = true := by
  unfold conversionLevelsLe at h
  have h1 := and_true.mp h
  have h2 := typingLevelsLe_terms h1.1
  exact ⟨h2.1, h1.2, h2.2⟩

private theorem termLevelsLe_sort {k l} (h : termLevelsLe k (.sort l) = true) :
    evalLevel l ≤ k :=
  of_decide_eq_true (p := evalLevel l ≤ k) h

private theorem termLevelsLe_const {k cid ls es} (h : termLevelsLe k (.const cid ls es) = true) :
    ∀ l, l ∈ ls → evalLevel l ≤ k := fun l hl =>
  of_decide_eq_true (p := evalLevel l ≤ k) (all_true.mp h l hl)

private theorem levelsEq_map_eval : ∀ {ls ls' : List Level}, LevelsEq ls ls' →
    ls.map evalLevel = ls'.map evalLevel
  | [], [], _ => rfl
  | l :: ls, r :: rs, ⟨heq, hrest⟩ => by
    change evalLevel l :: ls.map evalLevel = evalLevel r :: rs.map evalLevel
    rw [show evalLevel l = evalLevel r from (levelEq_iff l r).mp heq (fun _ => 0),
        levelsEq_map_eval hrest]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem case_sortEq {M : CAtoms} {ctx : Ctx} {l₁ l₂ : Level} (heq : levelEq l₁ l₂ = true) :
    EqMotive M ctx (.sort l₁) (.sort l₂) := by
  intro _ _
  have hval : evalLevel l₁ = evalLevel l₂ := (levelEq_iff l₁ l₂).mp heq (fun _ => 0)
  change cSort (evalLevel l₁) ≈v cSort (evalLevel l₂)
  rw [hval]
  exact equiv_refl _

private theorem case_constCong {M : CAtoms} {ctx : Ctx} {cid : ConstId} {ls ls' : List Level}
    {es : List TaintEffect} (hls : LevelsEq ls ls') :
    EqMotive M ctx (.const cid ls es) (.const cid ls' es) := by
  intro _ _
  change M.const cid (ls.map evalLevel) ≈v M.const cid (ls'.map evalLevel)
  rw [levelsEq_map_eval hls]
  exact equiv_refl _

private theorem case_pi {M : CAtoms} {env : Env} {ctx : Ctx} {dom cod : Term}
    {u₁ u₂ : Level} {de : TaintEffect} {e₁ e₂ : TaintEffect}
    (hdom : HasTypeLe 2 env ctx dom (.sort u₁) e₁)
    (hcod : HasTypeLe 2 env (⟨dom, de, none⟩ :: ctx) cod (.sort u₂) e₂)
    (ihDom : TyMotive M ctx dom (.sort u₁))
    (ihCod : TyMotive M (⟨dom, de, none⟩ :: ctx) cod (.sort u₂))
    {r : RoleSlot} {le : TaintEffect} :
    TyMotive M ctx (.pi r de le dom cod) (.sort (.imax u₁ u₂)) := by
  intro ρ hctx
  have hd : evalLevel u₁ ≤ 3 := termLevelsLe_sort (typingLevelsLe_terms hdom.levels).2
  have hc : evalLevel u₂ ≤ 3 := termLevelsLe_sort (typingLevelsLe_terms hcod.levels).2
  have hA : cEval M ρ dom ∈v cSort (evalLevel u₁) := appChainValid_mem (ihDom ρ hctx)
  have hAg : HGood (cEval M ρ dom) := (cSort_mem_isHGoodType hA).1
  have hB : ∀ x, x ∈v cEval M ρ dom → cEval M (envExtend ρ x) cod ∈v cSort (evalLevel u₂) :=
    fun x hx => appChainValid_mem (ihCod (envExtend ρ x)
      (ctxValid_extend M hctx hx (hGood_mem hAg hx) (fun _ h => nomatch h)))
  change cPi (cEval M ρ dom) (fun x => cEval M (envExtend ρ x) cod) ∈v
    cSort (evalLevel (.imax u₁ u₂))
  rw [show evalLevel (.imax u₁ u₂) = imaxNat (evalLevel u₁) (evalLevel u₂) from
    imaxNat_eval (fun _ => 0) u₁ u₂]
  exact cPi_formation hd hc hA (cEval_familyExt M ρ cod _) hB

private theorem case_lam {M : CAtoms} {ctx : Ctx} {dom body cod : Term}
    {u : Level} {r : RoleSlot} {de ce : TaintEffect}
    (ihDom : TyMotive M ctx dom (.sort u))
    (ihBody : TyMotive M (⟨dom, de, none⟩ :: ctx) body cod) :
    TyMotive M ctx (.lam r de ce dom body) (.pi r de ce dom cod) := by
  intro ρ hctx
  have hA : cEval M ρ dom ∈v cSort (evalLevel u) := appChainValid_mem (ihDom ρ hctx)
  have hAg : HGood (cEval M ρ dom) := (cSort_mem_isHGoodType hA).1
  exact cLam_mem_cPi (cEval_familyExt M ρ cod _)
    (fun x hx => cEval_hGood M cod (envExtend_hGood hctx.1 (hGood_mem hAg hx)))
    (cEval_extOn M ρ body _)
    (fun x hx => appChainValid_mem (ihBody (envExtend ρ x)
      (ctxValid_extend M hctx hx (hGood_mem hAg hx) (fun _ h => nomatch h))))

private theorem case_app {M : CAtoms} {ctx : Ctx} {fn arg dom cod : Term}
    {r : RoleSlot} {de le : TaintEffect}
    (ihFn : TyMotive M ctx fn (.pi r de le dom cod))
    (ihArg : TyMotive M ctx arg dom) :
    TyMotive M ctx (.app fn arg) (cod.substTop arg) := by
  intro ρ hctx
  have hfn' := ihFn ρ hctx
  have harg' := ihArg ρ hctx
  have hAg : HGood (cEval M ρ dom) := cEval_hGood M dom hctx.1
  have hmem := cApp_mem (cEval_familyExt M ρ cod _) (appChainValid_mem hfn')
    (appChainValid_mem harg')
  have hsub := equiv_symm (cEval_substTop M ρ cod arg)
  exact ⟨(mem_congr_right hsub).mp hmem, cEval M ρ dom, fun x => cEval M (envExtend ρ x) cod,
    cEval_familyExt M ρ cod _,
    fun x hx => cEval_hGood M cod (envExtend_hGood hctx.1 (hGood_mem hAg hx)),
    hfn', harg', hsub⟩

private theorem case_letIn {M : CAtoms} {ctx : Ctx} {dom val body cod : Term} {preEff : TaintEffect}
    (ihVal : TyMotive M ctx val dom)
    (ihBody : TyMotive M (⟨dom, preEff, some val⟩ :: ctx) body cod) :
    TyMotive M ctx (.letIn dom val body) (cod.substTop val) := by
  intro ρ hctx
  have hv := appChainValid_mem (ihVal ρ hctx)
  have hvg : HGood (cEval M ρ val) := cEval_hGood M val hctx.1
  have hb := ihBody (envExtend ρ (cEval M ρ val))
    (ctxValid_extend M hctx hv hvg (fun _ h => by cases Option.some.inj h; exact equiv_refl _))
  change cEval M (envExtend ρ (cEval M ρ val)) body ∈v cEval M ρ (cod.substTop val)
  exact (mem_congr_right (equiv_symm (cEval_substTop M ρ cod val))).mp (appChainValid_mem hb)

private theorem case_piCong {M : CAtoms} {ctx : Ctx} {a a' b b' : Term} {r : RoleSlot} {de le : TaintEffect}
    (ihDom : EqMotive M ctx a a')
    (ihCod : EqMotive M (⟨a, de, none⟩ :: ctx) b b') :
    EqMotive M ctx (.pi r de le a b) (.pi r de le a' b') := by
  intro ρ hctx
  have hA := ihDom ρ hctx
  have hAg : HGood (cEval M ρ a) := cEval_hGood M a hctx.1
  exact cPi_congr (cEval_familyExt M ρ b _) (cEval_familyExt M ρ b' _) hA
    (fun x hx => ihCod (envExtend ρ x)
      (ctxValid_extend M hctx hx (hGood_mem hAg hx) (fun _ h => nomatch h)))

private theorem case_lamCong {M : CAtoms} {ctx : Ctx} {a a' b b' : Term} {r : RoleSlot} {de ce : TaintEffect}
    (ihDom : EqMotive M ctx a a')
    (ihBody : EqMotive M (⟨a, de, none⟩ :: ctx) b b') :
    EqMotive M ctx (.lam r de ce a b) (.lam r de ce a' b') := by
  intro ρ hctx
  have hA := ihDom ρ hctx
  have hAg : HGood (cEval M ρ a) := cEval_hGood M a hctx.1
  exact cLam_congr (cEval_extOn M ρ b _) (cEval_extOn M ρ b' _) hA
    (fun x hx => ihBody (envExtend ρ x)
      (ctxValid_extend M hctx hx (hGood_mem hAg hx) (fun _ h => nomatch h)))

private theorem case_beta {M : CAtoms} {ctx : Ctx} {dom body arg T : Term} {r : RoleSlot} {de ce : TaintEffect}
    (ihLhs : TyMotive M ctx (.app (.lam r de ce dom body) arg) T)
    (ihRhs : TyMotive M ctx (body.substTop arg) T) :
    EqMotive M ctx (.app (.lam r de ce dom body) arg) (body.substTop arg) := by
  intro ρ hctx
  obtain ⟨_, A', B', extB', _, hfn, harg, hBa⟩ := ihLhs ρ hctx
  have hrhs' : cEval M (envExtend ρ (cEval M ρ arg)) body ∈v B' (cEval M ρ arg) :=
    (mem_congr_right (equiv_symm hBa)).mp
      ((mem_congr_left (cEval_substTop M ρ body arg)).mp (appChainValid_mem (ihRhs ρ hctx)))
  exact equiv_trans
    (cApp_cLam_beta extB' (cEval_extOn M ρ body _) (appChainValid_mem hfn)
      (appChainValid_mem harg) hrhs')
    (equiv_symm (cEval_substTop M ρ body arg))

private theorem case_eta {M : CAtoms} {ctx : Ctx} {f dom cod : Term} {r : RoleSlot} {de le : TaintEffect}
    (ihF : TyMotive M ctx f (.pi r de le dom cod)) :
    EqMotive M ctx f (.lam r de le dom (.app (f.shift 1 0) (.var 0))) := by
  intro ρ hctx
  have hAg : HGood (cEval M ρ dom) := cEval_hGood M dom hctx.1
  have hfn := appChainValid_mem (ihF ρ hctx)
  have heta := cEta_equiv (cEval_familyExt M ρ cod _)
    (fun x hx => cEval_hGood M cod (envExtend_hGood hctx.1 (hGood_mem hAg hx))) hfn
  refine equiv_trans heta (cLam_congr (fun _ _ _ _ h => cApp_congr (equiv_refl _) h)
    (cEval_extOn M ρ _ _) (equiv_refl _) (fun x _ => ?_))
  exact cApp_congr (equiv_symm (cEval_shift M (envExtend ρ x) 1 f)) (equiv_refl x)

private theorem case_proofIrrel {M : CAtoms} {ctx : Ctx} {P t₁ t₂ : Term}
    (ihP : TyMotive M ctx P (.sort .zero))
    (ih1 : TyMotive M ctx t₁ P) (ih2 : TyMotive M ctx t₂ P) :
    EqMotive M ctx t₁ t₂ := by
  intro ρ hctx
  have hP' : cEval M ρ P ∈v cPropU := appChainValid_mem (ihP ρ hctx)
  have ht1 := (cPropAt_mem_iff_star hP' (appChainValid_mem (ih1 ρ hctx))).1
  have ht2 := (cPropAt_mem_iff_star hP' (appChainValid_mem (ih2 ρ hctx))).1
  exact equiv_trans ht1 (equiv_symm ht2)

/-- Main mutual soundness theorem for `HasTypeLe 2` and `DefEqLe 2` under any
`CEnvModel`. Zero `Marked` annotations; works directly on raw `Term`. -/
theorem carneiro_soundness_le {M : CAtoms} {env : Env} (hEnv : CEnvModel M env) :
    (∀ {ctx e T eff}, HasTypeLe 2 env ctx e T eff → TyMotive M ctx e T) ∧
    (∀ {ctx a b T eff}, DefEqLe 2 env ctx a b T eff → EqMotive M ctx a b) := by
  constructor
  · intro ctx e T eff h
    exact HasTypeLe.rec
      (motive_1 := fun ctx e T _ _ => TyMotive M ctx e T)
      (motive_2 := fun ctx a b _ _ _ => EqMotive M ctx a b)
      (fun hl _ _ _ => cSort_mem_succ hl)
      (fun hlook _ _ _ ρ hctx =>
        (mem_congr_right (equiv_symm (cEval_shift M ρ _ _))).mp (hctx.2 _ _ hlook).1)
      (fun hlook hval hll hel hls hes hinst _ _ hbd ρ hctx =>
        hEnv.constTyped hlook hval hll hel hls
          (termLevelsLe_const (typingLevelsLe_terms hbd).1) hes hinst ρ hctx.1)
      (fun hdom hcod _ _ _ _ ihDom ihCod => case_pi hdom hcod ihDom ihCod)
      (fun _ _ _ _ _ _ _ _ _ ihDom ihBody => case_lam ihDom ihBody)
      (fun _ _ _ _ _ ihFn ihArg => case_app ihFn ihArg)
      (fun _ _ _ _ _ _ _ ihVal ihBody => case_letIn ihVal ihBody)
      (fun _ _ _ _ _ _ ihE ihEq _ ρ hctx => appChainValid_congr (ihEq ρ hctx) (ihE ρ hctx))
      (fun _ _ _ _ _ => equiv_refl _)
      (fun _ _ ih ρ hctx => equiv_symm (ih ρ hctx))
      (fun _ _ _ _ ih1 ih2 ρ hctx => equiv_trans (ih1 ρ hctx) (ih2 ρ hctx))
      (fun _ heq _ => case_sortEq heq)
      (fun _ _ _ _ _ _ ihDom ihCod _ _ => case_piCong ihDom ihCod)
      (fun _ _ _ _ _ _ ihDom ihBody _ _ => case_lamCong ihDom ihBody)
      (fun _ _ _ _ _ _ ihF ihA _ _ ρ hctx => cApp_congr (ihF ρ hctx) (ihA ρ hctx))
      (fun hls _ _ _ _ _ _ => case_constCong hls)
      (fun _ _ _ _ ihLhs ihRhs => case_beta ihLhs ihRhs)
      (fun _ _ _ _ _ _ ρ _ => equiv_symm (cEval_substTop M ρ _ _))
      (fun hlook hval _ _ _ _ _ _ ρ hctx =>
        equiv_trans ((hctx.2 _ _ hlook).2 _ hval) (equiv_symm (cEval_shift M ρ _ _)))
      (fun hlook hkind hinst hconst _ _ _ _ _ ρ hctx =>
        hEnv.deltaSound hlook hkind hinst
          (termLevelsLe_const (typingLevelsLe_terms hconst.levels).1) ρ hctx.1)
      (fun hrd krd hcd kcd hcls hrfs hind hci hnp hncp hnm hni hnf hmin hihs hrt hct hlhs hrhs _ _ _ _ ihLhs ihRhs ρ hctx =>
        hEnv.iotaSound hrd krd hcd kcd hcls hrfs hind hci hnp hncp hnm hni hnf hmin hihs
          hrt hct hlhs hrhs (termLevelsLe_const (typingLevelsLe_terms hrt.levels).1) hctx (ihLhs ρ hctx) (ihRhs ρ hctx))
      (fun _ _ _ _ ihF _ => case_eta ihF)
      (fun _ _ _ _ _ ihP ih1 ih2 => case_proofIrrel ihP ih1 ih2)
      h
  · intro ctx a b T eff h
    exact DefEqLe.rec
      (motive_1 := fun ctx e T _ _ => TyMotive M ctx e T)
      (motive_2 := fun ctx a b _ _ _ => EqMotive M ctx a b)
      (fun hl _ _ _ => cSort_mem_succ hl)
      (fun hlook _ _ _ ρ hctx =>
        (mem_congr_right (equiv_symm (cEval_shift M ρ _ _))).mp (hctx.2 _ _ hlook).1)
      (fun hlook hval hll hel hls hes hinst _ _ hbd ρ hctx =>
        hEnv.constTyped hlook hval hll hel hls
          (termLevelsLe_const (typingLevelsLe_terms hbd).1) hes hinst ρ hctx.1)
      (fun hdom hcod _ _ _ _ ihDom ihCod => case_pi hdom hcod ihDom ihCod)
      (fun _ _ _ _ _ _ _ _ _ ihDom ihBody => case_lam ihDom ihBody)
      (fun _ _ _ _ _ ihFn ihArg => case_app ihFn ihArg)
      (fun _ _ _ _ _ _ _ ihVal ihBody => case_letIn ihVal ihBody)
      (fun _ _ _ _ _ _ ihE ihEq _ ρ hctx => appChainValid_congr (ihEq ρ hctx) (ihE ρ hctx))
      (fun _ _ _ _ _ => equiv_refl _)
      (fun _ _ ih ρ hctx => equiv_symm (ih ρ hctx))
      (fun _ _ _ _ ih1 ih2 ρ hctx => equiv_trans (ih1 ρ hctx) (ih2 ρ hctx))
      (fun _ heq _ => case_sortEq heq)
      (fun _ _ _ _ _ _ ihDom ihCod _ _ => case_piCong ihDom ihCod)
      (fun _ _ _ _ _ _ ihDom ihBody _ _ => case_lamCong ihDom ihBody)
      (fun _ _ _ _ _ _ ihF ihA _ _ ρ hctx => cApp_congr (ihF ρ hctx) (ihA ρ hctx))
      (fun hls _ _ _ _ _ _ => case_constCong hls)
      (fun _ _ _ _ ihLhs ihRhs => case_beta ihLhs ihRhs)
      (fun _ _ _ _ _ _ ρ _ => equiv_symm (cEval_substTop M ρ _ _))
      (fun hlook hval _ _ _ _ _ _ ρ hctx =>
        equiv_trans ((hctx.2 _ _ hlook).2 _ hval) (equiv_symm (cEval_shift M ρ _ _)))
      (fun hlook hkind hinst hconst _ _ _ _ _ ρ hctx =>
        hEnv.deltaSound hlook hkind hinst
          (termLevelsLe_const (typingLevelsLe_terms hconst.levels).1) ρ hctx.1)
      (fun hrd krd hcd kcd hcls hrfs hind hci hnp hncp hnm hni hnf hmin hihs hrt hct hlhs hrhs _ _ _ _ ihLhs ihRhs ρ hctx =>
        hEnv.iotaSound hrd krd hcd kcd hcls hrfs hind hci hnp hncp hnm hni hnf hmin hihs
          hrt hct hlhs hrhs (termLevelsLe_const (typingLevelsLe_terms hrt.levels).1) hctx (ihLhs ρ hctx) (ihRhs ρ hctx))
      (fun _ _ _ _ ihF _ => case_eta ihF)
      (fun _ _ _ _ _ ihP ih1 ih2 => case_proofIrrel ihP ih1 ih2)
      h

/-- Consistency immediately follows from any `CEnvModel` interpreting `Empty` (`id = 0`) as `empty`. -/
theorem consistency_of_cEnvModel {M : CAtoms} {env : Env} (hEnv : CEnvModel M env)
    (hEmpty : M.const 0 [] ≈v empty) :
    ¬ ∃ (e : Term) (eff : TaintEffect), HasTypeLe 2 env [] e (.const 0 [] []) eff := by
  intro ⟨e, eff, ht⟩
  have hm := appChainValid_mem ((carneiro_soundness_le hEnv).1 ht (fun _ => empty) (ctxValid_nil M))
  exact not_mem_empty _ ((mem_congr_right hEmpty).mp hm)

/-! ### 7. Standard data and recursors -/

noncomputable section

def cBoolAt : AczelV.{u} := upair v0At v1At
abbrev cBool := cBoolAt.{3}

def cNatVal : Nat → AczelV.{u}
  | 0 => empty
  | n + 1 => singleton (cNatVal n)

def cNatAt : AczelV.{u} := .mk (ULift.{u} Nat) (fun n => cNatVal n.down)
abbrev cNat := cNatAt.{3}

theorem mem_cNat_iff {x : AczelV.{u}} : x ∈v cNatAt ↔ ∃ n, x ≈v cNatVal n :=
  ⟨fun ⟨i, he⟩ => ⟨i.down, he⟩, fun ⟨n, he⟩ => ⟨⟨n⟩, he⟩⟩

theorem cNatVal_injective (m n : Nat) (h : cNatVal.{u} m ≈v cNatVal n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (not_mem_empty _ ((mem_congr_right h).mpr
        (mem_singleton_iff.mpr (equiv_refl (cNatVal n))))).elim
  | succ m ih =>
    cases n with
    | zero => exact (not_mem_empty _ ((mem_congr_right h).mp
        (mem_singleton_iff.mpr (equiv_refl (cNatVal m))))).elim
    | succ n => exact congrArg Nat.succ (ih n (singleton_equiv_iff.mp h))

theorem cNatVal_not_star : ∀ n, ¬ cNatVal.{u} n ≈v starAt
  | 0 => empty_not_equiv_starAt
  | _ + 1 => singleton_not_equiv_starAt _

theorem cNatVal_hGood : ∀ n, HGood (cNatVal.{u} n)
  | 0 => hGood_empty
  | n + 1 => hGood_singleton (cNatVal_hGood n)

theorem cNat_hGood : HGood cNatAt.{u} := by
  refine ⟨.inr (fun hs => ?_), fun i => cNatVal_hGood i.down⟩
  obtain ⟨n, hn⟩ := mem_cNat_iff.mp hs
  exact cNatVal_not_star n (equiv_symm hn)

theorem cNat_not_star : ¬ cNatAt.{u} ≈v starAt := by
  intro he
  have hm : cNatVal 3 ∈v starAt := (mem_congr_right he).mp ⟨⟨3⟩, equiv_refl _⟩
  rcases mem_starAt_iff.mp hm with h | h | h
  · exact (by decide : 3 ≠ 2) (cNatVal_injective 3 2 h)
  · exact (by decide : 3 ≠ 0) (cNatVal_injective 3 0 h)
  · exact (by decide : 3 ≠ 1) (cNatVal_injective 3 1 h)

theorem liftV_cNatVal : ∀ n, liftV (cNatVal.{u} n) ≈v cNatVal n
  | 0 => liftV_empty
  | n + 1 => equiv_trans (liftV_singleton _) (singleton_equiv_iff.mpr (liftV_cNatVal n))

theorem liftV_cNat : liftV cNatAt.{u} ≈v cNatAt :=
  ⟨fun i => ⟨⟨i.down.down⟩, liftV_cNatVal _⟩, fun j => ⟨⟨⟨j.down⟩⟩, liftV_cNatVal _⟩⟩

private theorem small_mem_cSort1 {a₀ : AczelV.{0}} {a₁ : AczelV.{1}} {a₂ : AczelV.{2}}
    {a₃ : Val} (h₀ : liftV a₀ ≈v a₁) (h₁ : liftV a₁ ≈v a₂) (h₂ : liftV a₂ ≈v a₃)
    (hg : IsHGoodType a₃) : a₃ ∈v cSort1 :=
  mem_cSort1_iff.mpr ⟨(mem_congr_left (equiv_trans (liftV_equiv_iff.mpr
    (equiv_trans (liftV_equiv_iff.mpr h₀) h₁)) h₂)).mp
    (liftV_mem_iff.mpr (liftV_mem_iff.mpr (liftV_mem_typeU a₀))), hg⟩

theorem cNat_mem_cSort1 : cNat ∈v cSort1 :=
  small_mem_cSort1 liftV_cNat liftV_cNat liftV_cNat ⟨cNat_hGood, cNat_not_star⟩

theorem v1_mem_cSort1 : v1 ∈v cSort1 := small_mem_cSort1 liftV_v1At liftV_v1At liftV_v1At
  ⟨hGood_v1At, singleton_not_equiv_starAt _⟩

theorem cBool_hGood : HGood cBoolAt.{u} := hGood_upair hGood_empty hGood_v1At
  empty_not_equiv_starAt (singleton_not_equiv_starAt _)

theorem liftV_cBool : liftV cBoolAt.{u} ≈v cBoolAt :=
  equiv_trans (liftV_upair _ _) (upair_congr liftV_empty liftV_v1At)

theorem cBool_mem_cSort1 : cBool ∈v cSort1 := small_mem_cSort1 liftV_cBool liftV_cBool liftV_cBool
  ⟨cBool_hGood, upair_not_equiv_starAt _ _⟩

noncomputable def cNatRecFun (mz ms : Val) : Nat → Val
  | 0 => mz
  | n + 1 => cApp (cApp ms (cNatVal n)) (cNatRecFun mz ms n)

open Classical in
noncomputable def cNatRecAt (mz ms x : Val) : Val :=
  if h : ∃ n, x ≈v cNatVal n then cNatRecFun mz ms (choose h) else empty

theorem cNatRecAt_eq (mz ms : Val) {x : Val} {n : Nat} (hx : x ≈v cNatVal n) :
    cNatRecAt mz ms x = cNatRecFun mz ms n := by
  have hex : ∃ k, x ≈v cNatVal k := ⟨n, hx⟩
  rw [cNatRecAt, dif_pos hex, cNatVal_injective _ n (equiv_trans (equiv_symm (Classical.choose_spec hex)) hx)]

def cAccRel (A R y z : Val) : Prop := y ∈v A ∧ star ∈v cApp (cApp R y) z

abbrev cEdge (R y z : Val) := cApp (cApp R y) z

open Classical in
noncomputable def cAccRecFun (A R m x : Val) (h : Acc (cAccRel A R) x) : Val :=
  Acc.recOn (motive := fun _ _ => Val) h fun z _ ih =>
    cApp (cApp (cApp m z) star) (cLam A (fun y => cLam (cEdge R y z) (fun _ =>
      if hy : cAccRel A R y z then ih y hy else empty)))

open Classical in
noncomputable def cAccRecAt (A R m x : Val) : Val :=
  if h : Acc (cAccRel A R) x then cAccRecFun A R m x h else empty

theorem cAccRecFun_hGood {A R m x : Val} (hm : HGood m) (h : Acc (cAccRel A R) x) :
    HGood (cAccRecFun A R m x h) := by
  cases h
  exact cApp_hGood (cApp_hGood (cApp_hGood hm))

abbrev cMotive (D : Val) (level : Nat) := cPi D (fun _ => cSort level)
abbrev cNatStep (motive : Val) := cPi cNat (fun x =>
  cPi (cApp motive x) (fun _ => cApp motive (singleton x)))
abbrev cEqV (a b : Val) := cProp (a ≈v b)
abbrev cEqMotive (A : Val) (level : Nat) := cPi A (fun a => cPi A (fun b =>
  cPi (cEqV a b) (fun _ => cSort level)))
abbrev cEqMinor (A motive : Val) := cPi A (fun a => cApp (cApp (cApp motive a) a) star)
abbrev cRelType (A : Val) := cPi A (fun _ => cPi A (fun _ => cPropU))
abbrev cAccV (A R x : Val) := cProp (Acc (cAccRel A R) x)
abbrev cAccMotive (A R : Val) (level : Nat) := cPi A (fun x => cPi (cAccV A R x) (fun _ => cSort level))
abbrev cAccPred (A R x : Val) := cPi A (fun y => cPi (cEdge R y x) (fun _ => cAccV A R y))
abbrev cAccIH (A R motive x : Val) := cPi A (fun y => cPi (cEdge R y x)
  (fun _ => cApp (cApp motive y) star))
abbrev cAccMinor (A R motive : Val) := cPi A (fun x => cPi (cAccPred A R x)
  (fun _ => cPi (cAccIH A R motive x) (fun _ => cApp (cApp motive x) star)))

open Classical in
noncomputable def stdConst : ConstId → List Nat → Val
  | 0, _ => empty
  | 1, _ => star
  | 2, _ => v1
  | 3, _ => v0
  | 4, levels => cLam (cMotive v1 (levels.headD 0)) (fun motive => cLam (cApp motive v0)
      (fun minor => cLam v1 (fun _ => minor)))
  | 5, _ => cBool
  | 6, _ => v0
  | 7, _ => v1
  | 8, levels => cLam (cMotive cBool (levels.headD 0)) (fun motive => cLam (cApp motive v0)
      (fun mf => cLam (cApp motive v1) (fun mt => cLam cBool (fun b => if b ≈v v0 then mf else mt))))
  | 9, _ => cNat
  | 10, _ => cNatVal 0
  | 11, _ => cLam cNat singleton
  | 12, levels => cLam (cMotive cNat (levels.headD 0)) (fun motive => cLam (cApp motive v0)
      (fun mz => cLam (cNatStep motive) (fun ms => cLam cNat (cNatRecAt mz ms))))
  | 13, _ => cLam cPropU (fun P => cLam cPropU (fun Q => cProp (star ∈v P ∨ star ∈v Q)))
  | 14, _ | 15, _ | 16, _ | 18, _ | 21, _ => star
  | 17, [level] => cLam (cSort level) (fun A => cLam A (fun a => cLam A (cEqV a)))
  | 19, levels => cLam (cSort (levels.headD 0)) (fun A => cLam (cEqMotive A (levels[1]?.getD 0))
      (fun motive => cLam (cEqMinor A motive) (fun m => cLam A (fun a => cLam A (fun b =>
        cLam (cEqV a b) (fun _ => cApp m a))))))
  | 20, [level] => cLam (cSort level) (fun A => cLam (cRelType A) (fun R => cLam A (cAccV A R)))
  | 22, levels => cLam (cSort (levels.headD 0)) (fun A => cLam (cRelType A) (fun R =>
      cLam (cAccMotive A R (levels[1]?.getD 0)) (fun motive => cLam (cAccMinor A R motive) (fun m =>
        cLam A (fun x => cLam (cAccV A R x) (fun _ => cAccRecAt A R m x))))))
  | _, _ => empty

private theorem cAccRel_congr {A A' R R' y y' z z' : Val}
    (hA : A ≈v A') (hR : R ≈v R') (hy : y ≈v y') (hz : z ≈v z') :
    cAccRel A R y z ↔ cAccRel A' R' y' z' :=
  and_congr ((mem_congr_left hy).trans (mem_congr_right hA))
    (mem_congr_right (cApp_congr (cApp_congr hR hy) hz))

private theorem acc_transport {A A' R R' x : Val} (hA : A ≈v A') (hR : R ≈v R')
    (h : Acc (cAccRel A R) x) : ∀ x', x ≈v x' → Acc (cAccRel A' R') x' := by
  induction h with
  | intro z _ ih =>
    intro z' hz
    exact .intro _ (fun y hy => ih y ((cAccRel_congr hA hR (equiv_refl y) hz).mpr hy) y (equiv_refl y))

private theorem cAcc_congr {A A' R R' x x' : Val} (hA : A ≈v A') (hR : R ≈v R') (hx : x ≈v x') :
    Acc (cAccRel A R) x ↔ Acc (cAccRel A' R') x' :=
  ⟨fun h => acc_transport hA hR h _ hx, fun h => acc_transport (equiv_symm hA)
    (equiv_symm hR) h _ (equiv_symm hx)⟩

private theorem cPi_rel {A A' : Val} {B B' : Val → Val} (hA : A ≈v A')
    (hB : ∀ x y, x ≈v y → B x ≈v B' y) : cPi A B ≈v cPi A' B' :=
  cPi_congr (fun x y _ _ h => equiv_trans (hB x y h) (equiv_symm (hB y y (equiv_refl y))))
    (fun x y _ _ h => equiv_trans (equiv_symm (hB x x (equiv_refl x))) (hB x y h)) hA
    (fun x _ => hB x x (equiv_refl x))

private theorem cLam_rel {A A' : Val} {B B' : Val → Val} (hA : A ≈v A')
    (hB : ∀ x y, x ≈v y → B x ≈v B' y) : cLam A B ≈v cLam A' B' :=
  cLam_congr (fun x y _ _ h => equiv_trans (hB x y h) (equiv_symm (hB y y (equiv_refl y))))
    (fun x y _ _ h => equiv_trans (equiv_symm (hB x x (equiv_refl x))) (hB x y h)) hA
    (fun x _ => hB x x (equiv_refl x))

theorem cAccRecFun_congr {A A' R R' m m' x : Val} (hA : A ≈v A') (hR : R ≈v R') (hm : m ≈v m')
    (h : Acc (cAccRel A R) x) : ∀ {x'}, x ≈v x' → ∀ h' : Acc (cAccRel A' R') x',
      cAccRecFun A R m x h ≈v cAccRecFun A' R' m' x' h' := by
  induction h with
  | intro z pred ih =>
    intro z' hz h'
    cases h' with
    | intro _ pred' =>
      apply cApp_congr (cApp_congr (cApp_congr hm hz) (equiv_refl star))
      apply cLam_rel hA
      intro y y' hy
      apply cLam_rel (cApp_congr (cApp_congr hR hy) hz)
      intro _ _ _
      have edge := cAccRel_congr hA hR hy hz
      by_cases h : cAccRel A R y z
      · simp only [dif_pos h, dif_pos (edge.mp h)]
        exact ih y h hy (pred' y' (edge.mp h))
      · simp only [dif_neg h, dif_neg (fun h' => h (edge.mpr h'))]
        exact equiv_refl _

private theorem cNatRecAt_hGood {mz ms x : Val} (hz : HGood mz) (hs : HGood ms) :
    HGood (cNatRecAt mz ms x) := by
  unfold cNatRecAt
  split
  · generalize Classical.choose _ = n
    cases n with
    | zero => exact hz
    | succ _ => exact cApp_hGood (cApp_hGood hs)
  · exact hGood_empty

private theorem cAccRecAt_hGood {A R m x : Val} (hm : HGood m) : HGood (cAccRecAt A R m x) := by
  unfold cAccRecAt
  split
  · exact cAccRecFun_hGood hm _
  · exact hGood_empty

private theorem equiv_rel {a b a' b' : Val} (ha : a ≈v a') (hb : b ≈v b') :
    (a ≈v b) ↔ (a' ≈v b') :=
  ⟨fun h => equiv_trans (equiv_symm ha) (equiv_trans h hb),
    fun h => equiv_trans ha (equiv_trans h (equiv_symm hb))⟩

local macro "semCong" : tactic => `(tactic| repeat' first
  | assumption | exact equiv_refl _ | apply cApp_congr | (apply cPi_rel; rotate_left; intro _ _ _)
  | (apply cLam_rel; rotate_left; intro _ _ _) | apply singleton_equiv_iff.mpr
  | apply cPropAt_equiv_iff.mpr | apply equiv_rel | apply cAcc_congr)

private theorem lam_good {D : Val} {f : Val → Val} (hd : HGood D)
    (hf : ∀ x, HGood x → HGood (f x)) : HGood (cLam D f) :=
  cLam_hGood hd (fun x hx => hf x (hGood_mem hd hx))

private theorem pi_good {D : Val} {f : Val → Val} (hd : HGood D)
    (he : ∀ x y, x ≈v y → f x ≈v f y) (hf : ∀ x, HGood x → HGood (f x)) : HGood (cPi D f) :=
  cPi_hGood hd (fun x y _ _ => he x y) (fun x hx => hf x (hGood_mem hd hx))

local macro "semGood" : tactic => `(tactic| repeat' first
  | assumption | exact hGood_empty | exact hGood_starAt | exact hGood_v1At
  | exact cNat_hGood | exact cBool_hGood | exact hGood_cPropUAt | exact hGood_cPropAt _
  | exact (isHGoodType_cSort _).1 | apply cNatRecAt_hGood | apply cAccRecAt_hGood
  | apply cApp_hGood | apply hGood_singleton
  | (apply lam_good; rotate_left; intro _ _)
  | (apply pi_good; case he => intro _ _ _; semCong; done)
  | intro _ _
  | (split <;> assumption))

set_option maxRecDepth 2048 in
theorem stdConst_hGood (cid : ConstId) (ns : List Nat) : HGood (stdConst cid ns) := by
  unfold stdConst
  split <;> semGood

def stdAtoms : CAtoms := ⟨stdConst, stdConst_hGood⟩

private theorem star_pi {D : Val} {B : Val → Val} (hp : ∀ x, x ∈v D → B x ∈v cPropU)
    (hs : ∀ x, x ∈v D → star ∈v B x) : star ∈v cPi D B := by
  rw [cPi, if_pos hp]
  exact mem_cPropAt_iff.mpr ⟨equiv_refl _, hs⟩

private theorem pi_prop {D : Val} {B : Val → Val} (hp : ∀ x, x ∈v D → B x ∈v cPropU) :
    cPi D B ∈v cPropU := by rw [cPi, if_pos hp]; exact cPropAt_mem_cPropUAt _

private theorem lam_typed {D : Val} {B f : Val → Val} (hd : HGood D)
    (eb : FamilyExt D B) (ef : ExtOn D f) (hb : ∀ x, HGood x → HGood (B x))
    (hf : ∀ x, x ∈v D → HGood x → f x ∈v B x) : cLam D f ∈v cPi D B :=
  cLam_mem_cPi eb (fun x hx => hb x (hGood_mem hd hx)) ef (fun x hx => hf x hx (hGood_mem hd hx))

private theorem succ_read {x : Val} (hx : x ∈v cNat) : cApp (stdConst 11 []) x ≈v singleton x :=
  cApp_cLam_direct (fun _ _ _ _ he => singleton_equiv_iff.mpr he) hx

open Classical in
private theorem boolBranch_congr {b b' f f' t t' : Val}
    (hb : b ≈v b') (hf : f ≈v f') (ht : t ≈v t') :
    (if b ≈v v0 then f else t) ≈v (if b' ≈v v0 then f' else t') := by
  classical
  by_cases he : b ≈v v0
  · rw [if_pos he, if_pos (equiv_trans (equiv_symm hb) he)]; exact hf
  · rw [if_neg he, if_neg (fun h => he (equiv_trans hb h))]; exact ht

private theorem natRec_congr {mz mz' ms ms' : Val} (hz : mz ≈v mz') (hs : ms ≈v ms') :
    ∀ n, cNatRecFun mz ms n ≈v cNatRecFun mz' ms' n
  | 0 => hz
  | n + 1 => cApp_congr (cApp_congr hs (equiv_refl _)) (natRec_congr hz hs n)

private theorem natRecAt_congr {mz mz' ms ms' x x' : Val} (hz : mz ≈v mz') (hs : ms ≈v ms')
    (hx : x ≈v x') : cNatRecAt mz ms x ≈v cNatRecAt mz' ms' x' := by
  by_cases hn : ∃ n, x ≈v cNatVal n
  · obtain ⟨n, hn⟩ := hn
    rw [cNatRecAt_eq _ _ hn, cNatRecAt_eq _ _ (equiv_trans (equiv_symm hx) hn)]
    exact natRec_congr hz hs n
  · rw [cNatRecAt, dif_neg hn, cNatRecAt, dif_neg (fun ⟨n, he⟩ => hn ⟨n, equiv_trans hx he⟩)]
    exact equiv_refl _

private theorem cAccRecAt_congr {A A' R R' m m' x x' : Val} (hA : A ≈v A') (hR : R ≈v R')
    (hm : m ≈v m') (hx : x ≈v x') : cAccRecAt A R m x ≈v cAccRecAt A' R' m' x' := by
  have he := cAcc_congr hA hR hx
  by_cases h : Acc (cAccRel A R) x
  · rw [cAccRecAt, dif_pos h, cAccRecAt, dif_pos (he.mp h)]
    exact cAccRecFun_congr hA hR hm _ hx _
  · rw [cAccRecAt, dif_neg h, cAccRecAt, dif_neg (fun h' => h (he.mpr h'))]
    exact equiv_refl _

private theorem natRecAt_typed {m mz ms x : Val} (hz : mz ∈v cApp m v0) (hs : ms ∈v cNatStep m)
    (hx : x ∈v cNat) : cNatRecAt mz ms x ∈v cApp m x := by
  obtain ⟨n, hn⟩ := mem_cNat_iff.mp hx
  rw [cNatRecAt_eq _ _ hn]
  apply (mem_congr_right (cApp_congr (equiv_refl m) hn)).mpr
  clear hn hx x
  induction n with
  | zero => exact hz
  | succ k ih =>
    have step := cApp_mem (B := fun x => cPi (cApp m x) (fun _ => cApp m (singleton x)))
      (by intro _ _ _ _ _; semCong) hs (mem_cNat_iff.mpr ⟨k, equiv_refl _⟩)
    exact cApp_mem (B := fun _ => cApp m (singleton (cNatVal k))) (fun _ _ _ _ _ => equiv_refl _) step ih

def StdInstance (cid : Nat) (levels : List Level) : Prop :=
  ∃ decl ty, VerifiedEnv.standard.lookup cid = some decl ∧
    decl.ty.instLevelsAndEffs levels [] = some ty ∧
    ∀ ρ, stdConst cid (levels.map evalLevel) ∈v cEval stdAtoms ρ ty

open Classical in
private theorem boolBranch_typed {b mf mt m : Val} (hb : b ∈v cBool)
    (hf : mf ∈v cApp m v0) (ht : mt ∈v cApp m v1) :
    (if b ≈v v0 then mf else mt) ∈v cApp m b := by
  by_cases he : b ≈v v0
  · rw [if_pos he]; exact (mem_congr_right (cApp_congr (equiv_refl m) he)).mpr hf
  · rw [if_neg he]
    exact (mem_congr_right (cApp_congr (equiv_refl m) ((mem_upair_iff.mp hb).resolve_left he))).mpr ht

private theorem sem_mem_congr {x X y Y : Val} (hx : x ≈v y) (hX : X ≈v Y) :
    (x ∈v X) ↔ (y ∈v Y) := (mem_congr_left hx).trans (mem_congr_right hX)

local macro "stdCong" : tactic => `(tactic| repeat' first
  | assumption | exact equiv_refl _ | exact Iff.rfl | apply cApp_congr
  | (apply cPi_rel; rotate_left; intro _ _ _) | (apply cLam_rel; rotate_left; intro _ _ _)
  | apply singleton_equiv_iff.mpr | apply boolBranch_congr | apply natRecAt_congr | apply cAccRecAt_congr
  | apply cPropAt_equiv_iff.mpr | apply equiv_rel | apply cAcc_congr | apply or_congr | apply sem_mem_congr)

local macro "stdLam" : tactic => `(tactic| (
  apply lam_typed
  case hd => semGood; done
  case eb => intro _ _ _ _ _; stdCong; done
  case ef => intro _ _ _ _ _; stdCong; done
  case hb => intro _ _; semGood; done
  intro))

local macro "instanceStart" : tactic => `(tactic| (refine ⟨_, _, rfl, rfl, ?_⟩; intro ρ))

theorem empty_instances (l : Level) : StdInstance 0 [] ∧ StdInstance 1 [l] := by
  constructor
  · instanceStart; exact mem_cPropUAt_iff.mpr (.inl (equiv_refl _))
  · instanceStart
    change star ∈v cPi (cMotive empty (evalLevel l)) (fun m => cPi empty (fun x => cApp m x))
    exact star_pi (fun _ _ => pi_prop (fun _ h => (not_mem_empty _ h).elim))
      (fun _ _ => star_pi (fun _ h => (not_mem_empty _ h).elim) (fun _ h => (not_mem_empty _ h).elim))

theorem unit_instances (l : Level) : StdInstance 2 [] ∧ StdInstance 3 [] ∧ StdInstance 4 [l] := by
  refine ⟨?_, ?_, ?_⟩
  · instanceStart; exact v1_mem_cSort1
  · instanceStart; exact mem_singleton_iff.mpr (equiv_refl _)
  · instanceStart
    change cLam _ _ ∈v cPi (cMotive v1 (evalLevel l)) (fun m => cPi (cApp m v0)
      (fun _ => cPi v1 (fun x => cApp m x)))
    stdLam; intro _ _; stdLam; intro hm _; stdLam; intro hx _
    exact (mem_congr_right (cApp_congr (equiv_refl _) (mem_singleton_iff.mp hx))).mpr hm

theorem bool_instances (l : Level) : StdInstance 5 [] ∧ StdInstance 6 [] ∧ StdInstance 7 [] ∧
    StdInstance 8 [l] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · instanceStart; exact cBool_mem_cSort1
  · instanceStart; exact mem_upair_iff.mpr (.inl (equiv_refl _))
  · instanceStart; exact mem_upair_iff.mpr (.inr (equiv_refl _))
  · instanceStart
    change cLam _ _ ∈v cPi (cMotive cBool (evalLevel l)) (fun m => cPi (cApp m v0)
      (fun _ => cPi (cApp m v1) (fun _ => cPi cBool (fun x => cApp m x))))
    stdLam; intro _ _; stdLam; intro hf _; stdLam; intro ht _; stdLam; intro hx _
    exact boolBranch_typed hx hf ht

private abbrev natStepRaw (m : Val) := cPi cNat (fun x => cPi (cApp m x)
  (fun _ => cApp m (cApp (stdConst 11 []) x)))

private theorem natStep_eq {m m' : Val} (hm : m ≈v m') : cNatStep m ≈v natStepRaw m' := by
  apply cPi_congr (A := cNat) (A' := cNat) (by intro _ _ _ _ _; stdCong)
    (by intro _ _ _ _ _; stdCong) (equiv_refl cNat)
  intro x hx
  exact cPi_rel (cApp_congr hm (equiv_refl x)) (fun _ _ _ => cApp_congr hm (equiv_symm (succ_read hx)))

theorem nat_instances (l : Level) : StdInstance 9 [] ∧ StdInstance 10 [] ∧ StdInstance 11 [] ∧
    StdInstance 12 [l] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · instanceStart; exact cNat_mem_cSort1
  · instanceStart; exact mem_cNat_iff.mpr ⟨0, equiv_refl _⟩
  · instanceStart
    change cLam cNat singleton ∈v cPi cNat (fun _ => cNat)
    stdLam; intro hx _
    obtain ⟨k, he⟩ := mem_cNat_iff.mp hx
    exact mem_cNat_iff.mpr ⟨k+1, singleton_equiv_iff.mpr he⟩
  · instanceStart
    let recTy := fun (step : Val → Val) => cPi (cMotive cNat (evalLevel l)) (fun m => cPi (cApp m v0)
      (fun _ => cPi (step m) (fun _ => cPi cNat (fun x => cApp m x))))
    change stdConst 12 [evalLevel l] ∈v recTy natStepRaw
    have eqTy : recTy cNatStep ≈v recTy natStepRaw := by
      apply cPi_rel (equiv_refl _); intro m m' hm
      apply cPi_rel (cApp_congr hm (equiv_refl _)); intro _ _ _
      apply cPi_rel (natStep_eq hm); intro _ _ _; stdCong
    apply (mem_congr_right eqTy).mp
    change cLam _ _ ∈v cPi _ _
    stdLam; intro _ _; stdLam; intro hz _; stdLam; intro hs _; stdLam; intro hx _
    exact natRecAt_typed hz hs hx

private def TrueProp (D : Val) := D ∈v cPropU ∧ star ∈v D

private theorem true_pi {D : Val} {B : Val → Val} (h : ∀ x, x ∈v D → TrueProp (B x)) :
    TrueProp (cPi D B) := ⟨pi_prop (fun x hx => (h x hx).1),
      star_pi (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)⟩

private theorem cApp_star (a : Val) : cApp star a = star := by rw [cApp, if_pos (equiv_refl _)]

private abbrev orRaw (p q : Val) := cApp (cApp (stdConst 13 []) p) q

private theorem or_read {p q : Val} (hp : p ∈v cPropU) (hq : q ∈v cPropU) :
    orRaw p q ≈v cProp (star ∈v p ∨ star ∈v q) := by
  have first := cApp_cLam_direct (f := fun P => cLam cPropU (fun Q => cProp (star ∈v P ∨ star ∈v Q)))
    (by intro _ _ _ _ _; stdCong) hp
  exact equiv_trans (cApp_congr first (equiv_refl q))
    (cApp_cLam_direct (by intro _ _ _ _ _; stdCong) hq)

private theorem true_or {p q : Val} (hp : p ∈v cPropU) (hq : q ∈v cPropU)
    (h : star ∈v p ∨ star ∈v q) : TrueProp (orRaw p q) := by
  have he := or_read hp hq
  exact ⟨(mem_congr_left he).mpr (cPropAt_mem_cPropUAt _),
    (mem_congr_right he).mpr (mem_cPropAt_iff.mpr ⟨equiv_refl _, h⟩)⟩

theorem or_instances : StdInstance 13 [] ∧ StdInstance 14 [] ∧ StdInstance 15 [] ∧
    StdInstance 16 [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · instanceStart
    change cLam _ _ ∈v cPi cPropU (fun _ => cPi cPropU (fun _ => cPropU))
    stdLam; intro _ _; stdLam; intro _ _; exact cPropAt_mem_cPropUAt _
  · instanceStart
    change star ∈v cPi cPropU (fun p => cPi cPropU (fun q => cPi p (fun _ => orRaw p q)))
    exact (true_pi (fun _ hp => true_pi (fun _ hq => true_pi (fun _ hw =>
      true_or hp hq (.inl (cPropAt_mem_iff_star hp hw).2))))).2
  · instanceStart
    change star ∈v cPi cPropU (fun p => cPi cPropU (fun q => cPi q (fun _ => orRaw p q)))
    exact (true_pi (fun _ hp => true_pi (fun _ hq => true_pi (fun _ hw =>
      true_or hp hq (.inr (cPropAt_mem_iff_star hq hw).2))))).2
  · instanceStart
    change star ∈v cPi cPropU (fun p => cPi cPropU (fun q => cPi (cMotive (orRaw p q) 0)
      (fun m => cPi (cPi p (fun z => cApp m (cApp (cApp (cApp star p) q) z)))
        (fun _ => cPi (cPi q (fun z => cApp m (cApp (cApp (cApp star p) q) z)))
          (fun _ => cPi (orRaw p q) (fun x => cApp m x))))))
    simp only [cApp_star]
    apply And.right (a := _ ∈v cPropU)
    change TrueProp _
    apply true_pi; intro p hp; apply true_pi; intro q hq; apply true_pi; intro m hm
    apply true_pi; intro left hl; apply true_pi; intro right hr; apply true_pi; intro x hx
    have propM := cApp_mem (B := fun _ => cPropU) (fun _ _ _ _ _ => equiv_refl _) hm hx
    obtain ⟨he, truth⟩ := mem_cPropAt_iff.mp ((mem_congr_right (or_read hp hq)).mp hx)
    refine ⟨propM, (mem_congr_right (cApp_congr (equiv_refl m) he)).mpr ?_⟩
    have propS := (mem_congr_left (cApp_congr (equiv_refl m) he)).mp propM
    cases truth with
    | inl h => exact (cPropAt_mem_iff_star propS (cApp_mem (B := fun _ => cApp m star)
        (fun _ _ _ _ _ => equiv_refl _) hl h)).2
    | inr h => exact (cPropAt_mem_iff_star propS (cApp_mem (B := fun _ => cApp m star)
        (fun _ _ _ _ _ => equiv_refl _) hr h)).2

/-! ### 8. Computation in the unindexed fragment -/

private def Spine {M : CAtoms} (ρ : EnvVal) (t : Term) :=
  ∃ T, AppChainValid M ρ t T ∧ ¬ T ∈v cPropU

private theorem Spine.fn {M ρ f a} (h : Spine (M := M) ρ (.app f a)) : Spine (M := M) ρ f := by
  obtain ⟨_, hs, hp⟩ := h
  obtain ⟨D, B, _, _, hf, _, _, hn, _⟩ := appChain_step_not_prop hs hp
  exact ⟨cPi D B, hf, hn⟩

private theorem Spine.beta {M ρ f a D body} (h : Spine (M := M) ρ (.app f a))
    (he : cEval M ρ f ≈v cLam D body) (extBody : ExtOn D body) :
    cEval M ρ a ∈v D ∧ cEval M ρ (.app f a) ≈v body (cEval M ρ a) := by
  obtain ⟨_, hs, hp⟩ := h
  obtain ⟨_, _, extB, _, hf, ha, _, _, hnp⟩ := appChain_step_not_prop hs hp
  have red := cApp_cLam_data extB extBody ((mem_congr_left he).mp (appChainValid_mem hf))
    (appChainValid_mem ha) hnp
  exact ⟨red.1, equiv_trans (cApp_congr he (equiv_refl _)) red.2.1⟩

private theorem Spine.arg_of_not_star {M ρ f a} (h : Spine (M := M) ρ (.app f a))
    (hn : ¬ cEval M ρ a ≈v star) : Spine (M := M) ρ a := by
  obtain ⟨_, hs, hp⟩ := h
  obtain ⟨D, _, _, _, _, ha, _, _, _⟩ := appChain_step_not_prop hs hp
  exact ⟨D, ha, fun hd => hn (cPropAt_mem_iff_star hd (appChainValid_mem ha)).1⟩

private abbrev stdHead (id : Nat) (ls : List Level) (es : List TaintEffect) := Term.const id ls es

local macro "stepExt" : term => `(by intro _ _ _ _ _; stdCong; done)

private theorem unit_iota {ls cls es ρ} {m v : Term}
    (sp : Spine (M := stdAtoms) ρ ((stdHead 4 ls es).mkApps [m,v,stdHead 3 cls es])) :
    cEval stdAtoms ρ ((stdHead 4 ls es).mkApps [m,v,stdHead 3 cls es]) ≈v cEval stdAtoms ρ v := by
  have head : cEval stdAtoms ρ (stdHead 4 ls es) ≈v cLam (cMotive v1 ((ls.map evalLevel).headD 0))
      (fun mot => cLam (cApp mot v0) (fun mv => cLam v1 (fun _ => mv))) := equiv_refl _
  have first := sp.fn.fn.beta head stepExt
  have second := sp.fn.beta first.2 stepExt
  exact (sp.beta second.2 stepExt).2

open Classical in
private theorem bool_iota {ls es ρ} {m f t b : Term}
    (sp : Spine (M := stdAtoms) ρ ((stdHead 8 ls es).mkApps [m,f,t,b])) :
    cEval stdAtoms ρ ((stdHead 8 ls es).mkApps [m,f,t,b]) ≈v
      (if cEval stdAtoms ρ b ≈v v0 then cEval stdAtoms ρ f else cEval stdAtoms ρ t) := by
  have head : cEval stdAtoms ρ (stdHead 8 ls es) ≈v cLam (cMotive cBool ((ls.map evalLevel).headD 0))
      (fun mot => cLam (cApp mot v0) (fun mf => cLam (cApp mot v1) (fun mt =>
        cLam cBool (fun x => if x ≈v v0 then mf else mt)))) := equiv_refl _
  have first := sp.fn.fn.fn.beta head stepExt
  have second := sp.fn.fn.beta first.2 stepExt
  have third := sp.fn.beta second.2 stepExt
  exact (sp.beta third.2 stepExt).2

private theorem nat_iota {ls es ρ} {m z s b : Term}
    (sp : Spine (M := stdAtoms) ρ ((stdHead 12 ls es).mkApps [m,z,s,b])) :
    cEval stdAtoms ρ ((stdHead 12 ls es).mkApps [m,z,s]) ≈v
      cLam cNat (cNatRecAt (cEval stdAtoms ρ z) (cEval stdAtoms ρ s)) ∧ cEval stdAtoms ρ b ∈v cNat := by
  have head : cEval stdAtoms ρ (stdHead 12 ls es) ≈v cLam (cMotive cNat ((ls.map evalLevel).headD 0))
      (fun mot => cLam (cApp mot v0) (fun mz => cLam (cNatStep mot) (fun ms =>
        cLam cNat (cNatRecAt mz ms)))) := equiv_refl _
  have first := sp.fn.fn.fn.beta head stepExt
  have second := sp.fn.fn.beta first.2 stepExt
  have third := sp.fn.beta second.2 stepExt
  exact ⟨third.2, (sp.beta third.2 stepExt).1⟩

private theorem nat_succ_iota {ls cls es ρ} {m z s n : Term}
    (sp : Spine (M := stdAtoms) ρ ((stdHead 12 ls es).mkApps [m,z,s,.app (stdHead 11 cls es) n])) :
    cEval stdAtoms ρ ((stdHead 12 ls es).mkApps [m,z,s,.app (stdHead 11 cls es) n]) ≈v
      cEval stdAtoms ρ (s.mkApps [n,(stdHead 12 ls es).mkApps [m,z,s,n]]) := by
  have ⟨head, hsucc⟩ := nat_iota sp
  have sn := sp.arg_of_not_star (fun he => by
    obtain ⟨k, hk⟩ := mem_cNat_iff.mp hsucc
    exact cNatVal_not_star k (equiv_trans (equiv_symm hk) he))
  have ⟨hn, hs⟩ := sn.beta (D := cNat) (body := singleton) (equiv_refl _) stepExt
  obtain ⟨k, hk⟩ := mem_cNat_iff.mp hn
  have main := (sp.beta head stepExt).2
  rw [cNatRecAt_eq _ _ (n := k+1) (equiv_trans hs (singleton_equiv_iff.mpr hk))] at main
  have recv := equiv_trans (cApp_congr head (equiv_refl (cEval stdAtoms ρ n)))
    (cApp_cLam_direct stepExt hn)
  rw [cNatRecAt_eq _ _ hk] at recv
  exact equiv_trans main (cApp_congr (cApp_congr (equiv_refl _) (equiv_symm hk)) (equiv_symm recv))

private theorem lookup_entry {ds : List Decl} {id d} (h : Env.lookupList id ds = some d) :
    d ∈ ds ∧ id = d.id := by
  induction ds with
  | nil => cases h
  | cons a ds ih =>
    unfold Env.lookupList at h
    split at h
    · cases Option.some.inj h; exact ⟨.head _, eq_of_beq (by assumption)⟩
    · obtain ⟨hm, he⟩ := ih h; exact ⟨.tail _ hm, he⟩

private theorem lookup_item_mem {α : Type} {ds : List α} {i a} (h : lookupItem ds i = some a) :
    a ∈ ds := by
  induction ds generalizing i with
  | nil => cases h
  | cons x xs ih => cases i with
    | zero => cases Option.some.inj h; exact .head _
    | succ _ => exact .tail _ (ih h)

private def ConstSeat (id : Nat) (env : Env) := ∀ d ls es ty, env.lookup id = some d →
  ls.length = d.levelParams → es.length = d.effParams → d.ty.instLevelsAndEffs ls es = some ty →
  ∀ ρ, stdConst id (ls.map evalLevel) ∈v cEval stdAtoms ρ ty

private theorem from_instance {id ls d ty} (h : StdInstance id ls)
    (hd : VerifiedEnv.standard.lookup id = some d) (ht : d.ty.instLevelsAndEffs ls [] = some ty) :
    ∀ ρ, stdConst id (ls.map evalLevel) ∈v cEval stdAtoms ρ ty := by
  obtain ⟨d', ty', hd', ht', hs⟩ := h
  cases Option.some.inj (hd.symm.trans hd')
  cases Option.some.inj (ht.symm.trans ht'); exact hs

private theorem len0 {α : Type} {xs : List α} (h : xs.length = 0) : xs = [] := by
  cases xs <;> first | rfl | cases h

private theorem len1 {α : Type} {xs : List α} (h : xs.length = 1) : ∃ x, xs = [x] := by
  cases xs with
  | nil => cases h
  | cons x xs => cases len0 (Nat.succ.inj h); exact ⟨_, rfl⟩

private theorem len2 {α : Type} {xs : List α} (h : xs.length = 2) : ∃ x y, xs = [x,y] := by
  cases xs with
  | nil => cases h
  | cons x xs => obtain ⟨y, rfl⟩ := len1 (Nat.succ.inj h); exact ⟨_, _, rfl⟩

local macro "seatUsing" arity:num cert:term : tactic => `(tactic| (
  intro d ls es ty hd hl he ht
  cases Option.some.inj hd.symm
  have hes : es = [] := len0 he; subst es
  change ls.length = $arity at hl
  first | (have hls : ls = [] := len0 hl; subst ls)
        | (obtain ⟨l, hls⟩ := len1 hl; subst ls)
        | (obtain ⟨l, k, hls⟩ := len2 hl; subst ls)
  apply from_instance $cert _ ht; rfl))

private def Below (id : Nat) (env : Env) (n : Nat) (allIds : env.decls.all (fun d => decide (d.id < n)) = true)
    {d : Decl} (hd : env.lookup id = some d) : id < n := by
  obtain ⟨hm, rfl⟩ := lookup_entry hd
  exact of_decide_eq_true (all_true.mp allIds d hm)

private theorem withOr_seat (id : Nat) (hb : id < 17) : ConstSeat id VerifiedEnv.withOr := by
  have ids : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨
      id = 9 ∨ id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 := by omega
  rcases ids with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst id
  · seatUsing 0 (empty_instances .zero).1
  · seatUsing 1 (empty_instances _).2
  · seatUsing 0 (unit_instances .zero).1
  · seatUsing 0 (unit_instances .zero).2.1
  · seatUsing 1 (unit_instances _).2.2
  · seatUsing 0 (bool_instances .zero).1
  · seatUsing 0 (bool_instances .zero).2.1
  · seatUsing 0 (bool_instances .zero).2.2.1
  · seatUsing 1 (bool_instances _).2.2.2
  · seatUsing 0 (nat_instances .zero).1
  · seatUsing 0 (nat_instances .zero).2.1
  · seatUsing 0 (nat_instances .zero).2.2.1
  · seatUsing 1 (nat_instances _).2.2.2
  · seatUsing 0 or_instances.1
  · seatUsing 0 or_instances.2.1
  · seatUsing 0 or_instances.2.2.1
  · seatUsing 0 or_instances.2.2.2

private def Computes (s t : Term) : Prop := ∀ ρ T, HGood T → AppChainValid stdAtoms ρ s T →
    AppChainValid stdAtoms ρ t T → cEval stdAtoms ρ s ≈v cEval stdAtoms ρ t

private theorem computes_of_spine {s t : Term}
    (compute : ∀ ρ, Spine (M := stdAtoms) ρ s → cEval stdAtoms ρ s ≈v cEval stdAtoms ρ t) : Computes s t := by
  intro ρ T _ hs ht
  by_cases hp : T ∈v cPropU
  · exact equiv_trans (cPropAt_mem_iff_star hp (appChainValid_mem hs)).1
      (equiv_symm (cPropAt_mem_iff_star hp (appChainValid_mem ht)).1)
  · exact compute ρ ⟨T, hs, hp⟩

private theorem star_apps (xs : List Val) : cApps star xs = star := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change cApps (cApp star x) xs = star; rw [cApp_star, ih]

private theorem or_computes (ls es xs t) : Computes ((stdHead 16 ls es).mkApps xs) t := by
  intro ρ T hg hsrc htgt
  have h : cEval stdAtoms ρ ((stdHead 16 ls es).mkApps xs) = star :=
    (cEval_mkApps _ _ _ _).trans (star_apps _)
  have hm := h ▸ appChainValid_mem hsrc
  cases hGood_good hg with
  | inr hn => exact (hn hm).elim
  | inl hp => rw [h]; exact equiv_symm (cPropAt_mem_iff_star hp (appChainValid_mem htgt)).1

private abbrev recIds17 (id : Nat) := id = 1 ∨ id = 4 ∨ id = 8 ∨ id = 12 ∨ id = 16

private theorem rec_id17 {d ri} (hd : VerifiedEnv.withOr.lookup d.id = some d)
    (hk : d.kind = .recursor ri) : recIds17 d.id := by
  let check := fun (e : Decl) => match e.kind with
    | .recursor _ => decide (recIds17 e.id)
    | _ => true
  have b := all_true.mp (by rfl : VerifiedEnv.withOr.decls.all check = true) d (lookup_entry hd).1
  dsimp only [check] at b
  rw [hk] at b; exact of_decide_eq_true b

private theorem withOr_iota {src tgt} (step : IotaStep VerifiedEnv.withOr src tgt) : Computes src tgt := by
  classical
  cases step with
  | @intro rd cd ri ci ls cls es rfs params minors indices fields ihs motive minor hr kr hc kc hcLs hfs _ hit hp _ hm hi hf hminor hih =>
    have ctorMem := lookup_item_mem hit
    rcases rec_id17 hr kr with rid | rid | rid | rid | rid <;>
      rw [rid] at hr <;> cases Option.some.inj hr.symm <;> cases kr
    · exact (nomatch ctorMem)
    · change cd.id ∈ [3] at ctorMem
      simp only [List.mem_singleton] at ctorMem
      rw [ctorMem] at hc; cases Option.some.inj hc.symm; cases kc
      cases len0 hp; cases len0 hi; cases len0 hf; obtain ⟨v, rfl⟩ := len1 hm
      cases Option.some.inj hminor; cases Option.some.inj hfs; cases Option.some.inj hih
      apply computes_of_spine; intro ρ sp; exact unit_iota sp
    · change cd.id ∈ [6,7] at ctorMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ctorMem
      rcases ctorMem with cid | cid <;> rw [cid] at hc <;> cases Option.some.inj hc.symm <;> cases kc <;>
        cases len0 hp <;> cases len0 hi <;> cases len0 hf <;> obtain ⟨f,t,rfl⟩ := len2 hm <;>
        cases Option.some.inj hminor <;> cases Option.some.inj hfs <;> cases Option.some.inj hih
      · apply computes_of_spine; intro ρ sp
        have he := bool_iota sp
        apply equiv_trans he
        change (if v0 ≈v v0 then cEval stdAtoms ρ minor else cEval stdAtoms ρ t) ≈v cEval stdAtoms ρ minor
        rw [if_pos (equiv_refl _)]; exact equiv_refl _
      · apply computes_of_spine; intro ρ sp
        have he := bool_iota sp
        apply equiv_trans he
        change (if v1 ≈v v0 then cEval stdAtoms ρ f else cEval stdAtoms ρ minor) ≈v cEval stdAtoms ρ minor
        rw [if_neg (fun h => v0At_not_equiv_v1At (equiv_symm h))]; exact equiv_refl _
    · change cd.id ∈ [10,11] at ctorMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ctorMem
      rcases ctorMem with cid | cid <;> rw [cid] at hc <;> cases Option.some.inj hc.symm <;> cases kc <;>
        cases len0 hp <;> cases len0 hi <;> obtain ⟨z,s,rfl⟩ := len2 hm <;>
        cases Option.some.inj hminor <;> cases Option.some.inj hfs
      · cases len0 hf; cases Option.some.inj hih
        apply computes_of_spine; intro ρ sp
        have he := (sp.beta (nat_iota sp).1 stepExt).2
        exact equiv_trans he (show cNatRecAt _ _ (cNatVal 0) ≈v _ by rw [cNatRecAt_eq _ _ (n := 0) (equiv_refl _)]; exact equiv_refl _)
      · obtain ⟨n,rfl⟩ := len1 hf; cases Option.some.inj hih
        apply computes_of_spine; intro ρ sp
        have he := nat_succ_iota (s := minor) sp
        simpa only [mkRecIHAt, Term.shift_zero, Term.mkApps, binderVars, List.range_zero,
          List.reverse_nil, List.map_nil, List.nil_append, List.append_nil, List.cons_append] using he
    · exact or_computes _ _ _ _

theorem withOr_cEnvModel : CEnvModel stdAtoms VerifiedEnv.withOr where
  constTyped := fun {cid _ _ _ _} hd _ hl he _ _ _ ht ρ _ =>
    withOr_seat cid (Below _ VerifiedEnv.withOr 17 rfl hd) _ _ _ _ hd hl he ht ρ
  deltaSound := by
    intro cid d val ls es result hd hk
    let check := fun (e : Decl) => match e.kind with | .def_ _ true => false | _ => true
    have b := all_true.mp (by rfl : VerifiedEnv.withOr.decls.all check = true) d (lookup_entry hd).1
    dsimp only [check] at b; rw [hk] at b; cases b
  iotaSound := by
    intro rd cd ri ci ls cls es rfs params minors indices fields ihs motive minor T ctx ρ
      hr kr hc kc hls hf hind hit hp hcP hm hi hfld hminor hih _ _ _ _ _ _ _ _ _ _ _ hctx
    exact withOr_iota (.intro hr kr hc kc hls hf hind hit hp hcP hm hi hfld hminor hih) _ _ (cEval_hGood _ _ hctx.1)

theorem unconditional_consistency_withOr_le :
    ¬ ∃ (e : Term) (eff : TaintEffect), HasTypeLe 2 VerifiedEnv.withOr [] e (.const 0 [] []) eff :=
  consistency_of_cEnvModel withOr_cEnvModel (equiv_refl _)

namespace ForwardReference

abbrev dependentDecl : Decl := ⟨3,0,0,.cleanS1,.constSimple 2,.thm .prop⟩
abbrev emptyDecl : Decl := ⟨0,0,0,.cleanS1,.prop,.thm .prop⟩
abbrev freshDef : Decl := ⟨2,0,0,.cleanS1,.prop,.def_ (.constSimple 0) true⟩
def oldEnv : Env := ⟨[dependentDecl,emptyDecl], {}⟩

private theorem entries {cid d} (hd : oldEnv.lookup cid = some d) :
    (d = dependentDecl ∨ d = emptyDecl) ∧ cid = d.id := by
  obtain ⟨hm, he⟩ := lookup_entry hd
  exact ⟨List.mem_cons.mp hm |>.imp_right List.mem_singleton.mp, he⟩

theorem old_model : CEnvModel stdAtoms oldEnv where
  constTyped := by
    intro cid d ls es ty hd _ hl he _ _ _ ht ρ _
    obtain ⟨h,rfl⟩ := entries hd
    rcases h with rfl | rfl <;> cases len0 hl <;> cases len0 he <;> cases Option.some.inj ht
    · exact mem_singleton_iff.mpr (equiv_refl _)
    · exact mem_cPropUAt_iff.mpr (.inl (equiv_refl _))
  deltaSound := by
    intro _ _ _ _ _ _ hd hk
    rcases (entries hd).1 with rfl | rfl <;> cases hk
  iotaSound := by
    intro rd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hk
    rcases (entries (cid := rd.id) hd).1 with eq | eq <;> rw [eq] at hk <;> cases hk

theorem typed_fresh_definition : oldEnv.lookup freshDef.id = none ∧
    HasTypeLe 2 oldEnv [] (.constSimple 0) freshDef.ty .cleanS1 :=
  ⟨rfl, ((BoundedChecker.infer 2 4 oldEnv [] (.constSimple 0)).get (by rfl)).typed⟩

/-- Freshness in the lookup table is not freshness in old declaration types.
The old constant 3 inhabits the previously undeclared atom 2. Giving 2 the
transparent definition `Empty` destroys every model that keeps `Empty` empty. -/
theorem no_extension_preserving_empty {M : CAtoms} (he : M.const 0 [] ≈v empty) :
    ¬ CEnvModel M (oldEnv.addDecl freshDef) := by
  intro model
  let ρ : EnvVal := fun _ => empty
  have hg : EnvHGood ρ := fun _ => hGood_empty
  have value := model.deltaSound (cid := 2) (decl := freshDef) (ls := []) (es := [])
    (result := .constSimple 0) rfl rfl rfl (by simp) ρ hg
  have belongs := model.constTyped (cid := 3) (decl := dependentDecl) (ls := []) (es := [])
    (instTy := .constSimple 2) rfl rfl rfl rfl (by simp) (by simp) (by simp) rfl ρ hg
  exact not_mem_empty _ ((mem_congr_right (equiv_trans value he)).mp belongs)

end ForwardReference

def AvoidsAtom (id : ConstId) : Term → Prop
  | .sort _ | .var _ => True
  | .const cid _ _ => cid ≠ id
  | .app a b | .pi _ _ _ a b | .lam _ _ _ a b => AvoidsAtom id a ∧ AvoidsAtom id b
  | .letIn _ v b => AvoidsAtom id v ∧ AvoidsAtom id b

def assignBody (M : CAtoms) (id : ConstId) (body : Term) : CAtoms where
  const cid ls := if cid = id then cEval M (fun _ => empty) body else M.const cid ls
  hGood cid ls := by split <;> first | exact M.hGood _ _ | exact cEval_hGood _ _ (fun _ => hGood_empty)

theorem eval_assignBody {M id body t} (h : AvoidsAtom id t) (ρ : EnvVal) :
    cEval (assignBody M id body) ρ t ≈v cEval M ρ t := by
  induction t generalizing ρ with
  | sort | var => exact equiv_refl _
  | const cid ls es =>
    change (if cid = id then _ else _) ≈v _
    rw [if_neg h]; exact equiv_refl _
  | app a b ia ib => exact cApp_congr (ia h.1 _) (ib h.2 _)
  | pi r d l a b ia ib =>
    exact cPi_congr (cEval_familyExt _ _ _ _) (cEval_familyExt _ _ _ _)
      (ia h.1 _) (fun _ _ => ib h.2 _)
  | lam r d l a b ia ib =>
    exact cLam_congr (cEval_extOn _ _ _ _) (cEval_extOn _ _ _ _)
      (ia h.1 _) (fun _ _ => ib h.2 _)
  | letIn a v b _ iv ib =>
    exact equiv_trans (ib h.2 _)
      (cEval_congr M b (envExtend_congr (fun _ => equiv_refl _) (iv h.1 ρ)))

/-- Conditions on a closed, monomorphic body, independent of environment validity. -/
structure MonoBody (d : Decl) (body : Term) : Prop where
  monoL : d.levelParams = 0
  monoE : d.effParams = 0
  typeInst : d.ty.instLevelsAndEffs [] [] = some d.ty
  bodyInst : ∀ ls es t, body.instLevelsAndEffs ls es = some t → t = body
  closed : body.bind (fun _ => .prop) = body
  noSelf : AvoidsAtom d.id body

def inlineAtom (cid : ConstId) (body : Term) : Term → Term
  | .const i ls es => if i = cid then .letIn .prop body (.var 0) else .const i ls es
  | .var i => .var i
  | .sort u => .sort u
  | .app f a => .app (inlineAtom cid body f) (inlineAtom cid body a)
  | .pi r d l a b => .pi r d l (inlineAtom cid body a) (inlineAtom cid body b)
  | .lam r d l a b => .lam r d l (inlineAtom cid body a) (inlineAtom cid body b)
  | .letIn a v b => .letIn (inlineAtom cid body a) (inlineAtom cid body v) (inlineAtom cid body b)

private theorem inline_eval {M d body} (mono : MonoBody d body) (t : Term) (ρ : EnvVal) :
    cEval M ρ (inlineAtom d.id body t) ≈v cEval (assignBody M d.id body) ρ t := by
  induction t generalizing ρ with
  | sort | var => exact equiv_refl _
  | const cid ls es =>
    by_cases eq : cid = d.id
    · simp only [inlineAtom, if_pos eq]
      change cEval M ρ body ≈v (if cid = d.id then _ else _); rw [if_pos eq]
      have closed (σ : EnvVal) := cEval_bind M body (fun _ => .prop) σ
      simp only [mono.closed] at closed
      exact equiv_trans (closed ρ) (equiv_symm (closed (fun _ => empty)))
    · simp only [inlineAtom, if_neg eq]; change _ ≈v (if cid = d.id then _ else _)
      rw [if_neg eq]; exact equiv_refl _
  | app _ _ ifn ia => exact cApp_congr (ifn _) (ia _)
  | pi _ _ _ a b ia ib =>
    exact cPi_congr (cEval_familyExt _ _ _ _) (cEval_familyExt _ _ _ _) (ia _) (fun _ _ => ib _)
  | lam _ _ _ a b ia ib =>
    exact cLam_congr (cEval_extOn _ _ _ _) (cEval_extOn _ _ _ _) (ia _) (fun _ _ => ib _)
  | letIn a v b _ iv ib =>
    exact equiv_trans (ib _) (cEval_congr _ b (envExtend_congr (fun _ => equiv_refl _) (iv ρ)))

private theorem inline_chain {M d body} (mono : MonoBody d body) (ρ : EnvVal) (t : Term) {A : Val}
    (chain : AppChainValid (assignBody M d.id body) ρ t A) : AppChainValid M ρ (inlineAtom d.id body t) A := by
  have mem := (mem_congr_left (inline_eval mono t ρ)).mpr (appChainValid_mem chain)
  induction t generalizing A with
  | app f a ihf iha =>
    obtain ⟨_,D,B,extB,good,hf,ha,fiber⟩ := chain
    have arg := iha ha ((mem_congr_left (inline_eval mono a ρ)).mpr (appChainValid_mem ha))
    exact ⟨mem,D,B,extB,good,ihf hf ((mem_congr_left (inline_eval mono f ρ)).mpr (appChainValid_mem hf)),arg,
      equiv_trans (extB _ _ (appChainValid_mem arg) (appChainValid_mem ha) (inline_eval mono a ρ)) fiber⟩
  | const cid ls es => by_cases eq : cid = d.id <;> simp only [inlineAtom,eq,ite_true,ite_false] at mem ⊢ <;> exact mem
  | sort | var | pi | lam | letIn => exact mem

def headBounded (t : Term) : Prop := match t.unfoldApps.1 with
  | .const _ ls _ => ∀ l, l ∈ ls → evalLevel l ≤ 3
  | _ => True

/-- Syntactic frame for an ordinary declaration. Substitution must preserve the old
recursor rules, not just the names of the old declarations. No field mentions a model. -/
structure ExtensionScope (env : Env) (id : ConstId) (body : Term) : Prop where
  fresh : env.lookup id = none
  types : ∀ {cid d ls es ty}, env.lookup cid = some d →
    d.ty.instLevelsAndEffs ls es = some ty → AvoidsAtom id ty
  values : ∀ {cid d val ls es t}, env.lookup cid = some d → d.kind = .def_ val true →
    val.instLevelsAndEffs ls es = some t → AvoidsAtom id t
  rules : ∀ {s t}, IotaStep env s t → headBounded s →
    IotaStep env (inlineAtom id body s) (inlineAtom id body t) ∧ headBounded (inlineAtom id body s)

/-- The stronger, typing-independent computation rule is stable under scoped inlining.
It is available for the `withOr` prefix, not assumed for indexed standard recursors. -/
def SemIotaSound (M : CAtoms) (env : Env) : Prop := ∀ {s t}, IotaStep env s t → headBounded s →
  ∀ {ρ}, EnvHGood ρ → ∀ T, AppChainValid M ρ s (cEval M ρ T) → AppChainValid M ρ t (cEval M ρ T) →
    cEval M ρ s ≈v cEval M ρ t

structure SemCEnvModel (M : CAtoms) (env : Env) : Prop extends CEnvModel M env where
  rawIota : SemIotaSound M env

theorem withOr_semCEnvModel : SemCEnvModel stdAtoms VerifiedEnv.withOr := by
  refine ⟨withOr_cEnvModel, ?_⟩
  intro s t step _ ρ hg T
  exact withOr_iota step ρ _ (cEval_hGood _ T hg)

private theorem headBounded_apps {id ls es args} (bound : ∀ l, l ∈ ls → evalLevel l ≤ 3) :
    headBounded ((Term.const id ls es).mkApps args) := by
  unfold headBounded; rw [Term.unfoldApps_mkApps]; exact bound

theorem model_assignBody {M env d body} (model : SemCEnvModel M env) (mono : MonoBody d body)
    (scope : ExtensionScope env d.id body) : SemCEnvModel (assignBody M d.id body) env := by
  have neq {cid dec} (look : env.lookup cid = some dec) : cid ≠ d.id := by
    intro eq; rw [eq,scope.fresh] at look; contradiction
  have raw : SemIotaSound (assignBody M d.id body) env := by
    intro s t step bounded ρ hg T hs ht
    have ⟨step', bound⟩ := scope.rules step bounded
    have ty := equiv_symm (inline_eval (M := M) mono T ρ)
    have eq := model.rawIota step' bound hg (inlineAtom d.id body T)
      (appChainValid_congr ty (inline_chain mono ρ _ hs)) (appChainValid_congr ty (inline_chain mono ρ _ ht))
    exact equiv_trans (equiv_symm (inline_eval mono _ ρ)) (equiv_trans eq (inline_eval mono _ ρ))
  refine ⟨⟨?_, ?_, ?_⟩, raw⟩
  · intro cid dec ls es ty hd hv hl he hs hb hw ht ρ hg
    change (if cid = d.id then _ else _) ∈v _; rw [if_neg (neq hd)]
    exact (mem_congr_right (eval_assignBody (scope.types hd ht) ρ)).mpr
      (model.constTyped hd hv hl he hs hb hw ht ρ hg)
  · intro cid dec val ls es ty hd hk ht hl ρ hg
    change (if cid = d.id then _ else _) ≈v _; rw [if_neg (neq hd)]
    exact equiv_trans (model.deltaSound hd hk ht hl ρ hg) (equiv_symm (eval_assignBody (scope.values hd hk ht) ρ))
  · intro rd cd ri ci ls cls es rfs params minors indices fields ihs motive minor T ctx ρ hr kr hc kc
      hcls hfields hind hidx hp cp hm hi hf hminor hih _ _ _ _ _ _ _ _ _ _ hl hctx
    exact raw (.intro hr kr hc kc hcls hfields hind hidx hp cp hm hi hf hminor hih)
      (headBounded_apps hl) hctx.1 T

private theorem extend_mono {M env d body eff} (frame : SemCEnvModel (assignBody M d.id body) env)
    (kind : (∃ flag, d.kind = .def_ body flag) ∨ d.kind = .thm body)
    (mono : MonoBody d body) (typed : HasTypeLe 2 env [] body d.ty eff) :
    SemCEnvModel (assignBody M d.id body) (env.addDecl d) := by
  let N := assignBody M d.id body
  have readBody (ρ : EnvVal) : cEval M (fun _ => empty) body ≈v cEval N ρ body := by
    have closed (σ : EnvVal) : cEval M σ body ≈v cEval M (fun _ => cPropU) body := by
      have hb := cEval_bind M body (fun _ => .prop) σ
      rw [mono.closed] at hb; exact hb
    exact equiv_trans (closed _) (equiv_trans (equiv_symm (closed ρ)) (equiv_symm (eval_assignBody mono.noSelf ρ)))
  have look (i) : (env.addDecl d).lookup i = (if i = d.id then some d else env.lookup i) := by
    simp only [Env.addDecl, Env.lookup, Env.lookupList, beq_iff_eq]
  have old {rd : Decl} (h : (env.addDecl d).lookup rd.id = some rd)
      (notKind : rd = d → False) : env.lookup rd.id = some rd := by
    rw [look] at h; split at h
    · exact (notKind (Option.some.inj h.symm)).elim
    · exact h
  have raw : SemIotaSound N (env.addDecl d) := by
    intro s t step
    apply frame.rawIota (s := s) (t := t)
    cases step with
    | intro hr kr hc kc cls fields ind idx np cp nm ni nf minor ihs =>
      apply IotaStep.intro (old hr ?_) kr (old hc ?_) kc cls fields ind idx np cp nm ni nf minor ihs
      all_goals intro eq; subst d; rcases kind with ⟨_, hk⟩ | hk
      all_goals first | cases kr.symm.trans hk | cases kc.symm.trans hk
  refine ⟨⟨?_, ?_, ?_⟩, raw⟩
  · intro cid dec ls es ty hd hv hl he hs hb hw ht ρ hg
    rw [look] at hd; split at hd
    · rename_i eq; subst cid; cases Option.some.inj hd
      cases len0 (hl.trans mono.monoL); cases len0 (he.trans mono.monoE)
      cases Option.some.inj (mono.typeInst.symm.trans ht)
      change (if d.id = d.id then _ else _) ∈v _; rw [if_pos rfl]
      exact (mem_congr_left (readBody ρ)).mpr (appChainValid_mem ((carneiro_soundness_le frame.toCEnvModel).1 typed ρ
        ⟨hg,fun _ _ h => nomatch h⟩))
    · exact frame.constTyped hd hv hl he hs hb hw ht ρ hg
  · intro cid dec val ls es t hd hk ht hl ρ hg
    rw [look] at hd; split at hd
    · rename_i eq; subst cid; cases Option.some.inj hd
      obtain ⟨flag, hflag⟩ | hthm := kind
      · cases hflag.symm.trans hk; cases mono.bodyInst _ _ _ ht
        change (if d.id = d.id then _ else _) ≈v _; rw [if_pos rfl]; exact readBody ρ
      · cases hthm.symm.trans hk
    · exact frame.deltaSound hd hk ht hl ρ hg
  · intro rd cd ri ci ls cls es rfs params minors indices fields ihs motive minor T ctx ρ hr kr hc kc
      cls fields ind idx np cp nm ni nf hminor hih _ _ _ _ _ _ _ _ _ _ hl hctx
    exact raw (.intro hr kr hc kc cls fields ind idx np cp nm ni nf hminor hih)
      (headBounded_apps hl) hctx.1 T

/-- Extending the old model requires syntactic scope in addition to lookup freshness;
`ForwardReference.no_extension_preserving_empty` distinguishes these premises. -/
theorem cEnvModel_extend_def {M env d body flag eff} (model : SemCEnvModel M env)
    (scope : ExtensionScope env d.id body) (hk : d.kind = .def_ body flag)
    (mono : MonoBody d body) (typed : HasTypeLe 2 env [] body d.ty eff) :
    SemCEnvModel (assignBody M d.id body) (env.addDecl d) :=
  extend_mono (model_assignBody model mono scope) (.inl ⟨flag,hk⟩) mono typed

theorem cEnvModel_extend_thm {M env d body eff} (model : SemCEnvModel M env)
    (scope : ExtensionScope env d.id body) (hk : d.kind = .thm body)
    (mono : MonoBody d body) (typed : HasTypeLe 2 env [] body d.ty eff) :
    SemCEnvModel (assignBody M d.id body) (env.addDecl d) :=
  extend_mono (model_assignBody model mono scope) (.inr hk) mono typed

theorem consistency_extend_mono {M env d body eff} (model : SemCEnvModel M env) (emptyAtom : M.const 0 [] ≈v empty)
    (notEmpty : d.id ≠ 0) (scope : ExtensionScope env d.id body) (mono : MonoBody d body)
    (kind : (∃ flag, d.kind = .def_ body flag) ∨ d.kind = .thm body) (typed : HasTypeLe 2 env [] body d.ty eff) :
    ¬ ∃ (e : Term) (eff : TaintEffect), HasTypeLe 2 (env.addDecl d) [] e (.const 0 [] []) eff := by
  apply consistency_of_cEnvModel (extend_mono (model_assignBody model mono scope) kind mono typed).toCEnvModel
  change (if 0 = d.id then _ else _) ≈v empty
  rw [if_neg (Ne.symm notEmpty)]; exact emptyAtom

/-! ### 9. Indexed declarations -/

private abbrev eqRaw (level : Nat) (A a b : Val) := cApp (cApp (cApp (stdConst 17 [level]) A) a) b

private theorem eq_read {l A a b} (hA : A ∈v cSort l) (ha : a ∈v A) (hb : b ∈v A) :
    eqRaw l A a b ≈v cEqV a b := by
  have h₁ := cApp_cLam_direct (f := fun X => cLam X (fun y => cLam X (cEqV y))) stepExt hA
  have h₂ := equiv_trans (cApp_congr h₁ (equiv_refl a))
    (cApp_cLam_direct (f := fun y => cLam A (cEqV y)) stepExt ha)
  exact equiv_trans (cApp_congr h₂ (equiv_refl b)) (cApp_cLam_direct stepExt hb)

private theorem pi_on {A : Val} {B C : Val → Val}
    (eb : FamilyExt A B) (ec : FamilyExt A C) (h : ∀ x, x ∈v A → B x ≈v C x) :
    cPi A B ≈v cPi A C := cPi_congr eb ec (equiv_refl _) h

private theorem lam_along {A D : Val} {f : Val → Val} {T : Val}
    (he : A ≈v D) (ef : ∀ x y, x ≈v y → f x ≈v f y) (ht : cLam D f ∈v T) : cLam A f ∈v T :=
  (mem_congr_left (cLam_rel he ef)).mpr ht

private abbrev eqRawMotive (l k : Nat) (A : Val) := cPi A (fun a => cPi A (fun b =>
  cPi (eqRaw l A a b) (fun _ => cSort k)))

private theorem eq_motive_equiv {l k A} (hA : A ∈v cSort l) : cEqMotive A k ≈v eqRawMotive l k A := by
  apply pi_on stepExt stepExt; intro a ha
  apply pi_on stepExt stepExt; intro b hb
  exact cPi_rel (equiv_symm (eq_read hA ha hb)) (fun _ _ _ => equiv_refl _)

theorem eq_instances (l k : Level) : StdInstance 17 [l] ∧ StdInstance 18 [l] ∧ StdInstance 19 [l,k] := by
  refine ⟨?_, ?_, ?_⟩
  · instanceStart
    change cLam _ _ ∈v cPi (cSort (evalLevel l)) (fun A => cPi A (fun _ => cPi A (fun _ => cPropU)))
    stdLam; intro _ _; stdLam; intro _ _; stdLam; intro _ _; exact cPropAt_mem_cPropUAt _
  · instanceStart
    change star ∈v cPi (cSort (evalLevel l)) (fun A => cPi A (fun a => eqRaw (evalLevel l) A a a))
    apply And.right (a := _ ∈v cPropU); change TrueProp _
    apply true_pi; intro A hA; apply true_pi; intro a ha
    have he := eq_read hA ha ha
    exact ⟨(mem_congr_left he).mpr (cPropAt_mem_cPropUAt _),
      (mem_congr_right he).mpr (mem_cPropAt_iff.mpr ⟨equiv_refl _, equiv_refl _⟩)⟩
  · instanceStart
    change cLam _ _ ∈v cPi (cSort (evalLevel l)) (fun A => cPi (eqRawMotive (evalLevel l) (evalLevel k) A)
      (fun m => cPi (cPi A (fun a => cApp (cApp (cApp m a) a) (cApp (cApp star A) a)))
        (fun _ => cPi A (fun a => cPi A (fun b => cPi (eqRaw (evalLevel l) A a b)
          (fun p => cApp (cApp (cApp m a) b) p))))))
    simp only [cApp_star]
    stdLam; intro hA _
    apply lam_along (eq_motive_equiv hA) (by intro _ _ _; stdCong)
    stdLam; intro _ _; stdLam; intro hf _; stdLam; intro ha _; stdLam; intro hb _
    have he := eq_read hA ha hb
    apply lam_along (equiv_symm he) (fun _ _ _ => equiv_refl _)
    stdLam; intro hp _
    obtain ⟨hs, hab⟩ := mem_cPropAt_iff.mp ((mem_congr_right he).mp hp)
    exact (mem_congr_right (cApp_congr (cApp_congr (equiv_refl _) hab) (equiv_symm hs))).mp
      (cApp_mem (B := fun a => cApp (cApp (cApp _ a) a) star) stepExt hf ha)

private abbrev accRaw (l : Nat) (A R x : Val) := cApp (cApp (cApp (stdConst 20 [l]) A) R) x

private theorem acc_read {l A R x} (hA : A ∈v cSort l) (hR : R ∈v cRelType A) (hx : x ∈v A) :
    accRaw l A R x ≈v cAccV A R x := by
  have h₁ := cApp_cLam_direct (f := fun X => cLam (cRelType X) (fun S => cLam X (cAccV X S))) stepExt hA
  have h₂ := equiv_trans (cApp_congr h₁ (equiv_refl R))
    (cApp_cLam_direct (f := fun S => cLam A (cAccV A S)) stepExt hR)
  exact equiv_trans (cApp_congr h₂ (equiv_refl x)) (cApp_cLam_direct stepExt hx)

private theorem edge_prop {A R x y} (hr : R ∈v cRelType A) (hy : y ∈v A) (hx : x ∈v A) :
    cEdge R y x ∈v cPropU :=
  cApp_mem (B := fun _ => cPropU) stepExt
    (cApp_mem (B := fun _ => cPi A (fun _ => cPropU)) stepExt hr hy) hx

private theorem pred_true {A R x} (hr : R ∈v cRelType A) (hx : x ∈v A) (ac : Acc (cAccRel A R) x) :
    TrueProp (cAccPred A R x) := by
  apply true_pi; intro y hy; apply true_pi; intro q hq
  exact ⟨cPropAt_mem_cPropUAt _, mem_cPropAt_iff.mpr ⟨equiv_refl _,
    ac.inv ⟨hy, (cPropAt_mem_iff_star (edge_prop hr hy hx) hq).2⟩⟩⟩

private abbrev accPredRaw (l : Nat) (A R x : Val) := cPi A (fun y => cPi (cEdge R y x)
  (fun _ => accRaw l A R y))

private theorem pred_equiv {l A R x} (hA : A ∈v cSort l) (hR : R ∈v cRelType A) :
    accPredRaw l A R x ≈v cAccPred A R x := by
  apply pi_on stepExt stepExt; intro y hy
  exact cPi_rel (equiv_refl _) (fun _ _ _ => acc_read hA hR hy)

private theorem pred_accessible {A R x f} (hf : f ∈v cAccPred A R x) : Acc (cAccRel A R) x := by
  constructor; intro y hy
  have down := cApp_mem (B := fun y => cPi (cEdge R y x) (fun _ => cAccV A R y)) stepExt hf hy.1
  exact (mem_cPropAt_iff.mp (cApp_mem (B := fun _ => cAccV A R y) stepExt down hy.2)).2

open Classical in
private theorem accValue_ih {A R m x : Val} (ac : Acc (cAccRel A R) x) :
    cAccRecFun A R m x ac ≈v cApp (cApp (cApp m x) star) (cLam A (fun y => cLam (cEdge R y x)
      (fun _ => if cAccRel A R y x then cAccRecAt A R m y else empty))) := by
  cases ac with
  | intro _ pred =>
    apply cApp_congr (equiv_refl _)
    apply cLam_rel (equiv_refl _); intro y y' he
    apply cLam_rel (cApp_congr (cApp_congr (equiv_refl R) he) (equiv_refl x)); intro _ _ _
    have iff := cAccRel_congr (equiv_refl A) (equiv_refl R) he (equiv_refl x)
    by_cases h : cAccRel A R y x
    · simp only [dif_pos h, if_pos (iff.mp h), cAccRecAt, dif_pos (pred y' (iff.mp h))]
      exact cAccRecFun_congr (equiv_refl _) (equiv_refl _) (equiv_refl _) _ he _
    · simp only [dif_neg h, if_neg (fun h' => h (iff.mpr h'))]; exact equiv_refl _

open Classical in
private theorem guarded_congr {A R m x y y' : Val} (hy : y ≈v y') :
    (if cAccRel A R y x then cAccRecAt A R m y else empty) ≈v
      (if cAccRel A R y' x then cAccRecAt A R m y' else empty) := by
  have he := cAccRel_congr (equiv_refl A) (equiv_refl R) hy (equiv_refl x)
  by_cases h : cAccRel A R y x
  · simp only [if_pos h, if_pos (he.mp h)]; exact cAccRecAt_congr (equiv_refl _) (equiv_refl _) (equiv_refl _) hy
  · simp only [if_neg h, if_neg (fun h' => h (he.mpr h'))]; exact equiv_refl _

open Classical in
theorem cAccRecFun_mem {A R motive m x : Val} (hR : HGood R) (hM : HGood motive)
    (hr : R ∈v cRelType A) (hm : m ∈v cAccMinor A R motive) (ac : Acc (cAccRel A R) x)
    (hx : x ∈v A) : cAccRecFun A R m x ac ∈v cApp (cApp motive x) star := by
  induction ac with
  | intro z pred ih =>
    have step := cApp_mem (B := fun z => cPi (cAccPred A R z) (fun _ =>
      cPi (cAccIH A R motive z) (fun _ => cApp (cApp motive z) star))) stepExt hm hx
    have next := cApp_mem (B := fun _ => cPi (cAccIH A R motive z) (fun _ => cApp (cApp motive z) star))
      stepExt step (pred_true hr hx (.intro _ pred)).2
    apply (mem_congr_left (accValue_ih (.intro _ pred))).mpr
    apply cApp_mem (B := fun _ => cApp (cApp motive z) star) stepExt next
    apply cLam_mem_cPi stepExt (by intro _ _; semGood)
      (fun y y' _ _ hy => cLam_rel (cApp_congr (cApp_congr (equiv_refl R) hy) (equiv_refl z))
        (fun _ _ _ => guarded_congr hy))
    intro y hy
    apply cLam_mem_cPi stepExt (by intro _ _; semGood) (fun _ _ _ _ _ => equiv_refl _)
    intro q hq
    have edge : cAccRel A R y z := ⟨hy, (cPropAt_mem_iff_star (edge_prop hr hy hx) hq).2⟩
    rw [if_pos edge, cAccRecAt, dif_pos (pred y edge)]
    exact ih y edge hy

private theorem acc_intro_instances (l : Level) : StdInstance 20 [l] ∧ StdInstance 21 [l] := by
  constructor
  · instanceStart
    change cLam _ _ ∈v cPi (cSort (evalLevel l)) (fun A => cPi (cRelType A) (fun _ => cPi A (fun _ => cPropU)))
    stdLam; intro _ _; stdLam; intro _ _; stdLam; intro _ _; exact cPropAt_mem_cPropUAt _
  · instanceStart
    change star ∈v cPi (cSort (evalLevel l)) (fun A => cPi (cRelType A) (fun R => cPi A (fun x =>
      cPi (accPredRaw (evalLevel l) A R x) (fun _ => accRaw (evalLevel l) A R x))))
    apply And.right (a := _ ∈v cPropU); change TrueProp _
    apply true_pi; intro A hA; apply true_pi; intro R hR; apply true_pi; intro x hx; apply true_pi; intro f hf
    have ac := pred_accessible ((mem_congr_right (pred_equiv hA hR)).mp hf)
    have he := acc_read hA hR hx
    exact ⟨(mem_congr_left he).mpr (cPropAt_mem_cPropUAt _),
      (mem_congr_right he).mpr (mem_cPropAt_iff.mpr ⟨equiv_refl _, ac⟩)⟩

private abbrev accRawMotive (l k : Nat) (A R : Val) := cPi A (fun x =>
  cPi (accRaw l A R x) (fun _ => cSort k))

private abbrev accRawIH (A R mot x f : Val) := cPi A (fun y => cPi (cEdge R y x)
  (fun q => cApp (cApp mot y) (cApp (cApp f y) q)))

private abbrev accRawMinor (l : Nat) (A R mot : Val) := cPi A (fun x =>
  cPi (accPredRaw l A R x) (fun f => cPi (accRawIH A R mot x f) (fun _ => cApp (cApp mot x) star)))

private theorem acc_motive_equiv {l k A R} (hA : A ∈v cSort l) (hr : R ∈v cRelType A) :
    cAccMotive A R k ≈v accRawMotive l k A R := by
  apply pi_on stepExt stepExt; intro x hx
  exact cPi_rel (equiv_symm (acc_read hA hr hx)) (fun _ _ _ => equiv_refl _)

private theorem acc_minor_equiv {l A R mot} (hA : A ∈v cSort l) (hr : R ∈v cRelType A) :
    accRawMinor l A R mot ≈v cAccMinor A R mot := by
  apply pi_on stepExt stepExt; intro x _
  apply cPi_congr (B := fun f => cPi (accRawIH A R mot x f) (fun _ => cApp (cApp mot x) star))
    (B' := fun _ => cPi (cAccIH A R mot x) (fun _ => cApp (cApp mot x) star))
    stepExt stepExt (pred_equiv hA hr); intro f hf
  apply cPi_rel _ (fun _ _ _ => equiv_refl _)
  apply pi_on stepExt stepExt; intro y hy; apply pi_on stepExt stepExt; intro q hq
  have hdown := cApp_mem (B := fun y => cPi (cEdge R y x) (fun _ => accRaw l A R y)) stepExt hf hy
  have hproof := cApp_mem (B := fun _ => accRaw l A R y) stepExt hdown hq
  exact cApp_congr (equiv_refl _) (mem_cPropAt_iff.mp ((mem_congr_right (acc_read hA hr hy)).mp hproof)).1

private theorem acc_rec_instance (l k : Level) : StdInstance 22 [l,k] := by
  instanceStart
  change cLam _ _ ∈v cPi (cSort (evalLevel l)) (fun A => cPi (cRelType A) (fun R =>
    cPi (accRawMotive (evalLevel l) (evalLevel k) A R) (fun mot =>
      cPi (cPi A (fun x => cPi (accPredRaw (evalLevel l) A R x) (fun f => cPi (accRawIH A R mot x f)
        (fun _ => cApp (cApp mot x) (cApp (cApp (cApp (cApp star A) R) x) f)))))
        (fun _ => cPi A (fun x => cPi (accRaw (evalLevel l) A R x) (fun p => cApp (cApp mot x) p))))))
  simp only [cApp_star]
  stdLam; intro hA gA; stdLam; intro hr gR
  apply lam_along (acc_motive_equiv hA hr) (by intro _ _ _; stdCong)
  stdLam; intro _ gM
  apply lam_along (equiv_symm (acc_minor_equiv hA hr)) (by intro _ _ _; stdCong)
  stdLam; intro hm _; stdLam; intro hx _
  have he := acc_read hA hr hx
  apply lam_along (equiv_symm he) (fun _ _ _ => equiv_refl _)
  stdLam; intro hp _
  obtain ⟨hs, ac⟩ := mem_cPropAt_iff.mp ((mem_congr_right he).mp hp)
  rw [cAccRecAt, dif_pos ac]
  exact (mem_congr_right (cApp_congr (equiv_refl _) (equiv_symm hs))).mp
    (cAccRecFun_mem gR gM hr ((mem_congr_right (acc_minor_equiv hA hr)).mp hm) ac hx)

private theorem standard_seat (id : Nat) (hb : id < 23) : ConstSeat id VerifiedEnv.standard := by
  by_cases small : id < 17
  · have lookup : VerifiedEnv.standard.lookup id = VerifiedEnv.withOr.lookup id := by
      change (if id == 22 then _ else if id == 21 then _ else if id == 20 then _ else
        if id == 19 then _ else if id == 18 then _ else if id == 17 then _ else _) = _
      repeat' rw [if_neg (by intro h; have := eq_of_beq h; omega)]
      rfl
    intro d ls es ty hd; exact withOr_seat id small d ls es ty (lookup ▸ hd)
  · have ids : id = 17 ∨ id = 18 ∨ id = 19 ∨ id = 20 ∨ id = 21 ∨ id = 22 := by omega
    rcases ids with h|h|h|h|h|h <;> subst id
    · seatUsing 1 (eq_instances _ .zero).1
    · seatUsing 1 (eq_instances _ .zero).2.1
    · seatUsing 2 (eq_instances _ _).2.2
    · seatUsing 1 (acc_intro_instances _).1
    · seatUsing 1 (acc_intro_instances _).2
    · seatUsing 2 (acc_rec_instance _ _)

theorem stdAtoms_constTyped_standard {cid d ls es ty}
    (hd : VerifiedEnv.standard.lookup cid = some d) (hl : ls.length = d.levelParams)
    (he : es.length = d.effParams) (ht : d.ty.instLevelsAndEffs ls es = some ty) (ρ : EnvVal) :
    stdAtoms.const cid (ls.map evalLevel) ∈v cEval stdAtoms ρ ty :=
  standard_seat cid (Below _ VerifiedEnv.standard 23 rfl hd) _ _ _ _ hd hl he ht ρ

namespace IndexedIota

abbrev eqSource (ls : List Level) (es : List TaintEffect) (A mot m a b field : Term) :=
  (Term.const 19 ls es).mkApps [A,mot,m,a,b,(Term.const 18 (ls.take 1) es).mkApps [A,field]]
abbrev accHead (ls : List Level) (es : List TaintEffect) (A R mot m : Term) :=
  (Term.const 22 ls es).mkApps [A,R,mot,m]
abbrev accSource (ls : List Level) (es : List TaintEffect) (A R mot m x field f : Term) :=
  (accHead ls es A R mot m).mkApps [x,(Term.const 21 (ls.take 1) es).mkApps [A,R,field,f]]
abbrev accIH (head A R field f : Term) := mkRecIHAt head f [field,R,A] [.var 1] 0
  [StandardInductives.accY,StandardInductives.accEdge]
abbrev accTarget (ls : List Level) (es : List TaintEffect) (A R mot m field f : Term) :=
  m.mkApps [field,f,accIH (accHead ls es A R mot m) A R field f]

def ChainIndexAt (ls : List Level) (src tgt idx field : Term) (ctx : Ctx) (ρ : EnvVal) (ty : Term) : Prop :=
  (∀ l, l ∈ ls → evalLevel l ≤ 3) → CtxValid stdAtoms ctx ρ →
  AppChainValid stdAtoms ρ src (cEval stdAtoms ρ ty) → AppChainValid stdAtoms ρ tgt (cEval stdAtoms ρ ty) →
  ¬ cEval stdAtoms ρ ty ∈v cPropU → cEval stdAtoms ρ idx ≈v cEval stdAtoms ρ field

def MatchAt (ls : List Level) (recursor ctor src tgt idx field : Term) : Prop := ∀ ctx ρ ty {rTy cTy er ec e₁ e₂},
  HasTypeLe 2 VerifiedEnv.standard ctx recursor rTy er → HasTypeLe 2 VerifiedEnv.standard ctx ctor cTy ec →
  HasTypeLe 2 VerifiedEnv.standard ctx src ty e₁ → HasTypeLe 2 VerifiedEnv.standard ctx tgt ty e₂ →
  ChainIndexAt ls src tgt idx field ctx ρ ty

end IndexedIota

open IndexedIota in
structure StandardIotaIndexSound : Prop where
  eq : ∀ ls es A mot m a b field, MatchAt ls (.const 19 ls es) (.const 18 (ls.take 1) es)
    (eqSource ls es A mot m a b field) (.app m field) a field
  acc : ∀ ls es A R mot m x field f, MatchAt ls (.const 22 ls es) (.const 21 (ls.take 1) es) (accSource ls es A R mot m x field f)
    (accTarget ls es A R mot m field f) x field

namespace IndexedIota

private theorem eq_data {ls es A mot m a b field ρ}
    (sp : Spine (M := stdAtoms) ρ (eqSource ls es A mot m a b field))
    (he : cEval stdAtoms ρ a ≈v cEval stdAtoms ρ field) :
    cEval stdAtoms ρ (eqSource ls es A mot m a b field) ≈v cEval stdAtoms ρ (.app m field) := by
  let ns := ls.map evalLevel
  have head : cEval stdAtoms ρ (stdHead 19 ls es) ≈v cLam (cSort (ns.headD 0)) (fun D =>
      cLam (cEqMotive D (ns[1]?.getD 0)) (fun M => cLam (cEqMinor D M) (fun v => cLam D (fun i =>
      cLam D (fun j => cLam (cEqV i j) (fun _ => cApp v i)))))) := equiv_refl _
  have s₁ := sp.fn.fn.fn.fn.fn.beta head stepExt
  have s₂ := sp.fn.fn.fn.fn.beta s₁.2 stepExt
  have s₃ := sp.fn.fn.fn.beta s₂.2 stepExt
  have s₄ := sp.fn.fn.beta s₃.2 stepExt
  have s₅ := sp.fn.beta s₄.2 stepExt
  exact equiv_trans (sp.beta s₅.2 stepExt).2 (cApp_congr (equiv_refl _) he)

open Classical in
private theorem ih_eval {ρ : EnvVal} {head A R m field f : Term}
    (hr : cEval stdAtoms ρ R ∈v cRelType (cEval stdAtoms ρ A))
    (hx : cEval stdAtoms ρ field ∈v cEval stdAtoms ρ A)
    (hf : cEval stdAtoms ρ f ≈v star)
    (ac : Acc (cAccRel (cEval stdAtoms ρ A) (cEval stdAtoms ρ R)) (cEval stdAtoms ρ field))
    (hh : cEval stdAtoms ρ head ≈v cLam (cEval stdAtoms ρ A) (fun y =>
      cLam (cAccV (cEval stdAtoms ρ A) (cEval stdAtoms ρ R) y) (fun _ =>
        cAccRecAt (cEval stdAtoms ρ A) (cEval stdAtoms ρ R) (cEval stdAtoms ρ m) y))) :
    cEval stdAtoms ρ (accIH head A R field f) ≈v cLam (cEval stdAtoms ρ A) (fun y =>
      cLam (cEdge (cEval stdAtoms ρ R) y (cEval stdAtoms ρ field)) (fun _ =>
        if cAccRel (cEval stdAtoms ρ A) (cEval stdAtoms ρ R) y (cEval stdAtoms ρ field) then
          cAccRecAt (cEval stdAtoms ρ A) (cEval stdAtoms ρ R) (cEval stdAtoms ρ m) y else empty)) := by
  let E := cEval stdAtoms ρ
  apply cLam_congr (cEval_extOn _ _ _ _) (by
    intro y z _ _ he; apply cLam_rel (cApp_congr (cApp_congr (equiv_refl _) he) (equiv_refl _))
    intro _ _ _; exact guarded_congr he) (equiv_refl _)
  intro y hy
  have hrel : cEval stdAtoms (envExtend ρ y) (R.rename Nat.succ) ≈v E R := cEval_rename _ _ _ _
  have hx' : cEval stdAtoms (envExtend ρ y) (field.rename Nat.succ) ≈v E field := cEval_rename _ _ _ _
  have ed := cApp_congr (cApp_congr hrel (equiv_refl y)) hx'
  apply cLam_congr (cEval_extOn _ _ _ _) (fun _ _ _ _ _ => equiv_refl _) ed
  intro q hq
  have pred : cAccRel (E A) (E R) y (E field) :=
    ⟨hy,(cPropAt_mem_iff_star (edge_prop hr hy hx) ((mem_congr_right ed).mp hq)).2⟩
  rw [if_pos pred]
  let σ := envExtend (envExtend ρ y) q
  have head' : cEval stdAtoms σ (head.shift 2 0) ≈v E head := cEval_shift _ _ _ _
  have f' : cEval stdAtoms σ (f.shift 2 0) ≈v E f := cEval_shift _ _ _ _
  have proof := cApp_congr (cApp_congr (equiv_trans f' hf) (equiv_refl y)) (equiv_refl q)
  rw [cApp_star,cApp_star] at proof
  have first := equiv_trans (cApp_congr (equiv_trans head' hh) (equiv_refl y)) (cApp_cLam_direct stepExt hy)
  exact equiv_trans (cApp_congr first proof) (cApp_cLam_direct stepExt
    (mem_cPropAt_iff.mpr ⟨equiv_refl _, ac.inv pred⟩))

open Classical in
private theorem acc_data {ls es A R mot m x field f ρ}
    (hg : EnvHGood ρ) (sp : Spine (M := stdAtoms) ρ (accSource ls es A R mot m x field f))
    (right : Spine (M := stdAtoms) ρ (accTarget ls es A R mot m field f))
    (he : cEval stdAtoms ρ x ≈v cEval stdAtoms ρ field) :
    cEval stdAtoms ρ (accSource ls es A R mot m x field f) ≈v cEval stdAtoms ρ (accTarget ls es A R mot m field f) := by
  let ns := ls.map evalLevel
  let E := cEval stdAtoms ρ
  have head : E (stdHead 22 ls es) ≈v cLam (cSort (ns.headD 0)) (fun D => cLam (cRelType D) (fun rel =>
    cLam (cAccMotive D rel (ns[1]?.getD 0)) (fun M => cLam (cAccMinor D rel M) (fun v => cLam D (fun i =>
      cLam (cAccV D rel i) (fun _ => cAccRecAt D rel v i)))))) := equiv_refl _
  have s₁ := sp.fn.fn.fn.fn.fn.beta head stepExt
  have s₂ := sp.fn.fn.fn.fn.beta s₁.2 stepExt
  have s₃ := sp.fn.fn.fn.beta s₂.2 stepExt
  have s₄ := sp.fn.fn.beta s₃.2 stepExt
  have s₅ := sp.fn.beta s₄.2 stepExt
  have s₆ := sp.beta s₅.2 stepExt
  have hx := (mem_congr_left he).mp s₅.1
  have hm : cApp (E m) (E field) ∈v cPi (cAccPred (E A) (E R) (E field)) (fun _ =>
      cPi (cAccIH (E A) (E R) (E mot) (E field)) (fun _ => cApp (cApp (E mot) (E field)) star)) :=
    cApp_mem (B := fun i => cPi (cAccPred (E A) (E R) i) (fun _ =>
      cPi (cAccIH (E A) (E R) (E mot) i) (fun _ => cApp (cApp (E mot) i) star))) stepExt s₄.1 hx
  have ga : HGood (E A) := cEval_hGood _ _ hg
  have gr : HGood (E R) := cEval_hGood _ _ hg
  have gi : HGood (E field) := cEval_hGood _ _ hg
  have gm : HGood (E mot) := cEval_hGood _ _ hg
  have eta := cEta_equiv stepExt (by intro _ _; semGood) hm
  have hf := (right.fn.beta eta stepExt).1
  have fs := (cPropAt_mem_iff_star (pi_prop (fun _ _ => pi_prop (fun _ _ => cPropAt_mem_cPropUAt _))) hf).1
  have ac := pred_accessible hf
  have moved := cAccRecAt_congr (equiv_refl (E A)) (equiv_refl (E R)) (equiv_refl (E m)) he
  have lhs := equiv_trans s₆.2 moved
  rw [cAccRecAt, dif_pos ac] at lhs
  exact equiv_trans (equiv_trans lhs (accValue_ih ac)) (cApp_congr
    (cApp_congr (equiv_refl _) (equiv_symm fs)) (equiv_symm (ih_eval s₂.1 hx fs ac s₄.2)))

end IndexedIota

private theorem prefix_lookup {id : Nat} (small : id < 17) :
    VerifiedEnv.standard.lookup id = VerifiedEnv.withOr.lookup id := by
  change (if id == 22 then _ else if id == 21 then _ else if id == 20 then _ else
    if id == 19 then _ else if id == 18 then _ else if id == 17 then _ else _) = _
  repeat' rw [if_neg (by intro h; have := eq_of_beq h; omega)]
  rfl

open IndexedIota in
theorem standard_cEnvModel_of_indexSound (matchIndex : StandardIotaIndexSound) :
    CEnvModel stdAtoms VerifiedEnv.standard where
  constTyped := fun hd _ hl he _ _ _ ht ρ _ => stdAtoms_constTyped_standard hd hl he ht ρ
  deltaSound := by
    intro cid d val ls es result hd hk
    let check := fun (e : Decl) => match e.kind with | .def_ _ true => false | _ => true
    have b := all_true.mp (by rfl : VerifiedEnv.standard.decls.all check = true) d (lookup_entry hd).1
    dsimp only [check] at b; rw [hk] at b; cases b
  iotaSound := by
    intro rd cd ri ci ls cls es rfs params minors indices fields ihs motive minor T ctx ρ hr kr hc kc
      hcLs hfs hind hit hp hcp hm hi hf hminor hih _ _ _ _ _ _ hrt hct hlhs hrhs hl hctx hs ht
    have ctorMem := lookup_item_mem hit
    let check := fun (d : Decl) => match d.kind with
      | .recursor ri => if d.id < 17 then ri.ctorIds.all (fun i => decide (i < 17)) else decide (d.id = 19 ∨ d.id = 22)
      | _ => true
    have info := all_true.mp (by rfl : VerifiedEnv.standard.decls.all check = true) rd (lookup_entry hr).1
    dsimp only [check] at info; rw [kr] at info
    dsimp only at info
    by_cases small : rd.id < 17
    · rw [if_pos small] at info
      have csmall : cd.id < 17 := of_decide_eq_true (all_true.mp info _ ctorMem)
      exact withOr_iota (.intro (prefix_lookup small ▸ hr) kr (prefix_lookup csmall ▸ hc) kc
        hcLs hfs hind hit hp hcp hm hi hf hminor hih) ρ _ (cEval_hGood _ _ hctx.1) hs ht
    rw [if_neg small] at info
    by_cases prop : cEval stdAtoms ρ T ∈v cPropU
    · exact equiv_trans (cPropAt_mem_iff_star prop (appChainValid_mem hs)).1
        (equiv_symm (cPropAt_mem_iff_star prop (appChainValid_mem ht)).1)
    rcases of_decide_eq_true info with rid | rid <;> rw [rid] at hr <;> cases Option.some.inj hr.symm <;> cases kr
    · change cd.id ∈ [18] at ctorMem
      rw [List.mem_singleton.mp ctorMem] at hc; cases Option.some.inj hc.symm; cases kc
      cases hcLs; obtain ⟨A,rfl⟩ := len1 hp; obtain ⟨m,rfl⟩ := len1 hm; obtain ⟨a,b,rfl⟩ := len2 hi
      obtain ⟨field,rfl⟩ := len1 hf; cases Option.some.inj hminor; cases Option.some.inj hfs; cases Option.some.inj hih
      exact eq_data ⟨_,hs,prop⟩ (matchIndex.eq _ _ _ _ _ _ _ _ _ _ _ hrt hct hlhs hrhs hl hctx hs ht prop)
    · change cd.id ∈ [21] at ctorMem
      rw [List.mem_singleton.mp ctorMem] at hc; cases Option.some.inj hc.symm; cases kc
      cases hcLs; obtain ⟨A,R,rfl⟩ := len2 hp; obtain ⟨m,rfl⟩ := len1 hm; obtain ⟨x,rfl⟩ := len1 hi
      obtain ⟨field,f,rfl⟩ := len2 hf; cases Option.some.inj hminor
      change some [⟨1,[StandardInductives.accY,StandardInductives.accEdge],[.var 1]⟩] = some rfs at hfs
      cases Option.some.inj hfs; cases Option.some.inj hih
      exact acc_data hctx.1 ⟨_,hs,prop⟩ ⟨_,ht,prop⟩ (matchIndex.acc _ _ _ _ _ _ _ _ _ _ _ _ hrt hct hlhs hrhs hl hctx hs ht prop)

theorem consistency_standard_le_of_indexSound (matchIndex : StandardIotaIndexSound) :
    ¬ ∃ (e : Term) (eff : TaintEffect), HasTypeLe 2 VerifiedEnv.standard [] e (.const 0 [] []) eff :=
  consistency_of_cEnvModel (standard_cEnvModel_of_indexSound matchIndex) (equiv_refl _)

private def stripKind (d : Decl) : Decl := {d with kind := .thm .prop}

private def withoutRules (env : Env) : Env :=
  {env with decls := env.decls.map stripKind}

private theorem inert_lookup_list (id : Nat) (ds : List Decl) :
    Env.lookupList id (ds.map stripKind) = (Env.lookupList id ds).map stripKind := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, Env.lookupList]
    change (if id == d.id then some (stripKind d) else _) = _
    split <;> first | rfl | exact ih

private abbrev inertStandard := withoutRules VerifiedEnv.standard

private theorem inert_entry {cid d} (hd : inertStandard.lookup cid = some d) :
    ∃ old, VerifiedEnv.standard.lookup cid = some old ∧ d = {old with kind := .thm .prop} := by
  change Env.lookupList cid (VerifiedEnv.standard.decls.map stripKind) = some d at hd
  rw [inert_lookup_list] at hd
  obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨a, ha, eq.symm⟩

private theorem inert_model : CEnvModel stdAtoms inertStandard where
  constTyped := by
    intro cid d ls es ty hd _ hl he _ _ _ ht ρ _
    obtain ⟨old, ho, rfl⟩ := inert_entry hd
    exact stdAtoms_constTyped_standard ho hl he ht ρ
  deltaSound := by intro _ _ _ _ _ _ hd hk; obtain ⟨_, _, rfl⟩ := inert_entry hd; cases hk
  iotaSound := by
    intro rd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hk
    obtain ⟨_, _, rfl⟩ := inert_entry (cid := rd.id) hd; cases hk

section InertCast
open VerifiedEnv.UniverseTransport

local macro "certI" ctx:term "," e:term : term =>
  `(((BoundedChecker.infer 2 16 inertStandard $ctx $e).get (by rfl)).typed)
local macro "ascribeI" ctx:term "," e:term "," ty:term : term =>
  `(((BoundedChecker.ascribe ((BoundedChecker.infer 2 16 inertStandard $ctx $e).get (by rfl)) $ty).get
    (by rfl)).down)
local macro "boundsI" : term => `(⟨⟨rfl,rfl⟩, DaoliUCIC.all_true.mp rfl⟩)
local macro "sortI" : term => `(HasTypeLe.sort (by decide) (by rfl))

private theorem inertMotive : HasTypeLe 2 inertStandard [] motive motiveTy .cleanS1 := by
  let c : Ctx := ⟨.type0, .cleanS1, none⟩ :: baseCtx
  let d : Ctx := ⟨eqAt (.var 1) (.var 0), .cleanS1, none⟩ :: c
  have inner : HasTypeLe 2 inertStandard c proofLam (.pi .domain .cleanS1 .cleanS1
      (eqAt (.var 1) (.var 0)) .type0) .cleanS1 := .lam (certI c, (eqAt (.var 1) (.var 0)))
    (ascribeI d, arrow, Term.type0) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl
  exact .lam sortI (.lam sortI inner ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl

private theorem inertBeta : DefEqLe 2 inertStandard baseCtx atRefl (.piClean a (.var 1)) .type0 .cleanS1 := by
  let first := (Term.lamClean .type0 proofLam).substTop a
  let second := (proofLam.bind (Term.upSub (Term.replace 0 a))).substTop a
  have h₁ := DefEqLe.beta (eff := .cleanS1) (certI baseCtx, (.app motive a)) (certI baseCtx, first) boundsI rfl
  have c₂ := DefEqLe.appCong (eff := .cleanS1) h₁ (.refl (certI baseCtx, a) rfl)
    (certI baseCtx, (motive.mkApps [a,a])) (certI baseCtx, (.app first a)) boundsI rfl
  have h₂ := DefEqLe.beta (eff := .cleanS1) (certI baseCtx, (.app first a)) (certI baseCtx, second) boundsI rfl
  have c₃ := DefEqLe.appCong (eff := .cleanS1) (.trans c₂ h₂ (eff := .cleanS1) rfl rfl)
    (.refl (certI baseCtx, reflA) rfl) (ascribeI baseCtx, atRefl, Term.type0)
    (ascribeI baseCtx, (.app second reflA), Term.type0) boundsI rfl
  exact .trans c₃ (.beta (eff := .cleanS1) (ascribeI baseCtx, (.app second reflA), Term.type0)
    (ascribeI baseCtx, (.piClean a (.var 1)), Term.type0) boundsI rfl) rfl rfl

theorem castTerm_aczel_unmarked_sound : cEval stdAtoms (fun _ => empty) castTerm ∈v
    cEval stdAtoms (fun _ => empty) castTy := by
  have minorTyped : HasTypeLe 2 inertStandard [] minor (.piClean .type0 atRefl) .cleanS1 :=
    .lam sortI (.conv (certI baseCtx, idAtA) (.symm inertBeta rfl)
      (ascribeI baseCtx, atRefl, Term.type0) rfl rfl rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl
  have ht : HasTypeLe 2 inertStandard [] castTerm castTy .cleanS1 :=
    .app (.app (certI [], recursor) inertMotive rfl rfl rfl) minorTyped rfl rfl rfl
  exact appChainValid_mem ((carneiro_soundness_le inert_model).1 ht _ (ctxValid_nil _))

end InertCast

namespace Unmatched

abbrev domain := Term.constSimple 9
abbrev zero := Term.constSimple 10
abbrev one := Term.app (Term.constSimple 11) zero
abbrev level := Level.succ .zero
abbrev eqAt (a b : Term) := (Term.const 17 [level] []).mkApps [domain,a,b]
abbrev reflAt (a : Term) := (Term.const 18 [level] []).mkApps [domain,a]
abbrev motive := Term.lamClean domain (Term.lamClean domain
  (.lam .domain .cleanS1 .cleanS1 (eqAt (.var 1) (.var 0)) domain))
abbrev minor := Term.lamClean domain (.var 0)
abbrev partialRec := (Term.const 19 [level,level] []).mkApps [domain,motive,minor,zero,zero]
abbrev redex (field : Term) := Term.app partialRec (reflAt field)
abbrev reduct (field : Term) := Term.app minor field

theorem operational_step (field : Term) : IotaStep VerifiedEnv.standard (redex field) (reduct field) := by
  exact .intro (rd := (VerifiedEnv.standard.lookup 19).get (by rfl))
    (cd := (VerifiedEnv.standard.lookup 18).get (by rfl)) (ls := [level,level]) (cls := [level])
    (es := []) (params := [domain]) (minors := [minor]) (indices := [zero,zero]) (fields := [field])
    (motive := motive) (minor := minor) (ihs := [])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem zero_mem : v0 ∈v cNat := mem_cNat_iff.mpr ⟨0, equiv_refl _⟩

private theorem one_eq (ρ : EnvVal) : cEval stdAtoms ρ one ≈v v1 := succ_read zero_mem

private theorem one_mem (ρ : EnvVal) : cEval stdAtoms ρ one ∈v cNat := mem_cNat_iff.mpr ⟨1, one_eq ρ⟩

theorem eq_types_agree (ρ : EnvVal) : cEval stdAtoms ρ (eqAt zero zero) ≈v cEval stdAtoms ρ (eqAt one one) :=
  equiv_trans (eq_read (l := 1) cNat_mem_cSort1 zero_mem zero_mem)
    (equiv_trans (cPropAt_equiv_iff.mpr ⟨fun _ => equiv_refl _, fun _ => equiv_refl _⟩)
      (equiv_symm (eq_read (l := 1) cNat_mem_cSort1 (one_mem ρ) (one_mem ρ))))

theorem proof_in_other_fiber (ρ : EnvVal) : cEval stdAtoms ρ (reflAt one) ∈v cEval stdAtoms ρ (eqAt zero zero) := by
  change cApp (cApp star cNat) _ ∈v eqRaw 1 cNat v0 v0
  rw [cApp_star, cApp_star]
  exact (mem_congr_right (eq_read cNat_mem_cSort1 zero_mem zero_mem)).mpr
    (mem_cPropAt_iff.mpr ⟨equiv_refl _, equiv_refl _⟩)

end Unmatched

open Unmatched in
/-- In the fixed two-valued `stdAtoms` evaluator, the two raw `Eq.rec` steps have
equivalent sources but inequivalent reducts. The mismatched proof belongs to the
requested semantic fiber. No `Acc.rec` witness or declarative inconsistency follows. -/
theorem unmatched_iota_with_propext_inconsistent (ρ : EnvVal) :
    ¬ (cEval stdAtoms ρ (redex zero) ≈v cEval stdAtoms ρ (reduct zero) ∧
       cEval stdAtoms ρ (redex one) ≈v cEval stdAtoms ρ (reduct one)) := by
  intro ⟨h₀, h₁⟩
  have proofs : cEval stdAtoms ρ (reflAt zero) ≈v cEval stdAtoms ρ (reflAt one) := by
    change cApp (cApp star cNat) _ ≈v cApp (cApp star cNat) _
    simp only [cApp_star]; exact equiv_refl _
  have sources := cApp_congr (equiv_refl (cEval stdAtoms ρ partialRec)) proofs
  have r₀ : cEval stdAtoms ρ (reduct zero) ≈v v0 := cApp_cLam_direct (f := id) stepExt zero_mem
  have r₁ : cEval stdAtoms ρ (reduct one) ≈v v1 :=
    equiv_trans (cApp_cLam_direct (f := id) stepExt (one_mem ρ)) (one_eq ρ)
  exact v0At_not_equiv_v1At (equiv_trans (equiv_symm r₀) (equiv_trans (equiv_symm h₀)
    (equiv_trans sources (equiv_trans h₁ r₁))))

private theorem ascribe_transfer {b env env' ctx e expected} {r : BoundedChecker.Inferred b env ctx e}
    (hr : HasTypeLe b env' ctx e r.ty r.eff) (accept : (BoundedChecker.ascribe r expected).isSome) :
    HasTypeLe b env' ctx e expected r.eff := by
  obtain ⟨ty, eff, h⟩ := r
  by_cases same : ty = expected
  · subst expected; exact hr
  · unfold BoundedChecker.ascribe at accept
    rw [dif_neg same] at accept
    cases ty <;> cases expected <;> try contradiction
    dsimp only at accept
    repeat' split at accept <;> try contradiction
    exact .conv hr (.symm (.sortEq (by assumption) (by assumption) (by assumption)) (by assumption))
      (.sort (by assumption) (by assumption)) (by assumption) (by assumption) (by assumption)

private theorem pack_transfer {b env env' ctx e ty eff} {r : BoundedChecker.Inferred b env ctx e}
    {proof : ∀ _ : typingLevelsLe b ctx e ty = true, HasTypeLe b env ctx e ty eff}
    (packed : (if h : typingLevelsLe b ctx e ty then some ⟨ty,eff,proof h⟩ else none) = some r)
    (typed : ∀ _ : typingLevelsLe b ctx e ty = true, HasTypeLe b env' ctx e ty eff) :
    HasTypeLe b env' ctx e r.ty r.eff := by
  split at packed
  · cases Option.some.inj packed; exact typed (by assumption)
  · cases packed

private theorem inferred_transfer (fuel : Nat) (ctx : Ctx) (e : Term)
    (r : BoundedChecker.Inferred 2 VerifiedEnv.standard ctx e)
    (accepted : BoundedChecker.infer 2 fuel VerifiedEnv.standard ctx e = some r) :
    HasTypeLe 2 inertStandard ctx e r.ty r.eff := by
  induction fuel generalizing ctx e with
  | zero => cases accepted
  | succ n ih =>
    cases e with
    | sort l =>
      simp only [BoundedChecker.infer] at accepted
      split at accepted
      · exact pack_transfer accepted (fun hb => .sort (by assumption) hb)
      · cases accepted
    | var i =>
      simp only [BoundedChecker.infer] at accepted
      obtain ⟨⟨entry, hl⟩, _, rest⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨wf, _, packed⟩ := Option.bind_eq_some_iff.mp rest
      exact pack_transfer packed (fun hb => .var hl wf.down.1 wf.down.2 hb)
    | const id ls es =>
      simp only [BoundedChecker.infer] at accepted
      obtain ⟨⟨d, hd⟩, _, rest⟩ := Option.bind_eq_some_iff.mp accepted
      dsimp only at rest
      repeat' split at rest <;> try contradiction
      obtain ⟨⟨ty, ht⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨base, hbase⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨total, hj⟩, _, packed⟩ := Option.bind_eq_some_iff.mp rest
      have lookup : inertStandard.lookup id = some {d with kind := .thm .prop} := by
        change Env.lookupList id (VerifiedEnv.standard.decls.map stripKind) = _; rw [inert_lookup_list]; change (VerifiedEnv.standard.lookup id).map stripKind = _
        rw [hd]; rfl
      exact pack_transfer packed (fun hb => .const lookup (by assumption) (by assumption) (by assumption)
        (all_true.mp (by assumption)) (fun a ha => and_true.mp (all_true.mp (by assumption) a ha)) ht hbase hj hb)
    | pi role de le a b =>
      simp only [BoundedChecker.infer] at accepted
      obtain ⟨⟨ty,ea,ha⟩, h₁, rest⟩ := Option.bind_eq_some_iff.mp accepted
      cases ty <;> try contradiction
      obtain ⟨⟨ty,eb,hb⟩, h₂, rest⟩ := Option.bind_eq_some_iff.mp rest
      cases ty <;> try contradiction
      obtain ⟨wd, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨wl, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨eff, hj⟩, _, packed⟩ := Option.bind_eq_some_iff.mp rest
      exact pack_transfer packed (fun bound => .pi (ih _ _ _ h₁) (ih _ _ _ h₂) wd.down wl.down hj bound)
    | lam role de ce a b =>
      simp only [BoundedChecker.infer] at accepted
      obtain ⟨⟨ty,ea,ha⟩, h₁, rest⟩ := Option.bind_eq_some_iff.mp accepted
      cases ty <;> try contradiction
      obtain ⟨body, h₂, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨wd, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨wc, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨cap, hc⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      dsimp only at rest
      repeat' split at rest <;> try contradiction
      obtain ⟨⟨eff, hj⟩, _, packed⟩ := Option.bind_eq_some_iff.mp rest
      exact pack_transfer packed (fun bound => .lam (ih _ _ _ h₁) (ih _ _ _ h₂) wd.down wc.down hc
        (by assumption) (by assumption) hj bound)
    | app f a =>
      simp only [BoundedChecker.infer] at accepted
      obtain ⟨⟨ty,ef,hf⟩, h₁, rest⟩ := Option.bind_eq_some_iff.mp accepted
      cases ty <;> try contradiction
      obtain ⟨arg, h₂, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, asc, rest⟩ := Option.bind_eq_some_iff.mp rest
      split at rest <;> try contradiction
      obtain ⟨⟨eff, hj⟩, _, packed⟩ := Option.bind_eq_some_iff.mp rest
      exact pack_transfer packed (fun bound => .app (ih _ _ _ h₁)
        (ascribe_transfer (ih _ _ _ h₂) (Option.isSome_iff_exists.mpr ⟨_, asc⟩)) (by assumption) hj bound)
    | letIn a v b =>
      simp only [BoundedChecker.infer] at accepted
      obtain ⟨⟨ty,ea,ha⟩, h₁, rest⟩ := Option.bind_eq_some_iff.mp accepted
      cases ty <;> try contradiction
      obtain ⟨val, h₂, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, asc, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨pre, hp⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨body, h₃, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨eff, hj⟩, _, packed⟩ := Option.bind_eq_some_iff.mp rest
      exact pack_transfer packed (fun bound => .letIn (ih _ _ _ h₁)
        (ascribe_transfer (ih _ _ _ h₂) (Option.isSome_iff_exists.mpr ⟨_, asc⟩)) hp (ih _ _ _ h₃) hj bound)

theorem boundedChecker_sound_std {fuel ctx e r} (ok : BoundedChecker.infer 2 fuel VerifiedEnv.standard ctx e = some r) :
    TyMotive stdAtoms ctx e r.ty := (carneiro_soundness_le inert_model).1 (inferred_transfer _ _ _ _ ok)

namespace Unmatched

private abbrev ReadsStandard (env : Env) := ∀ {fuel ctx e r},
  BoundedChecker.infer 2 fuel VerifiedEnv.standard ctx e = some r → HasTypeLe 2 env ctx e r.ty r.eff

local macro "readNatTerm" reader:term "," ctx:term "," term:term : term =>
  `($reader (fuel := 16) (ctx := $ctx) (e := $term)
    (r := (BoundedChecker.infer 2 16 VerifiedEnv.standard $ctx $term).get (by rfl)) (by rfl))

private abbrev fiber (idx : Term) := motive.mkApps [idx, idx, reflAt idx]

local macro "fiberBeta" reader:term "," ctx:term "," idx:term : term => `(by
  let first := Term.lamClean domain (.lam .domain .cleanS1 .cleanS1 (eqAt (Term.shift 1 0 $idx) (.var 0)) domain)
  let second := Term.lam .domain .cleanS1 .cleanS1 (eqAt $idx $idx) domain
  have bounds := fun {effects : List TaintEffect} (h : effects.all (fun e => e.leTaint .cleanS1) = true) =>
    (show EffectsBound .cleanS1 effects from ⟨⟨rfl,rfl⟩, all_true.mp h⟩)
  have b₁ := DefEqLe.beta (readNatTerm $reader, $ctx, (.app motive $idx)) (readNatTerm $reader, $ctx, first) (bounds rfl) rfl
  have a₂ := DefEqLe.appCong b₁ (.refl (readNatTerm $reader, $ctx, $idx) rfl)
    (readNatTerm $reader, $ctx, (motive.mkApps [$idx,$idx])) (readNatTerm $reader, $ctx, (.app first $idx)) (bounds rfl) rfl
  have b₂ := DefEqLe.beta (readNatTerm $reader, $ctx, (.app first $idx)) (readNatTerm $reader, $ctx, second) (bounds rfl) rfl
  have a₃ := DefEqLe.appCong (.trans a₂ b₂ (eff := .cleanS1) rfl rfl) (.refl (readNatTerm $reader, $ctx, (reflAt $idx)) rfl)
    (readNatTerm $reader, $ctx, (fiber $idx)) (readNatTerm $reader, $ctx, (.app second (reflAt $idx))) (bounds rfl) rfl
  exact .trans a₃ (.beta (readNatTerm $reader, $ctx, (.app second (reflAt $idx)))
    (readNatTerm $reader, $ctx, domain) (bounds rfl) rfl) rfl rfl)

private abbrev lastPi := Term.pi .elim .cleanS1 .cleanS1 (eqAt zero zero)
  (motive.mkApps [zero,zero,.var 0])

set_option maxHeartbeats 1200000 in
private theorem partial_typed {env} (read : ReadsStandard env) : HasTypeLe 2 env [] partialRec lastPi .cleanS1 := by
  let ctx : Ctx := [⟨domain, .cleanS1, none⟩]
  have beta : DefEqLe 2 env ctx (fiber (.var 0)) domain .type0 .cleanS1 := fiberBeta read, ctx, (.var 0)
  have hm : HasTypeLe 2 env [] minor (.piClean domain (fiber (.var 0))) .cleanS1 :=
    .lam (readNatTerm read, [], domain) (.conv (readNatTerm read, ctx, (.var 0)) (.symm beta rfl)
      (readNatTerm read, ctx, (fiber (.var 0))) rfl rfl rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl
  have start := readNatTerm read, [], ((Term.const 19 [level,level] []).mkApps [domain,motive])
  have mid := HasTypeLe.app (eff := .cleanS1) start hm rfl rfl rfl
  have left := HasTypeLe.app (eff := .cleanS1) mid (readNatTerm read, [], zero) rfl rfl rfl
  exact .app left (readNatTerm read, [], zero) rfl rfl rfl

private theorem zero_beta {env} (read : ReadsStandard env) : DefEqLe 2 env [] (fiber zero) domain .type0 .cleanS1 :=
  fiberBeta read, [], zero

private theorem matched_typed {env} (read : ReadsStandard env) : HasTypeLe 2 env [] (redex zero) domain .cleanS1 := by
  exact .conv (.app (partial_typed read) (readNatTerm read, [], (reflAt zero)) rfl rfl rfl)
    (zero_beta read) (readNatTerm read, [], domain) rfl rfl rfl

theorem matched_redex_typed : HasTypeLe 2 VerifiedEnv.standard [] (redex zero) domain .cleanS1 :=
  matched_typed (fun {_ _ _ r} _ => r.typed)

/-- The bounded checker infers the major's own fiber and rejects the requested one.
This checks the concrete mismatch, not completeness of the conversion search. -/
theorem mismatched_major_rejected :
    let major := (BoundedChecker.infer 2 16 VerifiedEnv.standard [] (reflAt one)).get (by rfl)
    major.ty = eqAt one one ∧ BoundedChecker.ascribe major (eqAt zero zero) = none := ⟨rfl,rfl⟩

private theorem redex_chains (ρ : EnvVal) (hg : EnvHGood ρ) (field : Term)
    (same : cEval stdAtoms ρ (eqAt field field) ≈v cEval stdAtoms ρ (eqAt zero zero))
    (arg : AppChainValid stdAtoms ρ (reflAt field) (cEval stdAtoms ρ (eqAt field field))) :
    AppChainValid stdAtoms ρ (redex field) cNat := by
  have ctx : CtxValid stdAtoms [] ρ := ⟨hg, fun _ _ h => nomatch h⟩
  have read : ReadsStandard inertStandard := fun h => inferred_transfer _ _ _ _ h
  have fn := (carneiro_soundness_le inert_model).1 (partial_typed read) ρ ctx
  have ha := appChainValid_congr same arg
  let cod := motive.mkApps [zero,zero,.var 0]
  have ext := cEval_familyExt stdAtoms ρ cod (cEval stdAtoms ρ (eqAt zero zero))
  have reflEq : cEval stdAtoms ρ (reflAt field) ≈v cEval stdAtoms ρ (reflAt zero) := by
    change cApp (cApp star cNat) _ ≈v cApp (cApp star cNat) _
    simp only [cApp_star]; exact equiv_refl _
  have out := equiv_trans (cEval_congr stdAtoms cod (envExtend_congr (fun _ => equiv_refl _) reflEq))
    (equiv_trans (equiv_symm (cEval_substTop stdAtoms ρ cod (reflAt zero)))
      ((carneiro_soundness_le inert_model).2 (zero_beta read) ρ ctx))
  exact ⟨(mem_congr_right out).mp (cApp_mem ext (appChainValid_mem fn) (appChainValid_mem ha)),
    _, _, ext, fun x hx => cEval_hGood _ _ (envExtend_hGood hg (hGood_mem (cEval_hGood _ _ hg) hx)), fn, ha, out⟩

private theorem one_chains (ρ : EnvVal) (hg : EnvHGood ρ) :
    AppChainValid stdAtoms ρ (redex one) cNat ∧ AppChainValid stdAtoms ρ (reduct one) cNat := by
  have read : ReadsStandard inertStandard := fun h => inferred_transfer _ _ _ _ h
  have ctx : CtxValid stdAtoms [] ρ := ⟨hg, fun _ _ h => nomatch h⟩
  exact ⟨redex_chains ρ hg one (equiv_symm (eq_types_agree ρ))
    ((carneiro_soundness_le inert_model).1 (readNatTerm read, [], (reflAt one)) ρ ctx),
    (carneiro_soundness_le inert_model).1 (readNatTerm read, [], (reduct one)) ρ ctx⟩

end Unmatched

open Unmatched IndexedIota in
/-- Dropping syntactic typing from the Eq field admits `redex one` at Nat. The
matched `redex zero` has an actual bounded typing derivation (`matched_redex_typed`). -/
theorem not_untyped_appChain_index_sound : ¬ (∀ ls es A mot m a b field ctx ρ ty,
    ChainIndexAt ls (eqSource ls es A mot m a b field) (.app m field) a field ctx ρ ty) := by
  intro agree
  let ρ : EnvVal := fun _ => empty
  have ctx := ctxValid_nil stdAtoms
  have ⟨src,tgt⟩ := one_chains ρ ctx.1
  have diff := agree [level,level] [] domain motive minor zero zero one [] ρ domain
    (by simp [level,evalLevel,Level.eval]) ctx src tgt (fun hp => empty_not_equiv_starAt ((cPropAt_mem_iff_star hp zero_mem).1))
  exact v0At_not_equiv_v1At (equiv_trans diff (one_eq ρ))

namespace Unmatched

theorem not_semIotaSound_standard : ¬ SemIotaSound stdAtoms VerifiedEnv.standard := by
  intro raw
  let ρ : EnvVal := fun _ => empty
  have ctx := ctxValid_nil stdAtoms
  have read : Unmatched.ReadsStandard inertStandard := fun h => inferred_transfer _ _ _ _ h
  have ⟨src,tgt⟩ := one_chains ρ ctx.1
  have bound (field : Term) : headBounded (redex field) := by
    change ∀ l, l ∈ [level,level] → evalLevel l ≤ 3
    simp [level,evalLevel,Level.eval]
  apply unmatched_iota_with_propext_inconsistent ρ
  exact ⟨raw (operational_step zero) (bound zero) ctx.1 domain
    ((carneiro_soundness_le inert_model).1 (matched_typed read) ρ ctx)
    ((carneiro_soundness_le inert_model).1 (inferred_transfer 16 [] (reduct zero) _ rfl) ρ ctx),
    raw (operational_step one) (bound one) ctx.1 domain src tgt⟩

end Unmatched

theorem unconditional_checkClosedTermBounded_consistent (fuel : Nat) (e : Term) (eff : TaintEffect) :
    checkClosedTermBounded 2 fuel VerifiedEnv.standard e (.const 0 [] []) eff = false := by
  cases accepted : checkClosedTermBounded 2 fuel VerifiedEnv.standard e (.const 0 [] []) eff with
  | false => rfl
  | true =>
    unfold checkClosedTermBounded at accepted
    have h := (and_true.mp accepted).2
    cases found : BoundedChecker.infer 2 fuel VerifiedEnv.standard [] e with
    | none => rw [found] at h; cases h
    | some r =>
      rw [found] at h
      have ht := ascribe_transfer (inferred_transfer _ _ _ _ found) (and_true.mp h).1
      exact (consistency_of_cEnvModel inert_model (equiv_refl _) ⟨e,r.eff,ht⟩).elim


/-! ### 10. The unrestricted universe premise -/

structure CarneiroUniverses.{v} where
  U : Nat → AczelV.{v}
  prop : U 0 = cPropUAt
  next : ∀ n, U n ∈v U (n+1)
  inclusion : ∀ n x, x ∈v U n → x ∈v U (n+1)
  good : ∀ n, IsHGoodType (U n)
  filtered : ∀ n x, x ∈v U n → IsHGoodType x
  smallUnit : v1At ∈v U 1
  smallBool : cBoolAt ∈v U 1
  smallNat : cNatAt ∈v U 1
  product : ∀ n A B, A ∈v U (n+1) → FamilyExt A B →
    (∀ x, x ∈v A → B x ∈v U (n+1)) → cPiSet A B ∈v U (n+1)

structure CarneiroTower.{v} : Prop where
  exists_universes : Nonempty CarneiroUniverses.{v}

theorem CarneiroUniverses.cumulative (W : CarneiroUniverses.{u}) {i j : Nat} (h : i ≤ j) {x}
    (hx : x ∈v W.U i) : x ∈v W.U j := by
  induction h with
  | refl => exact hx
  | step _ ih => exact W.inclusion _ _ ih

open Classical in
def towerPi (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}) : AczelV.{u} :=
  if ∀ x, x ∈v A → B x ∈v cPropUAt then cPropAt (∀ x, x ∈v A → starAt ∈v B x) else cPiSet A B

theorem CarneiroUniverses.pi_formation (W : CarneiroUniverses.{u}) {i j A B}
    (domain : A ∈v W.U i) (extB : FamilyExt A B) (cod : ∀ x, x ∈v A → B x ∈v W.U j) :
    towerPi A B ∈v W.U (imaxNat i j) := by
  unfold towerPi
  split
  · exact W.cumulative (Nat.zero_le _) (W.prop ▸ cPropAt_mem_cPropUAt _)
  · rename_i mixed
    have positive : j ≠ 0 := fun hj => mixed (fun x hx => W.prop ▸ hj ▸ cod x hx)
    rw [imaxNat,if_neg positive]
    generalize eq : max i j = k
    cases k with
    | zero => exact (positive (Nat.eq_zero_of_le_zero (eq ▸ Nat.le_max_right i j))).elim
    | succ n =>
      exact W.product n A B (W.cumulative (eq ▸ Nat.le_max_left i j) domain) extB
        (fun x hx => W.cumulative (eq ▸ Nat.le_max_right i j) (cod x hx))

universe w

/- The same tagged-graph operations now act in an arbitrary ambient Aczel universe.
   Only sort formation and primitive smallness draw on the supplied hierarchy. -/
namespace TowerSemantics

class Frame.{v} where
  world : CarneiroUniverses.{v}

variable [W : Frame.{w}]

def cSort : Nat → AczelV.{w}
  | 0 => cPropUAt
  | n+1 => W.world.U (n+1)

private theorem sort_eq (n : Nat) : cSort n = W.world.U n := by
  cases n with | zero => exact W.world.prop.symm | succ _ => rfl

private theorem isHGoodType_cSort (n : Nat) : IsHGoodType (cSort n) := sort_eq _ ▸ W.world.good n

private theorem cSort_mem_isHGoodType {n : Nat} {x : AczelV.{w}} (h : x ∈v cSort n) : IsHGoodType x :=
  W.world.filtered n x (sort_eq n ▸ h)

private theorem cSort_mem_succ (n : Nat) : cSort n ∈v cSort (n+1) := by
  rw [sort_eq n, sort_eq (n+1)]; exact W.world.next n

open Classical in
noncomputable def cLam (A : AczelV.{w}) (f : AczelV.{w} → AczelV.{w}) : AczelV.{w} :=
  if ∀ x, x ∈v A → f x ≈v starAt.{w} then
    starAt.{w}
  else
    cMapGraph A f

open Classical in
noncomputable def cApp (g x : AczelV.{w}) : AczelV.{w} :=
  if g ≈v starAt.{w} then starAt.{w} else cReadGraph g x

omit W in
private theorem cPi_congr {A A' : AczelV.{w}} {B B' : AczelV.{w} → AczelV.{w}}
    (extB : FamilyExt A B) (extB' : FamilyExt A' B')
    (hA : A ≈v A') (hB : ∀ x, x ∈v A → B x ≈v B' x) :
    towerPi A B ≈v towerPi A' B' := by
  have hiff : (∀ x, x ∈v A → B x ∈v cPropUAt.{w}) ↔ (∀ x, x ∈v A' → B' x ∈v cPropUAt.{w}) := by
    constructor
    · intro h x hx
      have hx' := (mem_congr_right hA).mpr hx
      exact (mem_congr_left (hB x hx')).mp (h x hx')
    · intro h x hx
      exact (mem_congr_left (hB x hx)).mpr (h x ((mem_congr_right hA).mp hx))
  unfold towerPi
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropUAt.{w}
  · rw [if_pos hp, if_pos (hiff.mp hp)]
    apply cPropAt_equiv_iff.mpr
    constructor
    · intro h x hx
      have hx' := (mem_congr_right hA).mpr hx
      exact (mem_congr_right (hB x hx')).mp (h x hx')
    · intro h x hx
      exact (mem_congr_right (hB x hx)).mpr (h x ((mem_congr_right hA).mp hx))
  · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
    exact cPiSet_congr extB extB' hA hB

omit W in
private theorem cLam_congr {A A' : AczelV.{w}} {f f' : AczelV.{w} → AczelV.{w}}
    (ef : ExtOn A f) (ef' : ExtOn A' f')
    (hA : A ≈v A') (hf : ∀ x, x ∈v A → f x ≈v f' x) :
    cLam A f ≈v cLam A' f' := by
  have hiff : (∀ x, x ∈v A → f x ≈v starAt.{w}) ↔ (∀ x, x ∈v A' → f' x ≈v starAt.{w}) := by
    constructor
    · intro h x hx
      have hx' := (mem_congr_right hA).mpr hx
      exact equiv_trans (equiv_symm (hf x hx')) (h x hx')
    · intro h x hx
      exact equiv_trans (hf x hx) (h x ((mem_congr_right hA).mp hx))
  unfold cLam
  by_cases hs : ∀ x, x ∈v A → f x ≈v starAt.{w}
  · rw [if_pos hs, if_pos (hiff.mp hs)]; exact equiv_refl _
  · rw [if_neg hs, if_neg (fun h => hs (hiff.mpr h))]
    exact cMapGraph_congr ef ef' hA hf

omit W in
private theorem cApp_congr {g g' x x' : AczelV.{w}} (hg : g ≈v g') (hx : x ≈v x') :
    cApp g x ≈v cApp g' x' := by
  unfold cApp
  have hiff : g ≈v starAt.{w} ↔ g' ≈v starAt.{w} :=
    ⟨fun h => equiv_trans (equiv_symm hg) h, fun h => equiv_trans hg h⟩
  by_cases hs : g ≈v starAt.{w}
  · rw [if_pos hs, if_pos (hiff.mp hs)]; exact equiv_refl _
  · rw [if_neg hs, if_neg (fun h => hs (hiff.mpr h))]
    exact cReadGraph_congr hg hx

omit W in
private theorem cPi_hGood {A : AczelV.{w}} {B : AczelV.{w} → AczelV.{w}}
    (hA : HGood A) (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → HGood (B x)) :
    HGood (towerPi A B) := by
  unfold towerPi
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropUAt.{w}
  · rw [if_pos hp]; exact hGood_cPropAt _
  · rw [if_neg hp]; exact cPiSet_hGood hA extB hB

omit W in
private theorem cLam_hGood {A : AczelV.{w}} {f : AczelV.{w} → AczelV.{w}}
    (hA : HGood A) (hf : ∀ x, x ∈v A → HGood (f x)) :
    HGood (cLam A f) := by
  unfold cLam
  by_cases hs : ∀ x, x ∈v A → f x ≈v starAt.{w}
  · rw [if_pos hs]; exact hGood_starAt
  · rw [if_neg hs]; exact cMapGraph_hGood hA hf

omit W in
private theorem cApp_hGood {g x : AczelV.{w}} (hg : HGood g) : HGood (cApp g x) := by
  unfold cApp
  by_cases hs : g ≈v starAt.{w}
  · rw [if_pos hs]; exact hGood_starAt
  · rw [if_neg hs]; exact cReadGraph_hGood hg

omit W in
private theorem cLam_mem_cPi {A : AczelV.{w}} {B f : AczelV.{w} → AczelV.{w}}
    (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → HGood (B x))
    (ef : ExtOn A f) (hf : ∀ x, x ∈v A → f x ∈v B x) :
    cLam A f ∈v towerPi A B := by
  unfold towerPi cLam
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropUAt.{w}
  · rw [if_pos hp]
    have hstar : ∀ x, x ∈v A → f x ≈v starAt.{w} :=
      fun x hx => (cPropAt_mem_iff_star (hp x hx) (hf x hx)).1
    rw [if_pos hstar]
    exact mem_cPropAt_iff.mpr ⟨equiv_refl _, fun x hx => (cPropAt_mem_iff_star (hp x hx) (hf x hx)).2⟩
  · rw [if_neg hp]
    have hns : ¬ (∀ x, x ∈v A → f x ≈v starAt.{w}) := by
      intro hall
      apply hp
      intro x hx
      cases hGood_good (hB x hx) with
      | inl hpx => exact hpx
      | inr hsf => exact (hsf ((mem_congr_left (hall x hx)).mp (hf x hx))).elim
    rw [if_neg hns]
    exact cMapGraph_mem_cPiSet extB ef hf

omit W in
private theorem cApp_mem {A g a : AczelV.{w}} {B : AczelV.{w} → AczelV.{w}}
    (extB : FamilyExt A B) (hg : g ∈v towerPi A B) (ha : a ∈v A) :
    cApp g a ∈v B a := by
  unfold towerPi at hg
  unfold cApp
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropUAt.{w}
  · rw [if_pos hp] at hg
    have ⟨hgs, hall⟩ := mem_cPropAt_iff.mp hg
    rw [if_pos hgs]
    exact hall a ha
  · rw [if_neg hp] at hg
    have hns : ¬ (g ≈v starAt.{w}) := fun hs =>
      starFree_piSet (cPiSet_familyExt extB) ((mem_congr_left hs).mp hg)
    rw [if_neg hns]
    exact (cReadGraph_mem_cPiSet extB hg ha).2

omit W in
private theorem cApp_cLam_beta {A A' a : AczelV.{w}} {B' f : AczelV.{w} → AczelV.{w}}
    (extB' : FamilyExt A' B') (ef : ExtOn A f)
    (hlam : cLam A f ∈v towerPi A' B') (ha : a ∈v A') (hfa : f a ∈v B' a) :
    cApp (cLam A f) a ≈v f a := by
  unfold towerPi at hlam
  unfold cApp
  by_cases hp : ∀ x, x ∈v A' → B' x ∈v cPropUAt.{w}
  · rw [if_pos hp] at hlam
    have hgs := (mem_cPropAt_iff.mp hlam).1
    rw [if_pos hgs]
    exact equiv_symm (cPropAt_mem_iff_star (hp a ha) hfa).1
  · rw [if_neg hp] at hlam
    have hns : ¬ (cLam A f ≈v starAt.{w}) := fun hs =>
      starFree_piSet (cPiSet_familyExt extB') ((mem_congr_left hs).mp hlam)
    rw [if_neg hns]
    have hmg : cLam A f = cMapGraph A f := by
      unfold cLam at hns ⊢
      by_cases hs : ∀ x, x ∈v A → f x ≈v starAt.{w}
      · rw [if_pos hs] at hns; exact (hns (equiv_refl _)).elim
      · rw [if_neg hs]
    rw [hmg] at hlam ⊢
    have hu := (cReadGraph_mem_cPiSet extB' hlam ha).1
    obtain ⟨x, hx, hpair⟩ := (mem_cMapGraph_iff ef).mp hu.1
    have pe := pair_equiv_iff.mp hpair
    have hax : a ≈v x := singleton_equiv_iff.mp pe.1
    have hry : cReadGraph (cMapGraph A f) a ≈v f x := singleton_equiv_iff.mp pe.2
    exact equiv_trans hry (ef x a hx ((mem_congr_left hax).mpr hx) (equiv_symm hax))

omit W in
private theorem cApp_cLam_direct {A a : AczelV.{w}} {f : AczelV.{w} → AczelV.{w}}
    (ef : ExtOn A f) (ha : a ∈v A) :
    cApp (cLam A f) a ≈v f a := by
  unfold cLam cApp
  by_cases hs : ∀ x, x ∈v A → f x ≈v starAt.{w}
  · rw [if_pos hs, if_pos (equiv_refl _)]
    exact equiv_symm (hs a ha)
  · rw [if_neg hs, if_neg cMapGraph_not_equiv_starAt]
    exact cReadGraph_cMapGraph ef ha

omit W in
private theorem cEta_equiv {A g : AczelV.{w}} {B : AczelV.{w} → AczelV.{w}}
    (extB : FamilyExt A B) (hB : ∀ x, x ∈v A → HGood (B x)) (hg : g ∈v towerPi A B) :
    g ≈v cLam A (fun x => cApp g x) := by
  unfold towerPi at hg
  unfold cLam
  by_cases hp : ∀ x, x ∈v A → B x ∈v cPropUAt.{w}
  · rw [if_pos hp] at hg
    have hgs := (mem_cPropAt_iff.mp hg).1
    have hall : ∀ x, x ∈v A → cApp g x ≈v starAt.{w} := fun x _ => by
      unfold cApp; rw [if_pos hgs]; exact equiv_refl _
    rw [if_pos hall]
    exact hgs
  · rw [if_neg hp] at hg
    have hns : ¬ (g ≈v starAt.{w}) := fun hs =>
      starFree_piSet (cPiSet_familyExt extB) ((mem_congr_left hs).mp hg)
    have hca : ∀ x, cApp g x = cReadGraph g x := fun x => by unfold cApp; rw [if_neg hns]
    have hnotall : ¬ (∀ x, x ∈v A → cApp g x ≈v starAt.{w}) := by
      intro hall
      apply hp
      intro x hx
      cases hGood_good (hB x hx) with
      | inl hpx => exact hpx
      | inr hsf =>
        have hr := (cReadGraph_mem_cPiSet extB hg hx).2
        have hst : cReadGraph g x ≈v starAt.{w} := hca x ▸ hall x hx
        exact (hsf ((mem_congr_left hst).mp hr)).elim
    rw [if_neg hnotall]
    have hmg : cMapGraph A (fun x => cApp g x) ≈v cMapGraph A (fun x => cReadGraph g x) :=
      cMapGraph_congr (fun _ _ _ _ h => cApp_congr (equiv_refl g) h)
        (fun _ _ _ _ h => cReadGraph_congr (equiv_refl g) h) (equiv_refl A)
        (fun x _ => hca x ▸ equiv_refl _)
    exact equiv_symm (equiv_trans hmg (cMapGraph_cReadGraph extB hg))
structure CAtoms where
  const : ConstId → List Nat → AczelV.{w}
  hGood : ∀ cid ns, HGood (const cid ns)

abbrev EnvVal := Nat → AczelV.{w}

def envExtend (ρ : EnvVal) (v : AczelV.{w}) : EnvVal
  | 0 => v
  | i + 1 => ρ i

def envDrop (k : Nat) (ρ : EnvVal) : EnvVal := fun i => ρ (i + k)

def EnvEquiv (ρ₁ ρ₂ : EnvVal) : Prop := ∀ i, ρ₁ i ≈v ρ₂ i

def EnvHGood (ρ : EnvVal) : Prop := ∀ i, HGood (ρ i)

omit W in
private theorem envExtend_congr {ρ₁ ρ₂ : EnvVal} {v₁ v₂ : AczelV.{w}}
    (hρ : EnvEquiv ρ₁ ρ₂) (hv : v₁ ≈v v₂) : EnvEquiv (envExtend ρ₁ v₁) (envExtend ρ₂ v₂) := by
  intro i
  cases i with
  | zero => exact hv
  | succ i => exact hρ i

omit W in
private theorem envExtend_hGood {ρ : EnvVal} {v : AczelV.{w}} (hρ : EnvHGood ρ) (hv : HGood v) :
    EnvHGood (envExtend ρ v) := by
  intro i
  cases i with
  | zero => exact hv
  | succ i => exact hρ i

noncomputable def cEval (M : CAtoms) : EnvVal → Term → AczelV.{w}
  | _, .sort l => cSort (evalLevel l)
  | ρ, .var i => ρ i
  | _, .const cid ls _ => M.const cid (ls.map evalLevel)
  | ρ, .pi _ _ _ a b => towerPi (cEval M ρ a) (fun x => cEval M (envExtend ρ x) b)
  | ρ, .lam _ _ _ a b => cLam (cEval M ρ a) (fun x => cEval M (envExtend ρ x) b)
  | ρ, .app f a => cApp (cEval M ρ f) (cEval M ρ a)
  | ρ, .letIn _ v b => cEval M (envExtend ρ (cEval M ρ v)) b

private theorem cEval_congr (M : CAtoms) (t : Term) :
    ∀ {ρ₁ ρ₂ : EnvVal}, EnvEquiv ρ₁ ρ₂ → cEval M ρ₁ t ≈v cEval M ρ₂ t := by
  induction t with
  | sort _ => intro _ _ _; exact equiv_refl _
  | var i => intro _ _ h; exact h i
  | const _ _ _ => intro _ _ _; exact equiv_refl _
  | pi _ _ _ a b iha ihb =>
    intro ρ₁ ρ₂ h
    exact cPi_congr (fun _ _ _ _ hx => ihb (envExtend_congr (fun _ => equiv_refl _) hx))
      (fun _ _ _ _ hx => ihb (envExtend_congr (fun _ => equiv_refl _) hx))
      (iha h) (fun x _ => ihb (envExtend_congr h (equiv_refl x)))
  | lam _ _ _ a b iha ihb =>
    intro ρ₁ ρ₂ h
    exact cLam_congr (fun _ _ _ _ hx => ihb (envExtend_congr (fun _ => equiv_refl _) hx))
      (fun _ _ _ _ hx => ihb (envExtend_congr (fun _ => equiv_refl _) hx))
      (iha h) (fun x _ => ihb (envExtend_congr h (equiv_refl x)))
  | app f a ihf iha =>
    intro ρ₁ ρ₂ h
    exact cApp_congr (ihf h) (iha h)
  | letIn _ v b _ ihv ihb =>
    intro ρ₁ ρ₂ h
    exact ihb (envExtend_congr h (ihv h))

private theorem cEval_familyExt (M : CAtoms) (ρ : EnvVal) (b : Term) (A : AczelV.{w}) :
    FamilyExt A (fun x => cEval M (envExtend ρ x) b) :=
  fun _ _ _ _ h => cEval_congr M b (envExtend_congr (fun _ => equiv_refl _) h)

private theorem cEval_extOn (M : CAtoms) (ρ : EnvVal) (b : Term) (A : AczelV.{w}) :
    ExtOn A (fun x => cEval M (envExtend ρ x) b) :=
  cEval_familyExt M ρ b A

private theorem cEval_hGood (M : CAtoms) (t : Term) :
    ∀ {ρ : EnvVal}, EnvHGood ρ → HGood (cEval M ρ t) := by
  induction t with
  | sort l => intro _ _; exact (isHGoodType_cSort (evalLevel l)).1
  | var i => intro ρ h; exact h i
  | const cid ls _ => intro _ _; exact M.hGood cid (ls.map evalLevel)
  | pi _ _ _ a b iha ihb =>
    intro ρ h
    have hA := iha h
    exact cPi_hGood hA (cEval_familyExt M ρ b _)
      (fun x hx => ihb (envExtend_hGood h (hGood_mem hA hx)))
  | lam _ _ _ a b iha ihb =>
    intro ρ h
    have hA := iha h
    exact cLam_hGood hA (fun x hx => ihb (envExtend_hGood h (hGood_mem hA hx)))
  | app f a ihf _ =>
    intro ρ h
    exact cApp_hGood (ihf h)
  | letIn _ v b _ ihv ihb =>
    intro ρ h
    exact ihb (envExtend_hGood h (ihv h))

private theorem cEval_rename (M : CAtoms) (t : Term) :
    ∀ (σ : Nat → Nat) (ρ : EnvVal),
      cEval M ρ (t.rename σ) ≈v cEval M (fun i => ρ (σ i)) t := by
  induction t with
  | sort _ => intro _ _; exact equiv_refl _
  | var _ => intro _ _; exact equiv_refl _
  | const _ _ _ => intro _ _; exact equiv_refl _
  | pi _ _ _ a b iha ihb =>
    intro σ ρ
    apply cPi_congr (cEval_familyExt M ρ _ _) (cEval_familyExt M (fun i => ρ (σ i)) b _) (iha σ ρ)
    intro x _
    refine equiv_trans (ihb (Term.upRen σ) (envExtend ρ x)) (cEval_congr M b ?_)
    intro i; cases i <;> exact equiv_refl _
  | lam _ _ _ a b iha ihb =>
    intro σ ρ
    apply cLam_congr (cEval_extOn M ρ _ _) (cEval_extOn M (fun i => ρ (σ i)) b _) (iha σ ρ)
    intro x _
    refine equiv_trans (ihb (Term.upRen σ) (envExtend ρ x)) (cEval_congr M b ?_)
    intro i; cases i <;> exact equiv_refl _
  | app f a ihf iha =>
    intro σ ρ; exact cApp_congr (ihf σ ρ) (iha σ ρ)
  | letIn _ v b _ ihv ihb =>
    intro σ ρ
    refine equiv_trans (ihb (Term.upRen σ) (envExtend ρ (cEval M ρ (v.rename σ)))) (cEval_congr M b ?_)
    intro i
    cases i with
    | zero => exact ihv σ ρ
    | succ i => exact equiv_refl _

private theorem cEval_bind (M : CAtoms) (t : Term) :
    ∀ (σ : Nat → Term) (ρ : EnvVal),
      cEval M ρ (t.bind σ) ≈v cEval M (fun i => cEval M ρ (σ i)) t := by
  induction t with
  | sort _ => intro _ _; exact equiv_refl _
  | var _ => intro _ _; exact equiv_refl _
  | const _ _ _ => intro _ _; exact equiv_refl _
  | pi _ _ _ a b iha ihb =>
    intro σ ρ
    apply cPi_congr (cEval_familyExt M ρ _ _)
      (cEval_familyExt M (fun i => cEval M ρ (σ i)) b _) (iha σ ρ)
    intro x _
    refine equiv_trans (ihb (Term.upSub σ) (envExtend ρ x)) (cEval_congr M b ?_)
    intro i
    cases i with
    | zero => exact equiv_refl _
    | succ i =>
      change cEval M (envExtend ρ x) ((σ i).rename Nat.succ) ≈v cEval M ρ (σ i)
      exact equiv_trans (cEval_rename M (σ i) Nat.succ (envExtend ρ x))
        (cEval_congr M (σ i) (fun _ => equiv_refl _))
  | lam _ _ _ a b iha ihb =>
    intro σ ρ
    apply cLam_congr (cEval_extOn M ρ _ _)
      (cEval_extOn M (fun i => cEval M ρ (σ i)) b _) (iha σ ρ)
    intro x _
    refine equiv_trans (ihb (Term.upSub σ) (envExtend ρ x)) (cEval_congr M b ?_)
    intro i
    cases i with
    | zero => exact equiv_refl _
    | succ i =>
      change cEval M (envExtend ρ x) ((σ i).rename Nat.succ) ≈v cEval M ρ (σ i)
      exact equiv_trans (cEval_rename M (σ i) Nat.succ (envExtend ρ x))
        (cEval_congr M (σ i) (fun _ => equiv_refl _))
  | app f a ihf iha =>
    intro σ ρ; exact cApp_congr (ihf σ ρ) (iha σ ρ)
  | letIn _ v b _ ihv ihb =>
    intro σ ρ
    refine equiv_trans (ihb (Term.upSub σ) (envExtend ρ (cEval M ρ (v.bind σ)))) (cEval_congr M b ?_)
    intro i
    cases i with
    | zero => exact ihv σ ρ
    | succ i =>
      change cEval M (envExtend ρ _) ((σ i).rename Nat.succ) ≈v cEval M ρ (σ i)
      exact equiv_trans (cEval_rename M (σ i) Nat.succ (envExtend ρ _))
        (cEval_congr M (σ i) (fun _ => equiv_refl _))

private theorem cEval_substTop (M : CAtoms) (ρ : EnvVal) (b arg : Term) :
    cEval M ρ (b.substTop arg) ≈v cEval M (envExtend ρ (cEval M ρ arg)) b := by
  refine equiv_trans (cEval_bind M b (Term.replace 0 arg) ρ) (cEval_congr M b ?_)
  intro i
  cases i with
  | zero => exact equiv_refl _
  | succ i => exact equiv_refl _

private theorem cEval_shift (M : CAtoms) (ρ : EnvVal) (k : Nat) (t : Term) :
    cEval M ρ (t.shift k 0) ≈v cEval M (envDrop k ρ) t := by
  refine equiv_trans (cEval_rename M t (Term.shiftIndex k 0) ρ) (cEval_congr M t ?_)
  intro i
  exact equiv_refl _

noncomputable def cApps (f : AczelV.{w}) : List AczelV.{w} → AczelV.{w}
  | [] => f
  | a :: as => cApps (cApp f a) as

private theorem cEval_mkApps (M : CAtoms) (ρ : EnvVal) (f : Term) (args : List Term) :
    cEval M ρ (f.mkApps args) = cApps (cEval M ρ f) (args.map (cEval M ρ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih => exact ih (.app f a)

def CtxValid (M : CAtoms) (ctx : Ctx) (ρ : EnvVal) : Prop :=
  EnvHGood ρ ∧
  ∀ i entry, Ctx.lookup ctx i = some entry →
    ρ i ∈v cEval M (envDrop (i + 1) ρ) entry.ty ∧
    (∀ val, entry.val = some val → ρ i ≈v cEval M (envDrop (i + 1) ρ) val)

private theorem ctxValid_nil (M : CAtoms) : CtxValid M [] (fun _ => empty) :=
  ⟨fun _ => hGood_empty, fun _ _ h => by cases h⟩

private theorem ctxValid_extend (M : CAtoms) {ctx : Ctx} {ρ : EnvVal} {dom : Term}
    {de : TaintEffect} {oval : Option Term} {v : AczelV.{w}}
    (hctx : CtxValid M ctx ρ) (hv : v ∈v cEval M ρ dom) (hvg : HGood v)
    (hval : ∀ val, oval = some val → v ≈v cEval M ρ val) :
    CtxValid M (⟨dom, de, oval⟩ :: ctx) (envExtend ρ v) := by
  refine ⟨envExtend_hGood hctx.1 hvg, fun i entry hi => ?_⟩
  cases i with
  | zero =>
    cases Option.some.inj hi
    exact ⟨hv, hval⟩
  | succ i =>
    exact hctx.2 i entry hi

/- Application-spine typing invariant carried uniformly through mutual soundness. -/
def AppChainValid (M : CAtoms) (ρ : EnvVal) : Term → AczelV.{w} → Prop
  | .app f a, T =>
      cEval M ρ (.app f a) ∈v T ∧
      ∃ A' B', FamilyExt A' B' ∧ (∀ x, x ∈v A' → HGood (B' x)) ∧
        AppChainValid M ρ f (towerPi A' B') ∧
        AppChainValid M ρ a A' ∧
        B' (cEval M ρ a) ≈v T
  | e, T => cEval M ρ e ∈v T

private theorem appChainValid_mem {M : CAtoms} {ρ : EnvVal} {e : Term} {T : AczelV.{w}}
    (h : AppChainValid M ρ e T) : cEval M ρ e ∈v T := by
  cases e <;> first | exact h | exact h.1

private theorem appChainValid_congr {M : CAtoms} {ρ : EnvVal} {e : Term} {T₁ T₂ : AczelV.{w}}
    (hT : T₁ ≈v T₂) (h : AppChainValid M ρ e T₁) : AppChainValid M ρ e T₂ := by
  cases e with
  | app f a =>
    obtain ⟨hm, A', B', extB', hB', hf, ha, heq⟩ := h
    exact ⟨(mem_congr_right hT).mp hm, A', B', extB', hB', hf, ha, equiv_trans heq hT⟩
  | sort _ | var _ | const _ _ _ | pi _ _ _ _ _ | lam _ _ _ _ _ | letIn _ _ _ =>
    exact (mem_congr_right hT).mp h

def TyMotive (M : CAtoms) (ctx : Ctx) (e T : Term) : Prop :=
  ∀ ρ, CtxValid M ctx ρ → AppChainValid M ρ e (cEval M ρ T)

def EqMotive (M : CAtoms) (ctx : Ctx) (a b : Term) : Prop :=
  ∀ ρ, CtxValid M ctx ρ → cEval M ρ a ≈v cEval M ρ b

/- Data-elimination beta extraction from an application spine: when the result
type is not a proposition, the argument must inhabit the lambda's own domain and
`cApp` computes directly. -/
omit W in
private theorem cApp_cLam_data {D A' a : AczelV.{w}} {B' f : AczelV.{w} → AczelV.{w}}
    (extB' : FamilyExt A' B') (ef : ExtOn D f)
    (hlam : cLam D f ∈v towerPi A' B') (ha : a ∈v A') (hnp : ¬ B' a ∈v cPropUAt.{w}) :
    a ∈v D ∧ cApp (cLam D f) a ≈v f a ∧ f a ∈v B' a := by
  have hnotProp : ¬ (∀ x, x ∈v A' → B' x ∈v cPropUAt.{w}) := fun hall => hnp (hall a ha)
  unfold towerPi at hlam
  rw [if_neg hnotProp] at hlam
  have hns : ¬ (cLam D f ≈v starAt.{w}) := fun hs =>
    starFree_piSet (cPiSet_familyExt extB') ((mem_congr_left hs).mp hlam)
  have hmg : cLam D f = cMapGraph D f := by
    unfold cLam at hns ⊢
    by_cases hs : ∀ x, x ∈v D → f x ≈v starAt.{w}
    · rw [if_pos hs] at hns; exact (hns (equiv_refl _)).elim
    · rw [if_neg hs]
  rw [hmg] at hlam
  have ⟨hu, hmem⟩ := cReadGraph_mem_cPiSet extB' hlam ha
  obtain ⟨x, hx, hpair⟩ := (mem_cMapGraph_iff ef).mp hu.1
  have pe := pair_equiv_iff.mp hpair
  have hax : a ≈v x := singleton_equiv_iff.mp pe.1
  have haD : a ∈v D := (mem_congr_left hax).mpr hx
  have hrf : cReadGraph (cMapGraph D f) a ≈v f a :=
    equiv_trans (singleton_equiv_iff.mp pe.2) (ef x a hx haD (equiv_symm hax))
  have hca : cApp (cLam D f) a = cReadGraph (cMapGraph D f) a := by
    unfold cApp; rw [if_neg hns, hmg]
  exact ⟨haD, hca ▸ hrf, (mem_congr_left hrf).mp hmem⟩

omit W in
private theorem cPi_mem_cPropU_cod {A g a : AczelV.{w}} {B : AczelV.{w} → AczelV.{w}}
    (extB : FamilyExt A B) (hg : g ∈v towerPi A B) (hp : towerPi A B ∈v cPropUAt.{w}) (ha : a ∈v A) :
    B a ∈v cPropUAt.{w} := by
  by_cases hall : ∀ x, x ∈v A → B x ∈v cPropUAt.{w}
  · exact hall a ha
  · unfold towerPi at hg hp
    rw [if_neg hall] at hg hp
    exact (starFree_piSet (cPiSet_familyExt extB) (cPropAt_mem_iff_star hp hg).2).elim

/- Unrolling `AppChainValid` along an iterated application `f.mkApps args` when the
final result type is not in `cPropUAt.{w}` certifies every argument is data-applied. -/
private theorem appChain_step_not_prop {M : CAtoms} {ρ : EnvVal} {f a : Term} {T : AczelV.{w}}
    (h : AppChainValid M ρ (.app f a) T) (hnp : ¬ T ∈v cPropUAt.{w}) :
    ∃ A' B', FamilyExt A' B' ∧ (∀ x, x ∈v A' → HGood (B' x)) ∧
      AppChainValid M ρ f (towerPi A' B') ∧ AppChainValid M ρ a A' ∧
      B' (cEval M ρ a) ≈v T ∧ ¬ (towerPi A' B' ∈v cPropUAt.{w}) ∧ ¬ (B' (cEval M ρ a) ∈v cPropUAt.{w}) := by
  obtain ⟨_, A', B', extB', hB', hf, ha, hBa⟩ := h
  have hnpB : ¬ (B' (cEval M ρ a) ∈v cPropUAt.{w}) := fun hbp => hnp ((mem_congr_left hBa).mp hbp)
  have hnpPi : ¬ (towerPi A' B' ∈v cPropUAt.{w}) := fun hpp =>
    hnpB (cPi_mem_cPropU_cod extB' (appChainValid_mem hf) hpp (appChainValid_mem ha))
  exact ⟨A', B', extB', hB', hf, ha, hBa, hnpPi, hnpB⟩

/- Semantic model obligations for an environment at every source level. -/
structure CEnvModel (M : CAtoms) (env : Env) : Prop where
  constTyped :
    ∀ {cid decl ls es instTy},
      env.lookup cid = some decl →
      decl.declaredEff.validate decl.effParams = true →
      ls.length = decl.levelParams → es.length = decl.effParams →
      (∀ l, l ∈ ls → l.inScope 0 = true) →
      (∀ e, e ∈ es → EffectWF e) →
      decl.ty.instLevelsAndEffs ls es = some instTy →
      ∀ ρ, EnvHGood ρ → M.const cid (ls.map evalLevel) ∈v cEval M ρ instTy
  deltaSound :
    ∀ {cid decl val ls es result},
      env.lookup cid = some decl →
      decl.kind = .def_ val true →
      val.instLevelsAndEffs ls es = some result →
      ∀ ρ, EnvHGood ρ → M.const cid (ls.map evalLevel) ≈v cEval M ρ result
  iotaSound :
    ∀ {rd cd : Decl} {ri : RecInfo} {ci : CtorInfo}
      {ls cls : List Level} {es : List TaintEffect}
      {rfs : List RecFieldInfo}
      {params minors indices fields ihs : List Term} {motive minor T : Term}
      {ctx : Ctx} {ρ : EnvVal},
      env.lookup rd.id = some rd → rd.kind = .recursor ri →
      env.lookup cd.id = some cd → cd.kind = .ctor ci →
      cls = ls.take cd.levelParams →
      Term.mapOption (instantiateRecField cls es) ci.recFields = some rfs →
      ci.indId = ri.indId → lookupItem ri.ctorIds ci.ctorIdx = some cd.id →
      params.length = ri.numParams → ci.numParams = ri.numParams →
      minors.length = ri.numMinors → indices.length = ri.numIndices →
      fields.length = ci.fields.length → lookupItem minors ci.ctorIdx = some minor →
      Term.mapOption
        (mkRecIH ((Term.const rd.id ls es).mkApps (params ++ [motive] ++ minors)) params fields)
        rfs = some ihs →
      CtxValid M ctx ρ →
      AppChainValid M ρ
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)])) (cEval M ρ T) →
      AppChainValid M ρ (minor.mkApps (fields ++ ihs)) (cEval M ρ T) →
      cEval M ρ
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)])) ≈v
      cEval M ρ (minor.mkApps (fields ++ ihs))
private theorem case_sortEq {M : CAtoms} {ctx : Ctx} {l₁ l₂ : Level} (heq : levelEq l₁ l₂ = true) :
    EqMotive M ctx (.sort l₁) (.sort l₂) := by
  intro _ _
  have hval : evalLevel l₁ = evalLevel l₂ := (levelEq_iff l₁ l₂).mp heq (fun _ => 0)
  change cSort (evalLevel l₁) ≈v cSort (evalLevel l₂)
  rw [hval]
  exact equiv_refl _

private theorem case_constCong {M : CAtoms} {ctx : Ctx} {cid : ConstId} {ls ls' : List Level}
    {es : List TaintEffect} (hls : LevelsEq ls ls') :
    EqMotive M ctx (.const cid ls es) (.const cid ls' es) := by
  intro _ _
  change M.const cid (ls.map evalLevel) ≈v M.const cid (ls'.map evalLevel)
  rw [levelsEq_map_eval hls]
  exact equiv_refl _

private theorem case_pi {M : CAtoms} {ctx : Ctx} {dom cod : Term}
    {u₁ u₂ : Level} {de : TaintEffect}
    (ihDom : TyMotive M ctx dom (.sort u₁))
    (ihCod : TyMotive M (⟨dom, de, none⟩ :: ctx) cod (.sort u₂))
    {r : RoleSlot} {le : TaintEffect} :
    TyMotive M ctx (.pi r de le dom cod) (.sort (.imax u₁ u₂)) := by
  intro ρ hctx
  have hA : cEval M ρ dom ∈v cSort (evalLevel u₁) := appChainValid_mem (ihDom ρ hctx)
  have hAg : HGood (cEval M ρ dom) := (cSort_mem_isHGoodType hA).1
  have hB : ∀ x, x ∈v cEval M ρ dom → cEval M (envExtend ρ x) cod ∈v cSort (evalLevel u₂) :=
    fun x hx => appChainValid_mem (ihCod (envExtend ρ x)
      (ctxValid_extend M hctx hx (hGood_mem hAg hx) (fun _ h => nomatch h)))
  change towerPi (cEval M ρ dom) (fun x => cEval M (envExtend ρ x) cod) ∈v
    cSort (evalLevel (.imax u₁ u₂))
  rw [show evalLevel (.imax u₁ u₂) = imaxNat (evalLevel u₁) (evalLevel u₂) from
    imaxNat_eval (fun _ => 0) u₁ u₂]
  exact (sort_eq _).symm ▸ W.world.pi_formation (sort_eq _ ▸ hA) (cEval_familyExt M ρ cod _) (fun x hx => sort_eq _ ▸ hB x hx)

private theorem case_lam {M : CAtoms} {ctx : Ctx} {dom body cod : Term}
    {u : Level} {r : RoleSlot} {de ce : TaintEffect}
    (ihDom : TyMotive M ctx dom (.sort u))
    (ihBody : TyMotive M (⟨dom, de, none⟩ :: ctx) body cod) :
    TyMotive M ctx (.lam r de ce dom body) (.pi r de ce dom cod) := by
  intro ρ hctx
  have hA : cEval M ρ dom ∈v cSort (evalLevel u) := appChainValid_mem (ihDom ρ hctx)
  have hAg : HGood (cEval M ρ dom) := (cSort_mem_isHGoodType hA).1
  exact cLam_mem_cPi (cEval_familyExt M ρ cod _)
    (fun x hx => cEval_hGood M cod (envExtend_hGood hctx.1 (hGood_mem hAg hx)))
    (cEval_extOn M ρ body _)
    (fun x hx => appChainValid_mem (ihBody (envExtend ρ x)
      (ctxValid_extend M hctx hx (hGood_mem hAg hx) (fun _ h => nomatch h))))

private theorem case_app {M : CAtoms} {ctx : Ctx} {fn arg dom cod : Term}
    {r : RoleSlot} {de le : TaintEffect}
    (ihFn : TyMotive M ctx fn (.pi r de le dom cod))
    (ihArg : TyMotive M ctx arg dom) :
    TyMotive M ctx (.app fn arg) (cod.substTop arg) := by
  intro ρ hctx
  have hfn' := ihFn ρ hctx
  have harg' := ihArg ρ hctx
  have hAg : HGood (cEval M ρ dom) := cEval_hGood M dom hctx.1
  have hmem := cApp_mem (cEval_familyExt M ρ cod _) (appChainValid_mem hfn')
    (appChainValid_mem harg')
  have hsub := equiv_symm (cEval_substTop M ρ cod arg)
  exact ⟨(mem_congr_right hsub).mp hmem, cEval M ρ dom, fun x => cEval M (envExtend ρ x) cod,
    cEval_familyExt M ρ cod _,
    fun x hx => cEval_hGood M cod (envExtend_hGood hctx.1 (hGood_mem hAg hx)),
    hfn', harg', hsub⟩

private theorem case_letIn {M : CAtoms} {ctx : Ctx} {dom val body cod : Term} {preEff : TaintEffect}
    (ihVal : TyMotive M ctx val dom)
    (ihBody : TyMotive M (⟨dom, preEff, some val⟩ :: ctx) body cod) :
    TyMotive M ctx (.letIn dom val body) (cod.substTop val) := by
  intro ρ hctx
  have hv := appChainValid_mem (ihVal ρ hctx)
  have hvg : HGood (cEval M ρ val) := cEval_hGood M val hctx.1
  have hb := ihBody (envExtend ρ (cEval M ρ val))
    (ctxValid_extend M hctx hv hvg (fun _ h => by cases Option.some.inj h; exact equiv_refl _))
  change cEval M (envExtend ρ (cEval M ρ val)) body ∈v cEval M ρ (cod.substTop val)
  exact (mem_congr_right (equiv_symm (cEval_substTop M ρ cod val))).mp (appChainValid_mem hb)

private theorem case_piCong {M : CAtoms} {ctx : Ctx} {a a' b b' : Term} {r : RoleSlot} {de le : TaintEffect}
    (ihDom : EqMotive M ctx a a')
    (ihCod : EqMotive M (⟨a, de, none⟩ :: ctx) b b') :
    EqMotive M ctx (.pi r de le a b) (.pi r de le a' b') := by
  intro ρ hctx
  have hA := ihDom ρ hctx
  have hAg : HGood (cEval M ρ a) := cEval_hGood M a hctx.1
  exact cPi_congr (cEval_familyExt M ρ b _) (cEval_familyExt M ρ b' _) hA
    (fun x hx => ihCod (envExtend ρ x)
      (ctxValid_extend M hctx hx (hGood_mem hAg hx) (fun _ h => nomatch h)))

private theorem case_lamCong {M : CAtoms} {ctx : Ctx} {a a' b b' : Term} {r : RoleSlot} {de ce : TaintEffect}
    (ihDom : EqMotive M ctx a a')
    (ihBody : EqMotive M (⟨a, de, none⟩ :: ctx) b b') :
    EqMotive M ctx (.lam r de ce a b) (.lam r de ce a' b') := by
  intro ρ hctx
  have hA := ihDom ρ hctx
  have hAg : HGood (cEval M ρ a) := cEval_hGood M a hctx.1
  exact cLam_congr (cEval_extOn M ρ b _) (cEval_extOn M ρ b' _) hA
    (fun x hx => ihBody (envExtend ρ x)
      (ctxValid_extend M hctx hx (hGood_mem hAg hx) (fun _ h => nomatch h)))

private theorem case_beta {M : CAtoms} {ctx : Ctx} {dom body arg T : Term} {r : RoleSlot} {de ce : TaintEffect}
    (ihLhs : TyMotive M ctx (.app (.lam r de ce dom body) arg) T)
    (ihRhs : TyMotive M ctx (body.substTop arg) T) :
    EqMotive M ctx (.app (.lam r de ce dom body) arg) (body.substTop arg) := by
  intro ρ hctx
  obtain ⟨_, A', B', extB', _, hfn, harg, hBa⟩ := ihLhs ρ hctx
  have hrhs' : cEval M (envExtend ρ (cEval M ρ arg)) body ∈v B' (cEval M ρ arg) :=
    (mem_congr_right (equiv_symm hBa)).mp
      ((mem_congr_left (cEval_substTop M ρ body arg)).mp (appChainValid_mem (ihRhs ρ hctx)))
  exact equiv_trans
    (cApp_cLam_beta extB' (cEval_extOn M ρ body _) (appChainValid_mem hfn)
      (appChainValid_mem harg) hrhs')
    (equiv_symm (cEval_substTop M ρ body arg))

private theorem case_eta {M : CAtoms} {ctx : Ctx} {f dom cod : Term} {r : RoleSlot} {de le : TaintEffect}
    (ihF : TyMotive M ctx f (.pi r de le dom cod)) :
    EqMotive M ctx f (.lam r de le dom (.app (f.shift 1 0) (.var 0))) := by
  intro ρ hctx
  have hAg : HGood (cEval M ρ dom) := cEval_hGood M dom hctx.1
  have hfn := appChainValid_mem (ihF ρ hctx)
  have heta := cEta_equiv (cEval_familyExt M ρ cod _)
    (fun x hx => cEval_hGood M cod (envExtend_hGood hctx.1 (hGood_mem hAg hx))) hfn
  refine equiv_trans heta (cLam_congr (fun _ _ _ _ h => cApp_congr (equiv_refl _) h)
    (cEval_extOn M ρ _ _) (equiv_refl _) (fun x _ => ?_))
  exact cApp_congr (equiv_symm (cEval_shift M (envExtend ρ x) 1 f)) (equiv_refl x)

private theorem case_proofIrrel {M : CAtoms} {ctx : Ctx} {P t₁ t₂ : Term}
    (ihP : TyMotive M ctx P (.sort .zero))
    (ih1 : TyMotive M ctx t₁ P) (ih2 : TyMotive M ctx t₂ P) :
    EqMotive M ctx t₁ t₂ := by
  intro ρ hctx
  have hP' : cEval M ρ P ∈v cPropUAt.{w} := appChainValid_mem (ihP ρ hctx)
  have ht1 := (cPropAt_mem_iff_star hP' (appChainValid_mem (ih1 ρ hctx))).1
  have ht2 := (cPropAt_mem_iff_star hP' (appChainValid_mem (ih2 ρ hctx))).1
  exact equiv_trans ht1 (equiv_symm ht2)
theorem sound {M : CAtoms} {env : Env} (model : CEnvModel M env) {n ctx e T eff}
  (h : HasTypeLe n env ctx e T eff) : TyMotive M ctx e T := by
  exact HasTypeLe.rec
    (motive_1 := fun ctx e T _ _ => TyMotive M ctx e T)
    (motive_2 := fun ctx a b _ _ _ => EqMotive M ctx a b)
    (fun _ _ _ _ => cSort_mem_succ _)
    (fun hlook _ _ _ ρ hctx =>
      (mem_congr_right (equiv_symm (cEval_shift M ρ _ _))).mp (hctx.2 _ _ hlook).1)
    (fun hlook hval hll hel hls hes hinst _ _ _ ρ hctx =>
      model.constTyped hlook hval hll hel hls
        hes hinst ρ hctx.1)
    (fun _ _ _ _ _ _ ihDom ihCod => case_pi ihDom ihCod)
    (fun _ _ _ _ _ _ _ _ _ ihDom ihBody => case_lam ihDom ihBody)
    (fun _ _ _ _ _ ihFn ihArg => case_app ihFn ihArg)
    (fun _ _ _ _ _ _ _ ihVal ihBody => case_letIn ihVal ihBody)
    (fun _ _ _ _ _ _ ihE ihEq _ ρ hctx => appChainValid_congr (ihEq ρ hctx) (ihE ρ hctx))
    (fun _ _ _ _ _ => equiv_refl _)
    (fun _ _ ih ρ hctx => equiv_symm (ih ρ hctx))
    (fun _ _ _ _ ih1 ih2 ρ hctx => equiv_trans (ih1 ρ hctx) (ih2 ρ hctx))
    (fun _ heq _ => case_sortEq heq)
    (fun _ _ _ _ _ _ ihDom ihCod _ _ => case_piCong ihDom ihCod)
    (fun _ _ _ _ _ _ ihDom ihBody _ _ => case_lamCong ihDom ihBody)
    (fun _ _ _ _ _ _ ihF ihA _ _ ρ hctx => cApp_congr (ihF ρ hctx) (ihA ρ hctx))
    (fun hls _ _ _ _ _ _ => case_constCong hls)
    (fun _ _ _ _ ihLhs ihRhs => case_beta ihLhs ihRhs)
    (fun _ _ _ _ _ _ ρ _ => equiv_symm (cEval_substTop M ρ _ _))
    (fun hlook hval _ _ _ _ _ _ ρ hctx =>
      equiv_trans ((hctx.2 _ _ hlook).2 _ hval) (equiv_symm (cEval_shift M ρ _ _)))
    (fun hlook hkind hinst _ _ _ _ _ _ ρ hctx =>
      model.deltaSound hlook hkind hinst
        ρ hctx.1)
    (fun hrd krd hcd kcd hcls hrfs hind hci hnp hncp hnm hni hnf hmin hihs _ _ _ _ _ _ _ _ ihLhs ihRhs ρ hctx =>
      model.iotaSound hrd krd hcd kcd hcls hrfs hind hci hnp hncp hnm hni hnf hmin hihs
        hctx (ihLhs ρ hctx) (ihRhs ρ hctx))
    (fun _ _ _ _ ihF _ => case_eta ihF)
    (fun _ _ _ _ _ ihP ih1 ih2 => case_proofIrrel ihP ih1 ih2)
    h

noncomputable def cNatRecFun (mz ms : AczelV.{w}) : Nat → AczelV.{w}
  | 0 => mz
  | n + 1 => cApp (cApp ms (cNatVal n)) (cNatRecFun mz ms n)

open Classical in
noncomputable def cNatRecAt (mz ms x : AczelV.{w}) : AczelV.{w} :=
  if h : ∃ n, x ≈v cNatVal n then cNatRecFun mz ms (choose h) else empty

omit W in
private theorem cNatRecAt_eq (mz ms : AczelV.{w}) {x : AczelV.{w}} {n : Nat} (hx : x ≈v cNatVal n) :
    cNatRecAt mz ms x = cNatRecFun mz ms n := by
  have hex : ∃ k, x ≈v cNatVal k := ⟨n, hx⟩
  rw [cNatRecAt, dif_pos hex, cNatVal_injective _ n (equiv_trans (equiv_symm (Classical.choose_spec hex)) hx)]

abbrev cMotive (D : AczelV.{w}) (level : Nat) := towerPi D (fun _ => cSort level)
abbrev cNatStep (motive : AczelV.{w}) := towerPi cNatAt.{w} (fun x =>
  towerPi (cApp motive x) (fun _ => cApp motive (singleton x)))
open Classical in
noncomputable def stdConst : ConstId → List Nat → AczelV.{w}
  | 0, _ => empty
  | 1, _ => starAt.{w}
  | 2, _ => v1At.{w}
  | 3, _ => v0At.{w}
  | 4, levels => cLam (cMotive v1At.{w} (levels.headD 0)) (fun motive => cLam (cApp motive v0At.{w})
      (fun minor => cLam v1At.{w} (fun _ => minor)))
  | 5, _ => cBoolAt.{w}
  | 6, _ => v0At.{w}
  | 7, _ => v1At.{w}
  | 8, levels => cLam (cMotive cBoolAt.{w} (levels.headD 0)) (fun motive => cLam (cApp motive v0At.{w})
      (fun mf => cLam (cApp motive v1At.{w}) (fun mt => cLam cBoolAt.{w} (fun b => if b ≈v v0At.{w} then mf else mt))))
  | 9, _ => cNatAt.{w}
  | 10, _ => cNatVal 0
  | 11, _ => cLam cNatAt.{w} singleton
  | 12, levels => cLam (cMotive cNatAt.{w} (levels.headD 0)) (fun motive => cLam (cApp motive v0At.{w})
      (fun mz => cLam (cNatStep motive) (fun ms => cLam cNatAt.{w} (cNatRecAt mz ms))))
  | 13, _ => cLam cPropUAt.{w} (fun P => cLam cPropUAt.{w} (fun Q => cPropAt.{w} (starAt.{w} ∈v P ∨ starAt.{w} ∈v Q)))
  | 14, _ | 15, _ | 16, _ => starAt.{w}
  | _, _ => empty

omit W in
private theorem cPi_rel {A A' : AczelV.{w}} {B B' : AczelV.{w} → AczelV.{w}} (hA : A ≈v A')
    (hB : ∀ x y, x ≈v y → B x ≈v B' y) : towerPi A B ≈v towerPi A' B' :=
  cPi_congr (fun x y _ _ h => equiv_trans (hB x y h) (equiv_symm (hB y y (equiv_refl y))))
    (fun x y _ _ h => equiv_trans (equiv_symm (hB x x (equiv_refl x))) (hB x y h)) hA
    (fun x _ => hB x x (equiv_refl x))

omit W in
private theorem cLam_rel {A A' : AczelV.{w}} {B B' : AczelV.{w} → AczelV.{w}} (hA : A ≈v A')
    (hB : ∀ x y, x ≈v y → B x ≈v B' y) : cLam A B ≈v cLam A' B' :=
  cLam_congr (fun x y _ _ h => equiv_trans (hB x y h) (equiv_symm (hB y y (equiv_refl y))))
    (fun x y _ _ h => equiv_trans (equiv_symm (hB x x (equiv_refl x))) (hB x y h)) hA
    (fun x _ => hB x x (equiv_refl x))

omit W in
private theorem cNatRecAt_hGood {mz ms x : AczelV.{w}} (hz : HGood mz) (hs : HGood ms) :
    HGood (cNatRecAt mz ms x) := by
  unfold cNatRecAt
  split
  · generalize Classical.choose _ = n
    cases n with
    | zero => exact hz
    | succ _ => exact cApp_hGood (cApp_hGood hs)
  · exact hGood_empty

local macro "towerSemCong" : tactic => `(tactic| repeat' first
  | assumption | exact equiv_refl _ | apply cApp_congr | (apply cPi_rel; rotate_left; intro _ _ _)
  | (apply cLam_rel; rotate_left; intro _ _ _) | apply singleton_equiv_iff.mpr
  | apply cPropAt_equiv_iff.mpr)

omit W in
private theorem lam_good {D : AczelV.{w}} {f : AczelV.{w} → AczelV.{w}} (hd : HGood D)
    (hf : ∀ x, HGood x → HGood (f x)) : HGood (cLam D f) :=
  cLam_hGood hd (fun x hx => hf x (hGood_mem hd hx))

omit W in
private theorem pi_good {D : AczelV.{w}} {f : AczelV.{w} → AczelV.{w}} (hd : HGood D)
    (he : ∀ x y, x ≈v y → f x ≈v f y) (hf : ∀ x, HGood x → HGood (f x)) : HGood (towerPi D f) :=
  cPi_hGood hd (fun x y _ _ => he x y) (fun x hx => hf x (hGood_mem hd hx))

local macro "towerSemGood" : tactic => `(tactic| repeat' first
  | assumption | exact hGood_empty | exact hGood_starAt | exact hGood_v1At
  | exact cNat_hGood | exact cBool_hGood | exact hGood_cPropUAt | exact hGood_cPropAt _
  | exact (isHGoodType_cSort _).1 | apply cNatRecAt_hGood
  | apply cApp_hGood | apply hGood_singleton
  | (apply lam_good; rotate_left; intro _ _)
  | (apply pi_good; case he => intro _ _ _; towerSemCong; done)
  | intro _ _
  | (split <;> assumption))

set_option maxRecDepth 2048 in
private theorem stdConst_hGood (cid : ConstId) (ns : List Nat) : HGood (stdConst cid ns) := by
  unfold stdConst
  split <;> towerSemGood

def stdAtoms : CAtoms := ⟨stdConst, stdConst_hGood⟩

omit W in
private theorem star_pi {D : AczelV.{w}} {B : AczelV.{w} → AczelV.{w}} (hp : ∀ x, x ∈v D → B x ∈v cPropUAt.{w})
    (hs : ∀ x, x ∈v D → starAt.{w} ∈v B x) : starAt.{w} ∈v towerPi D B := by
  rw [towerPi, if_pos hp]
  exact mem_cPropAt_iff.mpr ⟨equiv_refl _, hs⟩

omit W in
private theorem pi_prop {D : AczelV.{w}} {B : AczelV.{w} → AczelV.{w}} (hp : ∀ x, x ∈v D → B x ∈v cPropUAt.{w}) :
    towerPi D B ∈v cPropUAt.{w} := by rw [towerPi, if_pos hp]; exact cPropAt_mem_cPropUAt _

omit W in
private theorem lam_typed {D : AczelV.{w}} {B f : AczelV.{w} → AczelV.{w}} (hd : HGood D)
    (eb : FamilyExt D B) (ef : ExtOn D f) (hb : ∀ x, HGood x → HGood (B x))
    (hf : ∀ x, x ∈v D → HGood x → f x ∈v B x) : cLam D f ∈v towerPi D B :=
  cLam_mem_cPi eb (fun x hx => hb x (hGood_mem hd hx)) ef (fun x hx => hf x hx (hGood_mem hd hx))

private theorem succ_read {x : AczelV.{w}} (hx : x ∈v cNatAt.{w}) : cApp (stdConst 11 []) x ≈v singleton x :=
  cApp_cLam_direct (fun _ _ _ _ he => singleton_equiv_iff.mpr he) hx

open Classical in
omit W in
private theorem boolBranch_congr {b b' f f' t t' : AczelV.{w}}
    (hb : b ≈v b') (hf : f ≈v f') (ht : t ≈v t') :
    (if b ≈v v0At.{w} then f else t) ≈v (if b' ≈v v0At.{w} then f' else t') := by
  classical
  by_cases he : b ≈v v0At.{w}
  · rw [if_pos he, if_pos (equiv_trans (equiv_symm hb) he)]; exact hf
  · rw [if_neg he, if_neg (fun h => he (equiv_trans hb h))]; exact ht

omit W in
private theorem natRec_congr {mz mz' ms ms' : AczelV.{w}} (hz : mz ≈v mz') (hs : ms ≈v ms') :
    ∀ n, cNatRecFun mz ms n ≈v cNatRecFun mz' ms' n
  | 0 => hz
  | n + 1 => cApp_congr (cApp_congr hs (equiv_refl _)) (natRec_congr hz hs n)

omit W in
private theorem natRecAt_congr {mz mz' ms ms' x x' : AczelV.{w}} (hz : mz ≈v mz') (hs : ms ≈v ms')
    (hx : x ≈v x') : cNatRecAt mz ms x ≈v cNatRecAt mz' ms' x' := by
  by_cases hn : ∃ n, x ≈v cNatVal n
  · obtain ⟨n, hn⟩ := hn
    rw [cNatRecAt_eq _ _ hn, cNatRecAt_eq _ _ (equiv_trans (equiv_symm hx) hn)]
    exact natRec_congr hz hs n
  · rw [cNatRecAt, dif_neg hn, cNatRecAt, dif_neg (fun ⟨n, he⟩ => hn ⟨n, equiv_trans hx he⟩)]
    exact equiv_refl _

omit W in
private theorem natRecAt_typed {m mz ms x : AczelV.{w}} (hz : mz ∈v cApp m v0At.{w}) (hs : ms ∈v cNatStep m)
    (hx : x ∈v cNatAt.{w}) : cNatRecAt mz ms x ∈v cApp m x := by
  obtain ⟨n, hn⟩ := mem_cNat_iff.mp hx
  rw [cNatRecAt_eq _ _ hn]
  apply (mem_congr_right (cApp_congr (equiv_refl m) hn)).mpr
  clear hn hx x
  induction n with
  | zero => exact hz
  | succ k ih =>
    have step := cApp_mem (B := fun x => towerPi (cApp m x) (fun _ => cApp m (singleton x)))
      (by intro _ _ _ _ _; towerSemCong) hs (mem_cNat_iff.mpr ⟨k, equiv_refl _⟩)
    exact cApp_mem (B := fun _ => cApp m (singleton (cNatVal k))) (fun _ _ _ _ _ => equiv_refl _) step ih

def StdInstance (cid : Nat) (levels : List Level) : Prop :=
  ∃ decl ty, VerifiedEnv.standard.lookup cid = some decl ∧
    decl.ty.instLevelsAndEffs levels [] = some ty ∧
    ∀ ρ, stdConst cid (levels.map evalLevel) ∈v cEval stdAtoms ρ ty

open Classical in
omit W in
private theorem boolBranch_typed {b mf mt m : AczelV.{w}} (hb : b ∈v cBoolAt.{w})
    (hf : mf ∈v cApp m v0At.{w}) (ht : mt ∈v cApp m v1At.{w}) :
    (if b ≈v v0At.{w} then mf else mt) ∈v cApp m b := by
  by_cases he : b ≈v v0At.{w}
  · rw [if_pos he]; exact (mem_congr_right (cApp_congr (equiv_refl m) he)).mpr hf
  · rw [if_neg he]
    exact (mem_congr_right (cApp_congr (equiv_refl m) ((mem_upair_iff.mp hb).resolve_left he))).mpr ht

omit W in
private theorem sem_mem_congr {x X y Y : AczelV.{w}} (hx : x ≈v y) (hX : X ≈v Y) :
    (x ∈v X) ↔ (y ∈v Y) := (mem_congr_left hx).trans (mem_congr_right hX)

local macro "towerStdCong" : tactic => `(tactic| repeat' first
  | assumption | exact equiv_refl _ | exact Iff.rfl | apply cApp_congr
  | (apply cPi_rel; rotate_left; intro _ _ _) | (apply cLam_rel; rotate_left; intro _ _ _)
  | apply singleton_equiv_iff.mpr | apply boolBranch_congr | apply natRecAt_congr
  | apply cPropAt_equiv_iff.mpr | apply or_congr | apply sem_mem_congr)

local macro "towerStdLam" : tactic => `(tactic| (
  apply lam_typed
  case hd => towerSemGood; done
  case eb => intro _ _ _ _ _; towerStdCong; done
  case ef => intro _ _ _ _ _; towerStdCong; done
  case hb => intro _ _; towerSemGood; done
  intro))

local macro "towerInstanceStart" : tactic => `(tactic| (refine ⟨_, _, rfl, rfl, ?_⟩; intro ρ))

private theorem empty_instances (l : Level) : StdInstance 0 [] ∧ StdInstance 1 [l] := by
  constructor
  · towerInstanceStart; exact mem_cPropUAt_iff.mpr (.inl (equiv_refl _))
  · towerInstanceStart
    change starAt.{w} ∈v towerPi (cMotive empty (evalLevel l)) (fun m => towerPi empty (fun x => cApp m x))
    exact star_pi (fun _ _ => pi_prop (fun _ h => (not_mem_empty _ h).elim))
      (fun _ _ => star_pi (fun _ h => (not_mem_empty _ h).elim) (fun _ h => (not_mem_empty _ h).elim))

private theorem unit_instances (l : Level) : StdInstance 2 [] ∧ StdInstance 3 [] ∧ StdInstance 4 [l] := by
  refine ⟨?_, ?_, ?_⟩
  · towerInstanceStart; exact W.world.smallUnit
  · towerInstanceStart; exact mem_singleton_iff.mpr (equiv_refl _)
  · towerInstanceStart
    change cLam _ _ ∈v towerPi (cMotive v1At.{w} (evalLevel l)) (fun m => towerPi (cApp m v0At.{w})
      (fun _ => towerPi v1At.{w} (fun x => cApp m x)))
    towerStdLam; intro _ _; towerStdLam; intro hm _; towerStdLam; intro hx _
    exact (mem_congr_right (cApp_congr (equiv_refl _) (mem_singleton_iff.mp hx))).mpr hm

private theorem bool_instances (l : Level) : StdInstance 5 [] ∧ StdInstance 6 [] ∧ StdInstance 7 [] ∧
    StdInstance 8 [l] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · towerInstanceStart; exact W.world.smallBool
  · towerInstanceStart; exact mem_upair_iff.mpr (.inl (equiv_refl _))
  · towerInstanceStart; exact mem_upair_iff.mpr (.inr (equiv_refl _))
  · towerInstanceStart
    change cLam _ _ ∈v towerPi (cMotive cBoolAt.{w} (evalLevel l)) (fun m => towerPi (cApp m v0At.{w})
      (fun _ => towerPi (cApp m v1At.{w}) (fun _ => towerPi cBoolAt.{w} (fun x => cApp m x))))
    towerStdLam; intro _ _; towerStdLam; intro hf _; towerStdLam; intro ht _; towerStdLam; intro hx _
    exact boolBranch_typed hx hf ht

private abbrev natStepRaw (m : AczelV.{w}) := towerPi cNatAt.{w} (fun x => towerPi (cApp m x)
  (fun _ => cApp m (cApp (stdConst 11 []) x)))

private theorem natStep_eq {m m' : AczelV.{w}} (hm : m ≈v m') : cNatStep m ≈v natStepRaw m' := by
  apply cPi_congr (A := cNatAt.{w}) (A' := cNatAt.{w}) (by intro _ _ _ _ _; towerStdCong)
    (by intro _ _ _ _ _; towerStdCong) (equiv_refl cNatAt.{w})
  intro x hx
  exact cPi_rel (cApp_congr hm (equiv_refl x)) (fun _ _ _ => cApp_congr hm (equiv_symm (succ_read hx)))

private theorem nat_instances (l : Level) : StdInstance 9 [] ∧ StdInstance 10 [] ∧ StdInstance 11 [] ∧
    StdInstance 12 [l] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · towerInstanceStart; exact W.world.smallNat
  · towerInstanceStart; exact mem_cNat_iff.mpr ⟨0, equiv_refl _⟩
  · towerInstanceStart
    change cLam cNatAt.{w} singleton ∈v towerPi cNatAt.{w} (fun _ => cNatAt.{w})
    towerStdLam; intro hx _
    obtain ⟨k, he⟩ := mem_cNat_iff.mp hx
    exact mem_cNat_iff.mpr ⟨k+1, singleton_equiv_iff.mpr he⟩
  · towerInstanceStart
    let recTy := fun (step : AczelV.{w} → AczelV.{w}) => towerPi (cMotive cNatAt.{w} (evalLevel l)) (fun m => towerPi (cApp m v0At.{w})
      (fun _ => towerPi (step m) (fun _ => towerPi cNatAt.{w} (fun x => cApp m x))))
    change stdConst 12 [evalLevel l] ∈v recTy natStepRaw
    have eqTy : recTy cNatStep ≈v recTy natStepRaw := by
      apply cPi_rel (equiv_refl _); intro m m' hm
      apply cPi_rel (cApp_congr hm (equiv_refl _)); intro _ _ _
      apply cPi_rel (natStep_eq hm); intro _ _ _; towerStdCong
    apply (mem_congr_right eqTy).mp
    change cLam _ _ ∈v towerPi _ _
    towerStdLam; intro _ _; towerStdLam; intro hz _; towerStdLam; intro hs _; towerStdLam; intro hx _
    exact natRecAt_typed hz hs hx

private def TrueProp (D : AczelV.{w}) := D ∈v cPropUAt.{w} ∧ starAt.{w} ∈v D

omit W in
private theorem true_pi {D : AczelV.{w}} {B : AczelV.{w} → AczelV.{w}} (h : ∀ x, x ∈v D → TrueProp (B x)) :
    TrueProp (towerPi D B) := ⟨pi_prop (fun x hx => (h x hx).1),
      star_pi (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)⟩

omit W in
private theorem cApp_star (a : AczelV.{w}) : cApp starAt.{w} a = starAt.{w} := by rw [cApp, if_pos (equiv_refl _)]

private abbrev orRaw (p q : AczelV.{w}) := cApp (cApp (stdConst 13 []) p) q

private theorem or_read {p q : AczelV.{w}} (hp : p ∈v cPropUAt.{w}) (hq : q ∈v cPropUAt.{w}) :
    orRaw p q ≈v cPropAt.{w} (starAt.{w} ∈v p ∨ starAt.{w} ∈v q) := by
  have first := cApp_cLam_direct (f := fun P => cLam cPropUAt.{w} (fun Q => cPropAt.{w} (starAt.{w} ∈v P ∨ starAt.{w} ∈v Q)))
    (by intro _ _ _ _ _; towerStdCong) hp
  exact equiv_trans (cApp_congr first (equiv_refl q))
    (cApp_cLam_direct (by intro _ _ _ _ _; towerStdCong) hq)

private theorem true_or {p q : AczelV.{w}} (hp : p ∈v cPropUAt.{w}) (hq : q ∈v cPropUAt.{w})
    (h : starAt.{w} ∈v p ∨ starAt.{w} ∈v q) : TrueProp (orRaw p q) := by
  have he := or_read hp hq
  exact ⟨(mem_congr_left he).mpr (cPropAt_mem_cPropUAt _),
    (mem_congr_right he).mpr (mem_cPropAt_iff.mpr ⟨equiv_refl _, h⟩)⟩

private theorem or_instances : StdInstance 13 [] ∧ StdInstance 14 [] ∧ StdInstance 15 [] ∧
    StdInstance 16 [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · towerInstanceStart
    change cLam _ _ ∈v towerPi cPropUAt.{w} (fun _ => towerPi cPropUAt.{w} (fun _ => cPropUAt.{w}))
    towerStdLam; intro _ _; towerStdLam; intro _ _; exact cPropAt_mem_cPropUAt _
  · towerInstanceStart
    change starAt.{w} ∈v towerPi cPropUAt.{w} (fun p => towerPi cPropUAt.{w} (fun q => towerPi p (fun _ => orRaw p q)))
    exact (true_pi (fun _ hp => true_pi (fun _ hq => true_pi (fun _ hw =>
      true_or hp hq (.inl (cPropAt_mem_iff_star hp hw).2))))).2
  · towerInstanceStart
    change starAt.{w} ∈v towerPi cPropUAt.{w} (fun p => towerPi cPropUAt.{w} (fun q => towerPi q (fun _ => orRaw p q)))
    exact (true_pi (fun _ hp => true_pi (fun _ hq => true_pi (fun _ hw =>
      true_or hp hq (.inr (cPropAt_mem_iff_star hq hw).2))))).2
  · towerInstanceStart
    change starAt.{w} ∈v towerPi cPropUAt.{w} (fun p => towerPi cPropUAt.{w} (fun q => towerPi (cMotive (orRaw p q) 0)
      (fun m => towerPi (towerPi p (fun z => cApp m (cApp (cApp (cApp starAt.{w} p) q) z)))
        (fun _ => towerPi (towerPi q (fun z => cApp m (cApp (cApp (cApp starAt.{w} p) q) z)))
          (fun _ => towerPi (orRaw p q) (fun x => cApp m x))))))
    simp only [cApp_star]
    apply And.right (a := _ ∈v cPropUAt.{w})
    change TrueProp _
    apply true_pi; intro p hp; apply true_pi; intro q hq; apply true_pi; intro m hm
    apply true_pi; intro left hl; apply true_pi; intro right hr; apply true_pi; intro x hx
    have propM := cApp_mem (B := fun _ => cPropUAt.{w}) (fun _ _ _ _ _ => equiv_refl _) hm hx
    obtain ⟨he, truth⟩ := mem_cPropAt_iff.mp ((mem_congr_right (or_read hp hq)).mp hx)
    refine ⟨propM, (mem_congr_right (cApp_congr (equiv_refl m) he)).mpr ?_⟩
    have propS := (mem_congr_left (cApp_congr (equiv_refl m) he)).mp propM
    cases truth with
    | inl h => exact (cPropAt_mem_iff_star propS (cApp_mem (B := fun _ => cApp m starAt.{w})
        (fun _ _ _ _ _ => equiv_refl _) hl h)).2
    | inr h => exact (cPropAt_mem_iff_star propS (cApp_mem (B := fun _ => cApp m starAt.{w})
        (fun _ _ _ _ _ => equiv_refl _) hr h)).2

/-! Computation in the tower interpretation -/

private def Spine {M : CAtoms} (ρ : EnvVal) (t : Term) :=
  ∃ T, AppChainValid M ρ t T ∧ ¬ T ∈v cPropUAt.{w}

private theorem Spine.fn {M ρ f a} (h : Spine (M := M) ρ (.app f a)) : Spine (M := M) ρ f := by
  obtain ⟨_, hs, hp⟩ := h
  obtain ⟨D, B, _, _, hf, _, _, hn, _⟩ := appChain_step_not_prop hs hp
  exact ⟨towerPi D B, hf, hn⟩

private theorem Spine.beta {M ρ f a D body} (h : Spine (M := M) ρ (.app f a))
    (he : cEval M ρ f ≈v cLam D body) (extBody : ExtOn D body) :
    cEval M ρ a ∈v D ∧ cEval M ρ (.app f a) ≈v body (cEval M ρ a) := by
  obtain ⟨_, hs, hp⟩ := h
  obtain ⟨_, _, extB, _, hf, ha, _, _, hnp⟩ := appChain_step_not_prop hs hp
  have red := cApp_cLam_data extB extBody ((mem_congr_left he).mp (appChainValid_mem hf))
    (appChainValid_mem ha) hnp
  exact ⟨red.1, equiv_trans (cApp_congr he (equiv_refl _)) red.2.1⟩

private theorem Spine.arg_of_not_star {M ρ f a} (h : Spine (M := M) ρ (.app f a))
    (hn : ¬ cEval M ρ a ≈v starAt.{w}) : Spine (M := M) ρ a := by
  obtain ⟨_, hs, hp⟩ := h
  obtain ⟨D, _, _, _, _, ha, _, _, _⟩ := appChain_step_not_prop hs hp
  exact ⟨D, ha, fun hd => hn (cPropAt_mem_iff_star hd (appChainValid_mem ha)).1⟩

local macro "towerStepExt" : term => `(by intro _ _ _ _ _; towerStdCong; done)

private theorem unit_iota {ls cls es ρ} {m v : Term}
    (sp : Spine (M := stdAtoms) ρ ((stdHead 4 ls es).mkApps [m,v,stdHead 3 cls es])) :
    cEval stdAtoms ρ ((stdHead 4 ls es).mkApps [m,v,stdHead 3 cls es]) ≈v cEval stdAtoms ρ v := by
  have head : cEval stdAtoms ρ (stdHead 4 ls es) ≈v cLam (cMotive v1At.{w} ((ls.map evalLevel).headD 0))
      (fun mot => cLam (cApp mot v0At.{w}) (fun mv => cLam v1At.{w} (fun _ => mv))) := equiv_refl _
  have first := sp.fn.fn.beta head towerStepExt
  have second := sp.fn.beta first.2 towerStepExt
  exact (sp.beta second.2 towerStepExt).2

open Classical in
private theorem bool_iota {ls es ρ} {m f t b : Term}
    (sp : Spine (M := stdAtoms) ρ ((stdHead 8 ls es).mkApps [m,f,t,b])) :
    cEval stdAtoms ρ ((stdHead 8 ls es).mkApps [m,f,t,b]) ≈v
      (if cEval stdAtoms ρ b ≈v v0At.{w} then cEval stdAtoms ρ f else cEval stdAtoms ρ t) := by
  have head : cEval stdAtoms ρ (stdHead 8 ls es) ≈v cLam (cMotive cBoolAt.{w} ((ls.map evalLevel).headD 0))
      (fun mot => cLam (cApp mot v0At.{w}) (fun mf => cLam (cApp mot v1At.{w}) (fun mt =>
        cLam cBoolAt.{w} (fun x => if x ≈v v0At.{w} then mf else mt)))) := equiv_refl _
  have first := sp.fn.fn.fn.beta head towerStepExt
  have second := sp.fn.fn.beta first.2 towerStepExt
  have third := sp.fn.beta second.2 towerStepExt
  exact (sp.beta third.2 towerStepExt).2

private theorem nat_iota {ls es ρ} {m z s b : Term}
    (sp : Spine (M := stdAtoms) ρ ((stdHead 12 ls es).mkApps [m,z,s,b])) :
    cEval stdAtoms ρ ((stdHead 12 ls es).mkApps [m,z,s]) ≈v
      cLam cNatAt.{w} (cNatRecAt (cEval stdAtoms ρ z) (cEval stdAtoms ρ s)) ∧ cEval stdAtoms ρ b ∈v cNatAt.{w} := by
  have head : cEval stdAtoms ρ (stdHead 12 ls es) ≈v cLam (cMotive cNatAt.{w} ((ls.map evalLevel).headD 0))
      (fun mot => cLam (cApp mot v0At.{w}) (fun mz => cLam (cNatStep mot) (fun ms =>
        cLam cNatAt.{w} (cNatRecAt mz ms)))) := equiv_refl _
  have first := sp.fn.fn.fn.beta head towerStepExt
  have second := sp.fn.fn.beta first.2 towerStepExt
  have third := sp.fn.beta second.2 towerStepExt
  exact ⟨third.2, (sp.beta third.2 towerStepExt).1⟩

private theorem nat_succ_iota {ls cls es ρ} {m z s n : Term}
    (sp : Spine (M := stdAtoms) ρ ((stdHead 12 ls es).mkApps [m,z,s,.app (stdHead 11 cls es) n])) :
    cEval stdAtoms ρ ((stdHead 12 ls es).mkApps [m,z,s,.app (stdHead 11 cls es) n]) ≈v
      cEval stdAtoms ρ (s.mkApps [n,(stdHead 12 ls es).mkApps [m,z,s,n]]) := by
  have ⟨head, hsucc⟩ := nat_iota sp
  have sn := sp.arg_of_not_star (fun he => by
    obtain ⟨k, hk⟩ := mem_cNat_iff.mp hsucc
    exact cNatVal_not_star k (equiv_trans (equiv_symm hk) he))
  have ⟨hn, hs⟩ := sn.beta (D := cNatAt.{w}) (body := singleton) (equiv_refl _) towerStepExt
  obtain ⟨k, hk⟩ := mem_cNat_iff.mp hn
  have main := (sp.beta head towerStepExt).2
  rw [cNatRecAt_eq _ _ (n := k+1) (equiv_trans hs (singleton_equiv_iff.mpr hk))] at main
  have recv := equiv_trans (cApp_congr head (equiv_refl (cEval stdAtoms ρ n)))
    (cApp_cLam_direct towerStepExt hn)
  rw [cNatRecAt_eq _ _ hk] at recv
  exact equiv_trans main (cApp_congr (cApp_congr (equiv_refl _) (equiv_symm hk)) (equiv_symm recv))

private def ConstSeat (id : Nat) (env : Env) := ∀ d ls es ty, env.lookup id = some d →
  ls.length = d.levelParams → es.length = d.effParams → d.ty.instLevelsAndEffs ls es = some ty →
  ∀ ρ, stdConst id (ls.map evalLevel) ∈v cEval stdAtoms ρ ty

private theorem from_instance {id ls d ty} (h : StdInstance id ls)
    (hd : VerifiedEnv.standard.lookup id = some d) (ht : d.ty.instLevelsAndEffs ls [] = some ty) :
    ∀ ρ, stdConst id (ls.map evalLevel) ∈v cEval stdAtoms ρ ty := by
  obtain ⟨d', ty', hd', ht', hs⟩ := h
  cases Option.some.inj (hd.symm.trans hd')
  cases Option.some.inj (ht.symm.trans ht'); exact hs

local macro "towerSeatUsing" arity:num cert:term : tactic => `(tactic| (
  intro d ls es ty hd hl he ht
  cases Option.some.inj hd.symm
  have hes : es = [] := len0 he; subst es
  change ls.length = $arity at hl
  first | (have hls : ls = [] := len0 hl; subst ls)
        | (obtain ⟨l, hls⟩ := len1 hl; subst ls)
        | (obtain ⟨l, k, hls⟩ := len2 hl; subst ls)
  apply from_instance $cert _ ht; rfl))
private theorem withOr_seat (id : Nat) (hb : id < 17) : ConstSeat id VerifiedEnv.withOr := by
  have ids : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨
      id = 9 ∨ id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 := by omega
  rcases ids with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst id
  · towerSeatUsing 0 (empty_instances .zero).1
  · towerSeatUsing 1 (empty_instances _).2
  · towerSeatUsing 0 (unit_instances .zero).1
  · towerSeatUsing 0 (unit_instances .zero).2.1
  · towerSeatUsing 1 (unit_instances _).2.2
  · towerSeatUsing 0 (bool_instances .zero).1
  · towerSeatUsing 0 (bool_instances .zero).2.1
  · towerSeatUsing 0 (bool_instances .zero).2.2.1
  · towerSeatUsing 1 (bool_instances _).2.2.2
  · towerSeatUsing 0 (nat_instances .zero).1
  · towerSeatUsing 0 (nat_instances .zero).2.1
  · towerSeatUsing 0 (nat_instances .zero).2.2.1
  · towerSeatUsing 1 (nat_instances _).2.2.2
  · towerSeatUsing 0 or_instances.1
  · towerSeatUsing 0 or_instances.2.1
  · towerSeatUsing 0 or_instances.2.2.1
  · towerSeatUsing 0 or_instances.2.2.2

private def Computes (s t : Term) : Prop := ∀ ρ T, HGood T → AppChainValid stdAtoms ρ s T →
    AppChainValid stdAtoms ρ t T → cEval stdAtoms ρ s ≈v cEval stdAtoms ρ t

private theorem computes_of_spine {s t : Term}
    (compute : ∀ ρ, Spine (M := stdAtoms) ρ s → cEval stdAtoms ρ s ≈v cEval stdAtoms ρ t) : Computes s t := by
  intro ρ T _ hs ht
  by_cases hp : T ∈v cPropUAt.{w}
  · exact equiv_trans (cPropAt_mem_iff_star hp (appChainValid_mem hs)).1
      (equiv_symm (cPropAt_mem_iff_star hp (appChainValid_mem ht)).1)
  · exact compute ρ ⟨T, hs, hp⟩

omit W in
private theorem star_apps (xs : List AczelV.{w}) : cApps starAt.{w} xs = starAt.{w} := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change cApps (cApp starAt.{w} x) xs = starAt.{w}; rw [cApp_star, ih]

private theorem or_computes (ls es xs t) : Computes ((stdHead 16 ls es).mkApps xs) t := by
  intro ρ T hg hsrc htgt
  have h : cEval stdAtoms ρ ((stdHead 16 ls es).mkApps xs) = starAt.{w} :=
    (cEval_mkApps _ _ _ _).trans (star_apps _)
  have hm := h ▸ appChainValid_mem hsrc
  cases hGood_good hg with
  | inr hn => exact (hn hm).elim
  | inl hp => rw [h]; exact equiv_symm (cPropAt_mem_iff_star hp (appChainValid_mem htgt)).1

private theorem withOr_iota {src tgt} (step : IotaStep VerifiedEnv.withOr src tgt) : Computes src tgt := by
  classical
  cases step with
  | @intro rd cd ri ci ls cls es rfs params minors indices fields ihs motive minor hr kr hc kc hcLs hfs _ hit hp _ hm hi hf hminor hih =>
    have ctorMem := lookup_item_mem hit
    rcases rec_id17 hr kr with rid | rid | rid | rid | rid <;>
      rw [rid] at hr <;> cases Option.some.inj hr.symm <;> cases kr
    · exact (nomatch ctorMem)
    · change cd.id ∈ [3] at ctorMem
      simp only [List.mem_singleton] at ctorMem
      rw [ctorMem] at hc; cases Option.some.inj hc.symm; cases kc
      cases len0 hp; cases len0 hi; cases len0 hf; obtain ⟨v, rfl⟩ := len1 hm
      cases Option.some.inj hminor; cases Option.some.inj hfs; cases Option.some.inj hih
      apply computes_of_spine; intro ρ sp; exact unit_iota sp
    · change cd.id ∈ [6,7] at ctorMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ctorMem
      rcases ctorMem with cid | cid <;> rw [cid] at hc <;> cases Option.some.inj hc.symm <;> cases kc <;>
        cases len0 hp <;> cases len0 hi <;> cases len0 hf <;> obtain ⟨f,t,rfl⟩ := len2 hm <;>
        cases Option.some.inj hminor <;> cases Option.some.inj hfs <;> cases Option.some.inj hih
      · apply computes_of_spine; intro ρ sp
        have he := bool_iota sp
        apply equiv_trans he
        change (if v0At.{w} ≈v v0At.{w} then cEval stdAtoms ρ minor else cEval stdAtoms ρ t) ≈v cEval stdAtoms ρ minor
        rw [if_pos (equiv_refl _)]; exact equiv_refl _
      · apply computes_of_spine; intro ρ sp
        have he := bool_iota sp
        apply equiv_trans he
        change (if v1At.{w} ≈v v0At.{w} then cEval stdAtoms ρ f else cEval stdAtoms ρ minor) ≈v cEval stdAtoms ρ minor
        rw [if_neg (fun h => v0At_not_equiv_v1At (equiv_symm h))]; exact equiv_refl _
    · change cd.id ∈ [10,11] at ctorMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ctorMem
      rcases ctorMem with cid | cid <;> rw [cid] at hc <;> cases Option.some.inj hc.symm <;> cases kc <;>
        cases len0 hp <;> cases len0 hi <;> obtain ⟨z,s,rfl⟩ := len2 hm <;>
        cases Option.some.inj hminor <;> cases Option.some.inj hfs
      · cases len0 hf; cases Option.some.inj hih
        apply computes_of_spine; intro ρ sp
        have he := (sp.beta (nat_iota sp).1 towerStepExt).2
        exact equiv_trans he (show cNatRecAt _ _ (cNatVal 0) ≈v _ by rw [cNatRecAt_eq _ _ (n := 0) (equiv_refl _)]; exact equiv_refl _)
      · obtain ⟨n,rfl⟩ := len1 hf; cases Option.some.inj hih
        apply computes_of_spine; intro ρ sp
        have he := nat_succ_iota (s := minor) sp
        simpa only [mkRecIHAt, Term.shift_zero, Term.mkApps, binderVars, List.range_zero,
          List.reverse_nil, List.map_nil, List.nil_append, List.append_nil, List.cons_append] using he
    · exact or_computes _ _ _ _

theorem withOr_cEnvModel : CEnvModel stdAtoms VerifiedEnv.withOr where
  constTyped := fun {cid _ _ _ _} hd _ hl he _ _ ht ρ _ =>
    withOr_seat cid (Below _ VerifiedEnv.withOr 17 rfl hd) _ _ _ _ hd hl he ht ρ
  deltaSound := by
    intro cid d val ls es result hd hk
    let check := fun (e : Decl) => match e.kind with | .def_ _ true => false | _ => true
    have b := all_true.mp (by rfl : VerifiedEnv.withOr.decls.all check = true) d (lookup_entry hd).1
    dsimp only [check] at b; rw [hk] at b; cases b
  iotaSound := fun hr kr hc kc hls hf hind hit hp hcP hm hi hfld hminor hih hctx =>
    withOr_iota (.intro hr kr hc kc hls hf hind hit hp hcP hm hi hfld hminor hih) _ _ (cEval_hGood _ _ hctx.1)

end TowerSemantics

theorem carneiro_tower_consistency_withOr (T : CarneiroTower.{w}) :
    ¬ ∃ (e : Term) (eff : TaintEffect), HasType VerifiedEnv.withOr [] e (.const 0 [] []) eff := by
  obtain ⟨world⟩ := T.exists_universes
  letI : TowerSemantics.Frame.{w} := ⟨world⟩
  apply (TaggedSoundness.consistency_iff_all_bounds _).mpr
  intro n ⟨e, eff, derivation⟩
  have realizes := TowerSemantics.sound (TowerSemantics.withOr_cEnvModel.{w}) derivation
  exact not_mem_empty _ (TowerSemantics.appChainValid_mem (realizes _ (TowerSemantics.ctxValid_nil _)))

end
end DaoliUCIC.CarneiroSoundness
