import Init

set_option autoImplicit false
set_option genInjectivity false

/-!
# Quotiented Aczel Set Universe and Generic Indexed Inductive Families

Provides a quotiented Aczel iterative set universe `ZFCSet` with true extensionality, an
impredicative proposition universe `zPropU` separated from Kuratowski pairs via a three-element
proof witness `zStar`, a bounded cumulative universe tower `zU` for levels `0` through `5`,
dependent function spaces `zPi`/`zLam`/`zApp` with exact β- and η-equality, and a generic
indexed inductive family builder covering descriptive inductive shapes at levels `0` through `5`
(impredicative Knaster–Tarski least fixed points with empty and subsingleton large elimination
at level `0`, and small indexed well-founded trees with injective tagged constructors and exact
ι-reduction at levels `1` through `5`).

Provenance: draws on the bisimulation set universe, classical dependent-product closure, and
three-element proof-witness separation developed in
history/pieces/foundations-and-logic/lean/daoli-ucic-metatheory/DaoliUCIC/AczelModel.lean,
history/pieces/foundations-and-logic/lean/daoli-ucic-metatheory/DaoliUCIC/ClassicalConsistency.lean,
and
history/pieces/foundations-and-logic/lean/daoli-ucic-metatheory/DaoliUCIC/CarneiroSoundness.lean,
rebuilt here directly on the extensional quotient `ZFCSet` with uniform replacement of the
constant-proof graph so that dependent products, exact β, and exact η hold unconditionally
without a hereditary-goodness filter.

**Main theorem.** `zMemExt`: two quotiented Aczel sets with identical members are equal.
**Main theorem.** `zPi_mem_zU`: dependent products close the bounded universe tower `zU` under
impredicative `imaxNat` for all levels `0` through `5`.
**Main theorem.** `zBeta`: exact β-reduction `zApp (zLam A f) a = f a` on every `a ∈ A`.
**Main theorem.** `zEta`: exact η-expansion `zLam A (fun a => zApp f a) = f` on every `f ∈ zPi A B`.
**Main theorem.** `zPropInd_lfp`: level-0 inductive predicates coincide with the impredicative
Knaster–Tarski least fixed point.
**Main theorem.** `zPropSubsingleton_largeElim_iota`: single-constructor proposition inductives
with proposition-valued fields support large elimination into arbitrary motives with exact
ι-reduction.
**Main theorem.** `zTypeInd_mem_zU`: indexed inductive families at levels `1` through `5` whose
constructor fields fit in `zU l` land in `zU l`.
**Main theorem.** `zTypeIndRec_iota`: structural recursion on indexed inductive families at
levels `1` through `5` satisfies exact ι-reduction for arbitrary motives.
-/

namespace Dao.Analysis.Logic.AczelUniverse

universe u v

/-! ## 1. Raw Iterative Sets (`AczelV`) and Bisimulation -/

/-- Aczel's iterative set hierarchy in `Type (u + 1)`. -/
inductive AczelV : Type (u + 1) where
  | mk (I : Type u) (f : I → AczelV) : AczelV

namespace AczelV

/-- Index type of children of a raw Aczel set. -/
def Index : AczelV.{u} → Type u
  | .mk I _ => I

/-- Child family of a raw Aczel set. -/
def child : (s : AczelV.{u}) → s.Index → AczelV.{u}
  | .mk _ f => f

/-- Extensional bisimulation on raw Aczel sets. -/
def equiv : AczelV.{u} → AczelV.{u} → Prop
  | .mk _ f, .mk _ g =>
    (∀ i, ∃ j, equiv (f i) (g j)) ∧ (∀ j, ∃ i, equiv (f i) (g j))

local infix:50 " ≈v " => equiv

theorem equivRefl (a : AczelV.{u}) : a ≈v a := by
  induction a with
  | mk I f ih => exact ⟨fun i => ⟨i, ih i⟩, fun i => ⟨i, ih i⟩⟩

theorem equivSymm {a b : AczelV.{u}} (h : a ≈v b) : b ≈v a := by
  induction a generalizing b with
  | mk I f ih =>
    cases b with
    | mk J g =>
      exact ⟨fun j => let ⟨i, hi⟩ := h.2 j; ⟨i, ih i hi⟩,
        fun i => let ⟨j, hj⟩ := h.1 i; ⟨j, ih i hj⟩⟩

theorem equivTrans {a b c : AczelV.{u}} (h : a ≈v b) (k : b ≈v c) : a ≈v c := by
  induction a generalizing b c with
  | mk I f ih =>
    cases b with
    | mk J g =>
      cases c with
      | mk K q =>
        constructor
        · intro i
          obtain ⟨j, hj⟩ := h.1 i
          obtain ⟨l, hl⟩ := k.1 j
          exact ⟨l, ih i hj hl⟩
        · intro l
          obtain ⟨j, hj⟩ := k.2 l
          obtain ⟨i, hi⟩ := h.2 j
          exact ⟨i, ih i hi hj⟩

/-- Membership up to bisimulation. -/
def mem (x : AczelV.{u}) : AczelV.{u} → Prop
  | .mk _ f => ∃ i, x ≈v f i

local infix:50 " ∈v " => mem

theorem memChild (s : AczelV.{u}) (i : s.Index) : s.child i ∈v s := by
  cases s
  exact ⟨i, equivRefl _⟩

theorem memIff {x s : AczelV.{u}} : x ∈v s ↔ ∃ i, x ≈v s.child i := by
  cases s; exact Iff.rfl

theorem memCongrLeft {x y s : AczelV.{u}} (h : x ≈v y) : x ∈v s ↔ y ∈v s := by
  cases s with
  | mk I f =>
    exact ⟨fun ⟨i, hi⟩ => ⟨i, equivTrans (equivSymm h) hi⟩,
      fun ⟨i, hi⟩ => ⟨i, equivTrans h hi⟩⟩

theorem memCongrRight {x a b : AczelV.{u}} (h : a ≈v b) : x ∈v a ↔ x ∈v b := by
  cases a with
  | mk I f =>
    cases b with
    | mk J g =>
      constructor
      · intro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := h.1 i
        exact ⟨j, equivTrans hi hj⟩
      · intro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := h.2 j
        exact ⟨i, equivTrans hj (equivSymm hi)⟩

theorem ext {a b : AczelV.{u}} : (∀ x, x ∈v a ↔ x ∈v b) ↔ a ≈v b := by
  constructor
  · intro h
    cases a with
    | mk I f =>
      cases b with
      | mk J g =>
        exact ⟨fun i => (h (f i)).1 ⟨i, equivRefl _⟩,
          fun j => let ⟨i, hi⟩ := (h (g j)).2 ⟨j, equivRefl _⟩; ⟨i, equivSymm hi⟩⟩
  · intro h x; exact memCongrRight h

theorem notMemSelf (a : AczelV.{u}) : ¬ a ∈v a := by
  induction a with
  | mk I f ih =>
    intro ⟨i, hi⟩
    exact ih i ((memCongrRight hi).mp (memChild (.mk I f) i))

/-- Cumulative embedding `AczelV.{u} → AczelV.{u + 1}`. -/
def liftV : AczelV.{u} → AczelV.{u + 1}
  | .mk I f => .mk (ULift.{u + 1, u} I) (fun i => liftV (f i.down))

theorem liftV_equiv_iff {a b : AczelV.{u}} : liftV a ≈v liftV b ↔ a ≈v b := by
  induction a generalizing b with
  | mk I f ih =>
    cases b with
    | mk J g =>
      constructor
      · intro h
        exact ⟨fun i => let ⟨j, hj⟩ := h.1 ⟨i⟩; ⟨j.down, (ih i).mp hj⟩,
          fun j => let ⟨i, hi⟩ := h.2 ⟨j⟩; ⟨i.down, (ih i.down).mp hi⟩⟩
      · intro h
        exact ⟨fun i => let ⟨j, hj⟩ := h.1 i.down; ⟨⟨j⟩, (ih i.down).mpr hj⟩,
          fun j => let ⟨i, hi⟩ := h.2 j.down; ⟨⟨i⟩, (ih i).mpr hi⟩⟩

theorem liftV_mem_iff {x a : AczelV.{u}} : liftV x ∈v liftV a ↔ x ∈v a := by
  cases a with
  | mk I f =>
    exact ⟨fun ⟨i, hi⟩ => ⟨i.down, liftV_equiv_iff.mp hi⟩,
      fun ⟨i, hi⟩ => ⟨⟨i⟩, liftV_equiv_iff.mpr hi⟩⟩

theorem memLiftVIff {x : AczelV.{u + 1}} {a : AczelV.{u}} :
    x ∈v liftV a ↔ ∃ y, y ∈v a ∧ x ≈v liftV y := by
  cases a with
  | mk I f =>
    constructor
    · intro ⟨i, hi⟩; exact ⟨f i.down, ⟨i.down, equivRefl _⟩, hi⟩
    · intro ⟨y, ⟨i, hi⟩, hx⟩
      exact ⟨⟨i⟩, equivTrans hx (liftV_equiv_iff.mpr hi)⟩

/-- Universe of all `AczelV.{u}`-small sets inside `AczelV.{u + 1}`. -/
def typeU : AczelV.{u + 1} := .mk AczelV.{u} liftV

theorem memTypeUIff {x : AczelV.{u + 1}} : x ∈v typeU ↔ ∃ a : AczelV.{u}, x ≈v liftV a :=
  Iff.rfl

end AczelV

/-! ## 2. Quotiented Aczel Universe (`ZFCSet`) and Basic Set Operations -/

attribute [local instance] Classical.propDecidable

/-- Extensional Aczel set universe: `AczelV.{u}` quotiented by bisimulation `AczelV.equiv`. -/
abbrev ZFCSet : Type (u + 1) := Quot (@AczelV.equiv.{u})

/-- Canonical projection from `AczelV` into `ZFCSet`. -/
def zMk (a : AczelV.{u}) : ZFCSet.{u} := Quot.mk AczelV.equiv a

theorem zMk_sound {a b : AczelV.{u}} (h : AczelV.equiv a b) : zMk a = zMk b :=
  Quot.sound h

theorem zMk_exact {a b : AczelV.{u}} (h : zMk a = zMk b) : AczelV.equiv a b := by
  let P : ZFCSet.{u} → Prop :=
    Quot.lift (fun y => AczelV.equiv a y)
      (fun _ _ hxy => propext ⟨fun ha => AczelV.equivTrans ha hxy,
        fun hb => AczelV.equivTrans hb (AczelV.equivSymm hxy)⟩)
  change P (zMk b)
  rw [← h]
  exact AczelV.equivRefl a

theorem zMk_eq_iff {a b : AczelV.{u}} : zMk a = zMk b ↔ AczelV.equiv a b :=
  ⟨zMk_exact, zMk_sound⟩

private theorem zfcSet_exists_rep (q : ZFCSet.{u}) : ∃ a : AczelV.{u}, zMk a = q := by
  induction q using Quot.ind with
  | _ a => exact ⟨a, rfl⟩

/-- Chosen raw representative of a quotiented Aczel set. -/
noncomputable def ZFCSet.out (q : ZFCSet.{u}) : AczelV.{u} :=
  Classical.choose (zfcSet_exists_rep q)

theorem ZFCSet.outEq (q : ZFCSet.{u}) : zMk q.out = q :=
  Classical.choose_spec (zfcSet_exists_rep q)

/-- Membership relation on `ZFCSet`. -/
def ZFCSet.mem (x s : ZFCSet.{u}) : Prop :=
  Quot.liftOn x
    (fun a => Quot.liftOn s (fun b => AczelV.mem a b)
      (fun _ _ h => propext (AczelV.memCongrRight h)))
    (fun a₁ a₂ h => by
      induction s using Quot.ind with
      | _ b => exact propext (AczelV.memCongrLeft h))

instance : Membership ZFCSet.{u} ZFCSet.{u} where
  mem s x := ZFCSet.mem x s

theorem zMk_mem_zMk {a b : AczelV.{u}} : zMk a ∈ zMk b ↔ AczelV.mem a b :=
  Iff.rfl

/-- True extensionality on `ZFCSet`. -/
theorem zMemExt {x y : ZFCSet.{u}} (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact zMk_sound (AczelV.ext.mp (fun z => h (zMk z)))

theorem notMemSelf (x : ZFCSet.{u}) : ¬ x ∈ x := by
  induction x using Quot.ind with
  | _ a => exact AczelV.notMemSelf a

/-- Small collection builder: turns any `Type u`-indexed family of `ZFCSet.{u}` into a `ZFCSet.{u}`. -/
noncomputable def zCollect (I : Type u) (f : I → ZFCSet.{u}) : ZFCSet.{u} :=
  zMk (AczelV.mk I (fun i => (f i).out))

theorem zMemCollect {I : Type u} {f : I → ZFCSet.{u}} {x : ZFCSet.{u}} :
    x ∈ zCollect I f ↔ ∃ i : I, x = f i := by
  induction x using Quot.ind with
  | _ a =>
    change (∃ i : I, AczelV.equiv a (f i).out) ↔ ∃ i : I, zMk a = f i
    constructor
    · intro ⟨i, hi⟩
      exact ⟨i, (zMk_sound hi).trans (ZFCSet.outEq (f i))⟩
    · intro ⟨i, hi⟩
      exact ⟨i, zMk_exact (hi.trans (ZFCSet.outEq (f i)).symm)⟩

/-- Representative child index type of a `ZFCSet.{u}` (lives in `Type u`). -/
noncomputable abbrev ZFCSet.Idx (s : ZFCSet.{u}) : Type u := s.out.Index

/-- Representative child value of a `ZFCSet.{u}`. -/
noncomputable def ZFCSet.elem (s : ZFCSet.{u}) (i : s.Idx) : ZFCSet.{u} :=
  zMk (s.out.child i)

theorem ZFCSet.elemMem (s : ZFCSet.{u}) (i : s.Idx) : s.elem i ∈ s := by
  have h : zMk (s.out.child i) ∈ zMk s.out := AczelV.memChild s.out i
  rw [ZFCSet.outEq s] at h
  exact h

theorem ZFCSet.memIffExistsElem {x s : ZFCSet.{u}} :
    x ∈ s ↔ ∃ i : s.Idx, x = s.elem i := by
  have hEq : (x ∈ s) ↔ (x ∈ zMk s.out) := by rw [ZFCSet.outEq s]
  rw [hEq]
  induction x using Quot.ind with
  | _ a =>
    change AczelV.mem a s.out ↔ ∃ i : s.Idx, zMk a = zMk (s.out.child i)
    rw [AczelV.memIff]
    constructor
    · intro ⟨i, hi⟩; exact ⟨i, zMk_sound hi⟩
    · intro ⟨i, hi⟩; exact ⟨i, zMk_exact hi⟩

/-- Empty set `∅`. -/
def zEmpty : ZFCSet.{u} := zMk (AczelV.mk PEmpty (fun e => nomatch e))

theorem zNotMemEmpty (x : ZFCSet.{u}) : ¬ x ∈ zEmpty := by
  induction x using Quot.ind with
  | _ _ => intro ⟨i, _⟩; exact nomatch i

theorem zEqEmptyIff {x : ZFCSet.{u}} : x = zEmpty ↔ ∀ z, ¬ z ∈ x := by
  constructor
  · intro h z; rw [h]; exact zNotMemEmpty z
  · intro h; exact zMemExt (fun z => ⟨fun hz => (h z hz).elim, fun hz => (zNotMemEmpty z hz).elim⟩)

/-- Singleton set `{a}`. -/
noncomputable def zSingleton (a : ZFCSet.{u}) : ZFCSet.{u} :=
  zCollect PUnit.{u + 1} (fun _ => a)

theorem zMemSingleton {x a : ZFCSet.{u}} : x ∈ zSingleton a ↔ x = a := by
  rw [zSingleton, zMemCollect]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩

theorem zSingleton_inj {a b : ZFCSet.{u}} : zSingleton a = zSingleton b ↔ a = b := by
  constructor
  · intro h
    have ha : a ∈ zSingleton b := h ▸ zMemSingleton.mpr rfl
    exact zMemSingleton.mp ha
  · intro h; rw [h]

theorem zSingleton_ne_zEmpty (a : ZFCSet.{u}) : zSingleton a ≠ zEmpty := fun h =>
  zNotMemEmpty a (h ▸ zMemSingleton.mpr rfl)

/-- Unordered pair `{a, b}`. -/
noncomputable def zUpair (a b : ZFCSet.{u}) : ZFCSet.{u} :=
  zCollect (ULift.{u} Bool) (fun i => if i.down then a else b)

theorem zMemUpair {x a b : ZFCSet.{u}} : x ∈ zUpair a b ↔ x = a ∨ x = b := by
  rw [zUpair, zMemCollect]
  constructor
  · intro ⟨⟨i⟩, hi⟩
    cases i with
    | true => exact .inl hi
    | false => exact .inr hi
  · intro h
    cases h with
    | inl h => exact ⟨⟨true⟩, h⟩
    | inr h => exact ⟨⟨false⟩, h⟩

theorem zUpair_eq_iff {a b c d : ZFCSet.{u}} :
    zUpair a b = zUpair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha := zMemUpair.mp (h ▸ zMemUpair.mpr (.inl rfl))
    have hb := zMemUpair.mp (h ▸ zMemUpair.mpr (.inr rfl))
    have hc := zMemUpair.mp (h.symm ▸ zMemUpair.mpr (.inl rfl))
    have hd := zMemUpair.mp (h.symm ▸ zMemUpair.mpr (.inr rfl))
    cases ha with
    | inl hac =>
      subst hac
      cases hd with
      | inr hdb => exact .inl ⟨rfl, hdb.symm⟩
      | inl hda =>
        subst hda
        cases hb with
        | inl hba => exact .inl ⟨rfl, hba⟩
        | inr hba => exact .inl ⟨rfl, hba⟩
    | inr had =>
      subst had
      cases hc with
      | inr hcb => exact .inr ⟨rfl, hcb.symm⟩
      | inl hca =>
        subst hca
        cases hb with
        | inl hba => exact .inr ⟨rfl, hba⟩
        | inr hba => exact .inr ⟨rfl, hba⟩
  · intro h
    apply zMemExt
    intro x
    rw [zMemUpair, zMemUpair]
    cases h with
    | inl h => rw [h.1, h.2]
    | inr h => rw [h.1, h.2]; exact Or.comm

theorem zSingleton_eq_zUpair_iff {a b c : ZFCSet.{u}} :
    zSingleton a = zUpair b c ↔ a = b ∧ a = c := by
  constructor
  · intro h
    exact ⟨(zMemSingleton.mp (h.symm ▸ zMemUpair.mpr (.inl rfl))).symm,
      (zMemSingleton.mp (h.symm ▸ zMemUpair.mpr (.inr rfl))).symm⟩
  · intro ⟨hb, hc⟩
    apply zMemExt
    intro x
    rw [zMemSingleton, zMemUpair, ← hb, ← hc]
    exact ⟨fun h => .inl h, fun h => h.elim id id⟩

/-- Kuratowski ordered pair `⟨a, b⟩ := {{a}, {a, b}}`. -/
noncomputable def zPair (a b : ZFCSet.{u}) : ZFCSet.{u} :=
  zUpair (zSingleton a) (zUpair a b)

theorem zPair_inj {a b c d : ZFCSet.{u}} : zPair a b = zPair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    cases zUpair_eq_iff.mp h with
    | inl h1 =>
      have hac := zSingleton_inj.mp h1.1
      subst hac
      cases zUpair_eq_iff.mp h1.2 with
      | inl k => exact ⟨rfl, k.2⟩
      | inr k => exact ⟨rfl, k.2.trans k.1⟩
    | inr h2 =>
      have h1 := zSingleton_eq_zUpair_iff.mp h2.1
      have h2' := zSingleton_eq_zUpair_iff.mp h2.2.symm
      exact ⟨h1.1, h2'.2.symm.trans (h2'.1.trans h1.2)⟩
  · intro ⟨hac, hbd⟩; rw [hac, hbd]

theorem zPair_ne_zEmpty (a b : ZFCSet.{u}) : zPair a b ≠ zEmpty := fun h =>
  zNotMemEmpty (zSingleton a) (h ▸ zMemUpair.mpr (.inl rfl))

/-- First projection of a Kuratowski pair (returns `zEmpty` on non-pairs). -/
noncomputable def zFst (p : ZFCSet.{u}) : ZFCSet.{u} :=
  if h : ∃ a b, p = zPair a b then Classical.choose h else zEmpty

/-- Second projection of a Kuratowski pair (returns `zEmpty` on non-pairs). -/
noncomputable def zSnd (p : ZFCSet.{u}) : ZFCSet.{u} :=
  if h : ∃ a b, p = zPair a b then Classical.choose (Classical.choose_spec h) else zEmpty

theorem zFst_zPair (a b : ZFCSet.{u}) : zFst (zPair a b) = a := by
  unfold zFst
  have hex : ∃ x y, zPair a b = zPair x y := ⟨a, b, rfl⟩
  rw [dif_pos hex]
  obtain ⟨y, hy⟩ := Classical.choose_spec hex
  exact (zPair_inj.mp hy).1.symm

theorem zSnd_zPair (a b : ZFCSet.{u}) : zSnd (zPair a b) = b := by
  unfold zSnd
  have hex : ∃ x y, zPair a b = zPair x y := ⟨a, b, rfl⟩
  rw [dif_pos hex]
  have hy := Classical.choose_spec (Classical.choose_spec hex)
  exact (zPair_inj.mp hy).2.symm

/-- Union `⋃ s`. -/
noncomputable def zUnion (s : ZFCSet.{u}) : ZFCSet.{u} :=
  zCollect ((i : s.Idx) × (s.elem i).Idx) (fun p => (s.elem p.1).elem p.2)

theorem zMemUnion {x s : ZFCSet.{u}} : x ∈ zUnion s ↔ ∃ y, y ∈ s ∧ x ∈ y := by
  rw [zUnion, zMemCollect]
  constructor
  · intro ⟨⟨i, j⟩, h⟩
    exact ⟨s.elem i, s.elemMem i, h ▸ (s.elem i).elemMem j⟩
  · intro ⟨y, hy, hx⟩
    obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hy
    subst hi
    obtain ⟨j, hj⟩ := ZFCSet.memIffExistsElem.mp hx
    subst hj
    exact ⟨⟨i, j⟩, rfl⟩

/-- Binary union `a ∪ b`. -/
noncomputable def zBinUnion (a b : ZFCSet.{u}) : ZFCSet.{u} :=
  zUnion (zUpair a b)

theorem zMemBinUnion {x a b : ZFCSet.{u}} : x ∈ zBinUnion a b ↔ x ∈ a ∨ x ∈ b := by
  rw [zBinUnion, zMemUnion]
  constructor
  · intro ⟨y, hy, hx⟩
    cases zMemUpair.mp hy with
    | inl h => exact .inl (h ▸ hx)
    | inr h => exact .inr (h ▸ hx)
  · intro h
    cases h with
    | inl hx => exact ⟨a, zMemUpair.mpr (.inl rfl), hx⟩
    | inr hx => exact ⟨b, zMemUpair.mpr (.inr rfl), hx⟩

/-- Element insertion `insert a s = {a} ∪ s`. -/
noncomputable def zInsert (a s : ZFCSet.{u}) : ZFCSet.{u} :=
  zBinUnion (zSingleton a) s

theorem zMemInsert {x a s : ZFCSet.{u}} : x ∈ zInsert a s ↔ x = a ∨ x ∈ s := by
  rw [zInsert, zMemBinUnion, zMemSingleton]

/-- Comprehension / separation `{ x ∈ s | P x }`. -/
noncomputable def zSep (s : ZFCSet.{u}) (P : ZFCSet.{u} → Prop) : ZFCSet.{u} :=
  zCollect { i : s.Idx // P (s.elem i) } (fun p => s.elem p.val)

theorem zMemSep {x s : ZFCSet.{u}} {P : ZFCSet.{u} → Prop} :
    x ∈ zSep s P ↔ x ∈ s ∧ P x := by
  rw [zSep, zMemCollect]
  constructor
  · intro ⟨⟨i, hp⟩, h⟩
    exact ⟨h ▸ s.elemMem i, h ▸ hp⟩
  · intro ⟨hx, hp⟩
    obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx
    subst hi
    exact ⟨⟨i, hp⟩, rfl⟩

/-- Replacement `{ f x | x ∈ s }`. -/
noncomputable def zReplace (s : ZFCSet.{u}) (f : ZFCSet.{u} → ZFCSet.{u}) : ZFCSet.{u} :=
  zCollect s.Idx (fun i => f (s.elem i))

theorem zMemReplace {y s : ZFCSet.{u}} {f : ZFCSet.{u} → ZFCSet.{u}} :
    y ∈ zReplace s f ↔ ∃ x, x ∈ s ∧ y = f x := by
  rw [zReplace, zMemCollect]
  constructor
  · intro ⟨i, h⟩
    exact ⟨s.elem i, s.elemMem i, h⟩
  · intro ⟨x, hx, h⟩
    obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx
    subst hi
    exact ⟨i, h⟩

/-- Von Neumann natural numbers inside `ZFCSet`. -/
noncomputable def zNat : Nat → ZFCSet.{u}
  | 0 => zEmpty
  | n + 1 => zInsert (zNat n) (zNat n)

theorem zNat_mem_of_lt {m n : Nat} (h : m < n) : (zNat m : ZFCSet.{u}) ∈ zNat n := by
  induction n with
  | zero => exact (Nat.not_lt_zero m h).elim
  | succ k ih =>
    rw [zNat, zMemInsert]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl heq => exact .inl (heq ▸ rfl)
    | inr hlt => exact .inr (ih hlt)

theorem zNat_inj {m n : Nat} (h : (zNat m : ZFCSet.{u}) = zNat n) : m = n := by
  cases Nat.lt_trichotomy m n with
  | inl hlt =>
    have hm : (zNat m : ZFCSet.{u}) ∈ zNat n := zNat_mem_of_lt hlt
    rw [← h] at hm
    exact (notMemSelf _ hm).elim
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have hn : (zNat n : ZFCSet.{u}) ∈ zNat m := zNat_mem_of_lt hgt
      rw [h] at hn
      exact (notMemSelf _ hn).elim

/-- Tagged element `⟨zNat k, x⟩`. -/
noncomputable def zTag (k : Nat) (x : ZFCSet.{u}) : ZFCSet.{u} :=
  zPair (zNat k) x

theorem zTag_inj {k l : Nat} {x y : ZFCSet.{u}} :
    zTag k x = zTag l y ↔ k = l ∧ x = y := by
  constructor
  · intro h
    have hp := zPair_inj.mp h
    exact ⟨zNat_inj hp.1, hp.2⟩
  · intro ⟨hk, hxy⟩; rw [hk, hxy]

/-- Left/right disjoint-sum tags. -/
noncomputable def zInl (x : ZFCSet.{u}) : ZFCSet.{u} := zTag 0 x
noncomputable def zInr (x : ZFCSet.{u}) : ZFCSet.{u} := zTag 1 x

theorem zInl_inj {x y : ZFCSet.{u}} : zInl x = zInl y ↔ x = y :=
  ⟨fun h => (zTag_inj.mp h).2, fun h => h ▸ rfl⟩

theorem zInr_inj {x y : ZFCSet.{u}} : zInr x = zInr y ↔ x = y :=
  ⟨fun h => (zTag_inj.mp h).2, fun h => h ▸ rfl⟩

theorem zInl_ne_zInr (x y : ZFCSet.{u}) : zInl x ≠ zInr y := fun h =>
  Nat.zero_ne_one (zTag_inj.mp h).1

/-- Right-nested Kuratowski tuple encoding of a finite list of sets. -/
noncomputable def zTuple : List ZFCSet.{u} → ZFCSet.{u}
  | [] => zEmpty
  | x :: xs => zPair x (zTuple xs)

theorem zTuple_inj {xs ys : List ZFCSet.{u}} : zTuple xs = zTuple ys ↔ xs = ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      intro h
      cases ys with
      | nil => rfl
      | cons y ys => exact (zPair_ne_zEmpty y (zTuple ys) h.symm).elim
    | cons x xs ih =>
      intro h
      cases ys with
      | nil => exact (zPair_ne_zEmpty x (zTuple xs) h).elim
      | cons y ys =>
        have hp := zPair_inj.mp h
        rw [hp.1, ih hp.2]
  · intro h; rw [h]

/-- Unpack a right-nested Kuratowski tuple of known length `n`. -/
noncomputable def zTupleUnpack : Nat → ZFCSet.{u} → List ZFCSet.{u}
  | 0, _ => []
  | n + 1, p => zFst p :: zTupleUnpack n (zSnd p)

theorem zTupleUnpack_zTuple {n : Nat} {xs : List ZFCSet.{u}} (h : xs.length = n) :
    zTupleUnpack n (zTuple xs) = xs := by
  induction xs generalizing n with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases h
    change zFst (zPair x (zTuple xs)) :: zTupleUnpack xs.length (zSnd (zPair x (zTuple xs))) = x :: xs
    rw [zFst_zPair, zSnd_zPair, ih rfl]

/-! ## 3. Cumulative Lifting (`zLift`) -/

/-- Cumulative embedding `ZFCSet.{u} → ZFCSet.{u + 1}`. -/
def zLift (x : ZFCSet.{u}) : ZFCSet.{u + 1} :=
  Quot.liftOn x (fun a => zMk (AczelV.liftV a))
    (fun _ _ h => zMk_sound (AczelV.liftV_equiv_iff.mpr h))

theorem zLift_zMk (a : AczelV.{u}) : zLift (zMk a) = zMk (AczelV.liftV a) := rfl

theorem zLift_inj {x y : ZFCSet.{u}} : zLift x = zLift y ↔ x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact zMk_eq_iff.trans (AczelV.liftV_equiv_iff.trans zMk_eq_iff.symm)

theorem zLift_mem_iff {x y : ZFCSet.{u}} : zLift x ∈ zLift y ↔ x ∈ y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact AczelV.liftV_mem_iff

theorem zMemLiftIff {z : ZFCSet.{u + 1}} {y : ZFCSet.{u}} :
    z ∈ zLift y ↔ ∃ x : ZFCSet.{u}, x ∈ y ∧ z = zLift x := by
  induction z using Quot.ind with
  | _ c =>
    induction y using Quot.ind with
    | _ b =>
      change AczelV.mem c (AczelV.liftV b) ↔ ∃ x : ZFCSet.{u}, x ∈ zMk b ∧ zMk c = zLift x
      rw [AczelV.memLiftVIff]
      constructor
      · intro ⟨a, ha, hca⟩
        exact ⟨zMk a, ha, zMk_sound hca⟩
      · intro ⟨x, hx, hcx⟩
        induction x using Quot.ind with
        | _ a => exact ⟨a, hx, zMk_exact hcx⟩

theorem zLift_zEmpty : zLift (zEmpty.{u}) = zEmpty.{u + 1} := by
  apply zMemExt
  intro z
  rw [zMemLiftIff]
  exact ⟨fun ⟨x, hx, _⟩ => (zNotMemEmpty x hx).elim, fun hz => (zNotMemEmpty z hz).elim⟩

theorem zLift_zSingleton (a : ZFCSet.{u}) : zLift (zSingleton a) = zSingleton (zLift a) := by
  apply zMemExt
  intro z
  rw [zMemLiftIff, zMemSingleton]
  exact ⟨fun ⟨x, hx, hzx⟩ => hzx.trans (congrArg zLift (zMemSingleton.mp hx)),
    fun h => ⟨a, zMemSingleton.mpr rfl, h⟩⟩

theorem zLift_zUpair (a b : ZFCSet.{u}) : zLift (zUpair a b) = zUpair (zLift a) (zLift b) := by
  apply zMemExt
  intro z
  rw [zMemLiftIff, zMemUpair]
  constructor
  · intro ⟨x, hx, hzx⟩
    cases zMemUpair.mp hx with
    | inl h => exact .inl (hzx.trans (congrArg zLift h))
    | inr h => exact .inr (hzx.trans (congrArg zLift h))
  · intro h
    cases h with
    | inl h => exact ⟨a, zMemUpair.mpr (.inl rfl), h⟩
    | inr h => exact ⟨b, zMemUpair.mpr (.inr rfl), h⟩

theorem zLift_zPair (a b : ZFCSet.{u}) : zLift (zPair a b) = zPair (zLift a) (zLift b) := by
  unfold zPair
  rw [zLift_zUpair, zLift_zSingleton, zLift_zUpair]

theorem zLift_zUnion (s : ZFCSet.{u}) : zLift (zUnion s) = zUnion (zLift s) := by
  apply zMemExt
  intro z
  rw [zMemLiftIff, zMemUnion]
  constructor
  · intro ⟨x, hx, hzx⟩
    subst hzx
    obtain ⟨y, hy, hxy⟩ := zMemUnion.mp hx
    exact ⟨zLift y, zLift_mem_iff.mpr hy, zLift_mem_iff.mpr hxy⟩
  · intro ⟨y, hy, hzy⟩
    obtain ⟨y₀, hy₀, hyEq⟩ := zMemLiftIff.mp hy
    subst hyEq
    obtain ⟨x₀, hx₀, hzEq⟩ := zMemLiftIff.mp hzy
    subst hzEq
    exact ⟨x₀, zMemUnion.mpr ⟨y₀, hy₀, hx₀⟩, rfl⟩

theorem zLift_zBinUnion (a b : ZFCSet.{u}) :
    zLift (zBinUnion a b) = zBinUnion (zLift a) (zLift b) := by
  unfold zBinUnion
  rw [zLift_zUnion, zLift_zUpair]

theorem zLift_zInsert (a s : ZFCSet.{u}) :
    zLift (zInsert a s) = zInsert (zLift a) (zLift s) := by
  unfold zInsert
  rw [zLift_zBinUnion, zLift_zSingleton]

theorem zLift_zSep (s : ZFCSet.{u}) (P : ZFCSet.{u + 1} → Prop) :
    zLift (zSep s (fun x => P (zLift x))) = zSep (zLift s) P := by
  apply zMemExt
  intro z
  rw [zMemLiftIff, zMemSep]
  constructor
  · intro ⟨x, hx, hzx⟩
    subst hzx
    obtain ⟨hxs, hpx⟩ := zMemSep.mp hx
    exact ⟨zLift_mem_iff.mpr hxs, hpx⟩
  · intro ⟨hzs, hpz⟩
    obtain ⟨x, hxs, hzx⟩ := zMemLiftIff.mp hzs
    subst hzx
    exact ⟨x, zMemSep.mpr ⟨hxs, hpz⟩, rfl⟩

theorem zLift_zNat (n : Nat) : zLift (zNat.{u} n) = zNat.{u + 1} n := by
  induction n with
  | zero => exact zLift_zEmpty
  | succ k ih =>
    change zLift (zInsert (zNat k) (zNat k)) = zInsert (zNat k) (zNat k)
    rw [zLift_zInsert, ih]

theorem zLift_zTag (k : Nat) (x : ZFCSet.{u}) : zLift (zTag k x) = zTag k (zLift x) := by
  unfold zTag
  rw [zLift_zPair, zLift_zNat]

theorem zLift_zTuple (xs : List ZFCSet.{u}) :
    zLift (zTuple xs) = zTuple (xs.map zLift) := by
  induction xs with
  | nil => exact zLift_zEmpty
  | cons x xs ih =>
    change zLift (zPair x (zTuple xs)) = zPair (zLift x) (zTuple (xs.map zLift))
    rw [zLift_zPair, ih]

theorem zLift_zCollect {I : Type u} (f : I → ZFCSet.{u}) :
    zLift (zCollect I f) = zCollect (ULift.{u + 1, u} I) (fun i => zLift (f i.down)) := by
  apply zMemExt
  intro z
  rw [zMemLiftIff, zMemCollect]
  constructor
  · intro ⟨x, hx, hzx⟩
    obtain ⟨i, hi⟩ := zMemCollect.mp hx
    subst hi
    exact ⟨⟨i⟩, hzx⟩
  · intro ⟨⟨i⟩, hzi⟩
    exact ⟨f i, zMemCollect.mpr ⟨i, rfl⟩, hzi⟩

/-! ## 4. Three-Element Proof Witness (`zStar`), `zPropU`, and Bounded Universes (`zU`) -/

/-- Three distinct von Neumann ordinals `0`, `1`, `2` used to build `zStar`. -/
noncomputable def z0 : ZFCSet.{u} := zEmpty
noncomputable def z1 : ZFCSet.{u} := zSingleton z0
noncomputable def z2 : ZFCSet.{u} := zSingleton z1

/-- Canonical 3-element proof witness `zStar := {∅, {∅}, {{∅}}}`, disjoint from every
empty set, singleton, unordered pair, and Kuratowski pair. -/
noncomputable def zStar : ZFCSet.{u} := zInsert z2 (zUpair z0 z1)

/-- Canonical truth set `zTrue := {zStar}`. -/
noncomputable def zTrue : ZFCSet.{u} := zSingleton zStar

/-- Impredicative proposition universe `zPropU := {∅, {zStar}}`. -/
noncomputable def zPropU : ZFCSet.{u} := zUpair zEmpty zTrue

/-- Embedding of Lean `Prop` into `zPropU`: `zTrue` if `P`, `zEmpty` if `¬ P`. -/
noncomputable def zProp (P : Prop) : ZFCSet.{u} :=
  zCollect (ULift.{u} (PLift P)) (fun _ => zStar)

theorem zMemStar {x : ZFCSet.{u}} : x ∈ zStar ↔ x = z2 ∨ x = z0 ∨ x = z1 := by
  rw [zStar, zMemInsert, zMemUpair]

theorem z0_mem_zStar : (z0 : ZFCSet.{u}) ∈ zStar := zMemStar.mpr (.inr (.inl rfl))
theorem z1_mem_zStar : (z1 : ZFCSet.{u}) ∈ zStar := zMemStar.mpr (.inr (.inr rfl))
theorem z2_mem_zStar : (z2 : ZFCSet.{u}) ∈ zStar := zMemStar.mpr (.inl rfl)

theorem z0_ne_z1 : (z0 : ZFCSet.{u}) ≠ z1 := (zSingleton_ne_zEmpty z0).symm
theorem z0_ne_z2 : (z0 : ZFCSet.{u}) ≠ z2 := (zSingleton_ne_zEmpty z1).symm
theorem z1_ne_z2 : (z1 : ZFCSet.{u}) ≠ z2 := fun h => z0_ne_z1 (zSingleton_inj.mp h)

theorem zStar_ne_zEmpty : (zStar : ZFCSet.{u}) ≠ zEmpty := fun h =>
  zNotMemEmpty z0 (h ▸ z0_mem_zStar)

theorem zSingleton_ne_zStar (a : ZFCSet.{u}) : zSingleton a ≠ zStar := fun h => by
  have h0 : z0 = a := zMemSingleton.mp (h.symm ▸ z0_mem_zStar)
  have h1 : z1 = a := zMemSingleton.mp (h.symm ▸ z1_mem_zStar)
  exact z0_ne_z1 (h0.trans h1.symm)

theorem zUpair_ne_zStar (a b : ZFCSet.{u}) : zUpair a b ≠ zStar := fun h => by
  have h0 := zMemUpair.mp (h.symm ▸ z0_mem_zStar)
  have h1 := zMemUpair.mp (h.symm ▸ z1_mem_zStar)
  have h2 := zMemUpair.mp (h.symm ▸ z2_mem_zStar)
  cases h0 with
  | inl h0a =>
    cases h1 with
    | inl h1a => exact z0_ne_z1 (h0a.trans h1a.symm)
    | inr h1b =>
      cases h2 with
      | inl h2a => exact z0_ne_z2 (h0a.trans h2a.symm)
      | inr h2b => exact z1_ne_z2 (h1b.trans h2b.symm)
  | inr h0b =>
    cases h1 with
    | inl h1a =>
      cases h2 with
      | inl h2a => exact z1_ne_z2 (h1a.trans h2a.symm)
      | inr h2b => exact z0_ne_z2 (h0b.trans h2b.symm)
    | inr h1b => exact z0_ne_z1 (h0b.trans h1b.symm)

theorem zPair_ne_zStar (a b : ZFCSet.{u}) : zPair a b ≠ zStar :=
  zUpair_ne_zStar _ _

theorem zTag_ne_zStar (k : Nat) (x : ZFCSet.{u}) : zTag k x ≠ zStar :=
  zPair_ne_zStar _ _

theorem zMemProp {x : ZFCSet.{u}} {P : Prop} : x ∈ zProp P ↔ x = zStar ∧ P := by
  rw [zProp, zMemCollect]
  exact ⟨fun ⟨h, hx⟩ => ⟨hx, h.down.down⟩, fun ⟨hx, hp⟩ => ⟨⟨⟨hp⟩⟩, hx⟩⟩

theorem zProp_false : (zProp False : ZFCSet.{u}) = zEmpty :=
  zMemExt (fun _ => ⟨fun h => (zMemProp.mp h).2.elim, fun h => (zNotMemEmpty _ h).elim⟩)

theorem zProp_true : (zProp True : ZFCSet.{u}) = zTrue := by
  apply zMemExt
  intro x
  rw [zMemProp, zTrue, zMemSingleton]
  exact ⟨fun h => h.1, fun h => ⟨h, True.intro⟩⟩

theorem zProp_eq_iff {P Q : Prop} : (zProp P : ZFCSet.{u}) = zProp Q ↔ (P ↔ Q) := by
  constructor
  · intro h
    exact ⟨fun hp => (zMemProp.mp (h ▸ zMemProp.mpr ⟨rfl, hp⟩)).2,
      fun hq => (zMemProp.mp (h.symm ▸ zMemProp.mpr ⟨rfl, hq⟩)).2⟩
  · intro hpq
    apply zMemExt
    intro x
    rw [zMemProp, zMemProp]
    exact ⟨fun ⟨hx, hp⟩ => ⟨hx, hpq.mp hp⟩, fun ⟨hx, hq⟩ => ⟨hx, hpq.mpr hq⟩⟩

theorem zMemPropU {X : ZFCSet.{u}} : X ∈ zPropU ↔ X = zEmpty ∨ X = zTrue :=
  zMemUpair

theorem zEmpty_mem_zPropU : (zEmpty : ZFCSet.{u}) ∈ zPropU := zMemPropU.mpr (.inl rfl)
theorem zTrue_mem_zPropU : (zTrue : ZFCSet.{u}) ∈ zPropU := zMemPropU.mpr (.inr rfl)

theorem zProp_mem_zPropU (P : Prop) : (zProp P : ZFCSet.{u}) ∈ zPropU := by
  cases Classical.em P with
  | inl hp =>
    have h : (zProp P : ZFCSet.{u}) = zTrue :=
      (zProp_eq_iff.mpr ⟨fun _ => True.intro, fun _ => hp⟩).trans zProp_true
    exact h ▸ zTrue_mem_zPropU
  | inr hnp =>
    have h : (zProp P : ZFCSet.{u}) = zEmpty :=
      (zProp_eq_iff.mpr ⟨hnp, False.elim⟩).trans zProp_false
    exact h ▸ zEmpty_mem_zPropU

theorem zMemPropUEqStar {X x : ZFCSet.{u}} (hX : X ∈ zPropU) (hx : x ∈ X) : x = zStar := by
  cases zMemPropU.mp hX with
  | inl h0 => exact (zNotMemEmpty x (h0 ▸ hx)).elim
  | inr h1 =>
    rw [h1, zTrue, zMemSingleton] at hx
    exact hx

theorem zMemPropUInhabitedEqTrue {X x : ZFCSet.{u}} (hX : X ∈ zPropU) (hx : x ∈ X) :
    X = zTrue := by
  cases zMemPropU.mp hX with
  | inl h0 => exact (zNotMemEmpty x (h0 ▸ hx)).elim
  | inr h1 => exact h1

theorem zStar_mem_of_zPropU_inhabited {X x : ZFCSet.{u}} (hX : X ∈ zPropU) (hx : x ∈ X) :
    zStar ∈ X := by
  rw [zMemPropUInhabitedEqTrue hX hx]
  exact zMemSingleton.mpr rfl

theorem zLift_zStar : zLift (zStar.{u}) = zStar.{u + 1} := by
  unfold zStar z2 z1 z0
  rw [zLift_zInsert, zLift_zSingleton, zLift_zSingleton, zLift_zUpair, zLift_zSingleton, zLift_zEmpty]

theorem zLift_zTrue : zLift (zTrue.{u}) = zTrue.{u + 1} := by
  unfold zTrue
  rw [zLift_zSingleton, zLift_zStar]

theorem zLift_zPropU : zLift (zPropU.{u}) = zPropU.{u + 1} := by
  unfold zPropU
  rw [zLift_zUpair, zLift_zEmpty, zLift_zTrue]

theorem zLift_zProp (P : Prop) : zLift (zProp.{u} P) = zProp.{u + 1} P := by
  apply zMemExt
  intro z
  rw [zMemLiftIff, zMemProp]
  constructor
  · intro ⟨x, hx, hzx⟩
    subst hzx
    obtain ⟨hxStar, hp⟩ := zMemProp.mp hx
    subst hxStar
    exact ⟨zLift_zStar, hp⟩
  · intro ⟨hzStar, hp⟩
    subst hzStar
    exact ⟨zStar, zMemProp.mpr ⟨rfl, hp⟩, zLift_zStar.symm⟩

/-- Universe of all `ZFCSet.{u}`-small sets inside `ZFCSet.{u + 1}`. -/
def zTypeU : ZFCSet.{u + 1} := zMk AczelV.typeU.{u}

theorem zMemTypeUIff {x : ZFCSet.{u + 1}} : x ∈ zTypeU ↔ ∃ a : ZFCSet.{u}, x = zLift a := by
  induction x using Quot.ind with
  | _ b =>
    change AczelV.mem b AczelV.typeU ↔ ∃ a : ZFCSet.{u}, zMk b = zLift a
    rw [AczelV.memTypeUIff]
    constructor
    · intro ⟨a, ha⟩; exact ⟨zMk a, zMk_sound ha⟩
    · intro ⟨a, ha⟩
      induction a using Quot.ind with
      | _ a₀ => exact ⟨a₀, zMk_exact ha⟩

theorem zLift_mem_zTypeU (a : ZFCSet.{u}) : zLift a ∈ zTypeU :=
  zMemTypeUIff.mpr ⟨a, rfl⟩

theorem zTypeU_trans {x y : ZFCSet.{u + 1}} (hxy : x ∈ y) (hy : y ∈ zTypeU) : x ∈ zTypeU := by
  obtain ⟨b, hb⟩ := zMemTypeUIff.mp hy
  subst hb
  obtain ⟨a, _, hx⟩ := zMemLiftIff.mp hxy
  subst hx
  exact zLift_mem_zTypeU a

theorem zCollect_mem_zTypeU {I : Type u} {f : I → ZFCSet.{u + 1}}
    (hf : ∀ i, f i ∈ zTypeU) :
    zCollect (ULift.{u + 1, u} I) (fun i => f i.down) ∈ zTypeU := by
  let g : I → ZFCSet.{u} := fun i => Classical.choose (zMemTypeUIff.mp (hf i))
  have hg : ∀ i, f i = zLift (g i) := fun i => Classical.choose_spec (zMemTypeUIff.mp (hf i))
  refine zMemTypeUIff.mpr ⟨zCollect I g, ?_⟩
  rw [zLift_zCollect]
  apply zMemExt
  intro z
  rw [zMemCollect, zMemCollect]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.trans (hg i.down)⟩, fun ⟨i, h⟩ => ⟨i, h.trans (hg i.down).symm⟩⟩

/-! ### Bounded Cumulative Tower `zU 0 ∈ zU 1 ∈ zU 2 ∈ zU 3 ∈ zU 4 ∈ zU 5` inside `ZFCSet.{5}` -/

/-- Level-0 universe (`Prop`) in `ZFCSet.{5}`. -/
noncomputable def zU0 : ZFCSet.{5} := zPropU.{5}

/-- Level-1 universe (`AczelV.{0}`-small sets) in `ZFCSet.{5}`. -/
def zU1 : ZFCSet.{5} := zLift (zLift (zLift (zLift zTypeU.{0})))

/-- Level-2 universe (`AczelV.{1}`-small sets) in `ZFCSet.{5}`. -/
def zU2 : ZFCSet.{5} := zLift (zLift (zLift zTypeU.{1}))

/-- Level-3 universe (`AczelV.{2}`-small sets) in `ZFCSet.{5}`. -/
def zU3 : ZFCSet.{5} := zLift (zLift zTypeU.{2})

/-- Level-4 universe (`AczelV.{3}`-small sets) in `ZFCSet.{5}`. -/
def zU4 : ZFCSet.{5} := zLift zTypeU.{3}

/-- Level-5 universe (`AczelV.{4}`-small sets) in `ZFCSet.{5}`. -/
def zU5 : ZFCSet.{5} := zTypeU.{4}

/-- Bounded cumulative universe tower indexed by `Nat` (clamped at level `5`). -/
noncomputable def zU : Nat → ZFCSet.{5}
  | 0 => zU0
  | 1 => zU1
  | 2 => zU2
  | 3 => zU3
  | 4 => zU4
  | _ + 5 => zU5

/-- Bounded cumulative universe tower indexed by `Fin 6`. -/
noncomputable abbrev zUFin (i : Fin 6) : ZFCSet.{5} := zU i.val

theorem zU_zero : zU 0 = zPropU := rfl

theorem zMemU1Iff {x : ZFCSet.{5}} :
    x ∈ zU 1 ↔ ∃ a : ZFCSet.{0}, x = zLift (zLift (zLift (zLift (zLift a)))) := by
  change x ∈ zLift (zLift (zLift (zLift zTypeU.{0}))) ↔ _
  rw [zMemLiftIff]
  constructor
  · intro ⟨y₁, hy₁, h1⟩; subst h1
    obtain ⟨y₂, hy₂, h2⟩ := zMemLiftIff.mp hy₁; subst h2
    obtain ⟨y₃, hy₃, h3⟩ := zMemLiftIff.mp hy₂; subst h3
    obtain ⟨y₄, hy₄, h4⟩ := zMemLiftIff.mp hy₃; subst h4
    obtain ⟨a, h5⟩ := zMemTypeUIff.mp hy₄; subst h5
    exact ⟨a, rfl⟩
  · intro ⟨a, ha⟩; subst ha
    exact ⟨_, zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_zTypeU a))), rfl⟩

theorem zMemU2Iff {x : ZFCSet.{5}} :
    x ∈ zU 2 ↔ ∃ a : ZFCSet.{1}, x = zLift (zLift (zLift (zLift a))) := by
  change x ∈ zLift (zLift (zLift zTypeU.{1})) ↔ _
  rw [zMemLiftIff]
  constructor
  · intro ⟨y₁, hy₁, h1⟩; subst h1
    obtain ⟨y₂, hy₂, h2⟩ := zMemLiftIff.mp hy₁; subst h2
    obtain ⟨y₃, hy₃, h3⟩ := zMemLiftIff.mp hy₂; subst h3
    obtain ⟨a, h4⟩ := zMemTypeUIff.mp hy₃; subst h4
    exact ⟨a, rfl⟩
  · intro ⟨a, ha⟩; subst ha
    exact ⟨_, zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_zTypeU a)), rfl⟩

theorem zMemU3Iff {x : ZFCSet.{5}} :
    x ∈ zU 3 ↔ ∃ a : ZFCSet.{2}, x = zLift (zLift (zLift a)) := by
  change x ∈ zLift (zLift zTypeU.{2}) ↔ _
  rw [zMemLiftIff]
  constructor
  · intro ⟨y₁, hy₁, h1⟩; subst h1
    obtain ⟨y₂, hy₂, h2⟩ := zMemLiftIff.mp hy₁; subst h2
    obtain ⟨a, h3⟩ := zMemTypeUIff.mp hy₂; subst h3
    exact ⟨a, rfl⟩
  · intro ⟨a, ha⟩; subst ha
    exact ⟨_, zLift_mem_iff.mpr (zLift_mem_zTypeU a), rfl⟩

theorem zMemU4Iff {x : ZFCSet.{5}} :
    x ∈ zU 4 ↔ ∃ a : ZFCSet.{3}, x = zLift (zLift a) := by
  change x ∈ zLift zTypeU.{3} ↔ _
  rw [zMemLiftIff]
  constructor
  · intro ⟨y, hy, hxy⟩; subst hxy
    obtain ⟨a, hya⟩ := zMemTypeUIff.mp hy; subst hya
    exact ⟨a, rfl⟩
  · intro ⟨a, ha⟩; subst ha
    exact ⟨zLift a, zLift_mem_zTypeU a, rfl⟩

theorem zMemU5Iff {x : ZFCSet.{5}} :
    x ∈ zU 5 ↔ ∃ a : ZFCSet.{4}, x = zLift a :=
  zMemTypeUIff

theorem zU0_mem_zU1 : zU 0 ∈ zU 1 := by
  refine zMemU1Iff.mpr ⟨zPropU.{0}, ?_⟩
  rw [zLift_zPropU, zLift_zPropU, zLift_zPropU, zLift_zPropU, zLift_zPropU]
  rfl

theorem zU1_mem_zU2 : zU 1 ∈ zU 2 :=
  zMemU2Iff.mpr ⟨zTypeU.{0}, rfl⟩

theorem zU2_mem_zU3 : zU 2 ∈ zU 3 :=
  zMemU3Iff.mpr ⟨zTypeU.{1}, rfl⟩

theorem zU3_mem_zU4 : zU 3 ∈ zU 4 :=
  zMemU4Iff.mpr ⟨zTypeU.{2}, rfl⟩

theorem zU4_mem_zU5 : zU 4 ∈ zU 5 :=
  zMemU5Iff.mpr ⟨zTypeU.{3}, rfl⟩

theorem zU_mem_succ {n : Nat} (hn : n ≤ 4) : zU n ∈ zU (n + 1) := by
  match n with
  | 0 => exact zU0_mem_zU1
  | 1 => exact zU1_mem_zU2
  | 2 => exact zU2_mem_zU3
  | 3 => exact zU3_mem_zU4
  | 4 => exact zU4_mem_zU5
  | k + 5 =>
    exact (Nat.not_succ_le_zero k
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn))))).elim

theorem zU0_sub_zU1 {x : ZFCSet.{5}} (hx : x ∈ zU 0) : x ∈ zU 1 := by
  cases zMemPropU.mp hx with
  | inl h0 =>
    rw [h0]
    exact zMemU1Iff.mpr ⟨zEmpty.{0}, by rw [zLift_zEmpty, zLift_zEmpty, zLift_zEmpty, zLift_zEmpty, zLift_zEmpty]⟩
  | inr h1 =>
    rw [h1]
    exact zMemU1Iff.mpr ⟨zTrue.{0}, by rw [zLift_zTrue, zLift_zTrue, zLift_zTrue, zLift_zTrue, zLift_zTrue]⟩

theorem zU1_sub_zU2 {x : ZFCSet.{5}} (hx : x ∈ zU 1) : x ∈ zU 2 := by
  obtain ⟨a, ha⟩ := zMemU1Iff.mp hx; subst ha
  exact zMemU2Iff.mpr ⟨zLift a, rfl⟩

theorem zU2_sub_zU3 {x : ZFCSet.{5}} (hx : x ∈ zU 2) : x ∈ zU 3 := by
  obtain ⟨a, ha⟩ := zMemU2Iff.mp hx; subst ha
  exact zMemU3Iff.mpr ⟨zLift a, rfl⟩

theorem zU3_sub_zU4 {x : ZFCSet.{5}} (hx : x ∈ zU 3) : x ∈ zU 4 := by
  obtain ⟨a, ha⟩ := zMemU3Iff.mp hx; subst ha
  exact zMemU4Iff.mpr ⟨zLift a, rfl⟩

theorem zU4_sub_zU5 {x : ZFCSet.{5}} (hx : x ∈ zU 4) : x ∈ zU 5 := by
  obtain ⟨a, ha⟩ := zMemU4Iff.mp hx; subst ha
  exact zMemU5Iff.mpr ⟨zLift a, rfl⟩

theorem zU_cumul {m n : Nat} (hmn : m ≤ n) {x : ZFCSet.{5}} (hx : x ∈ zU m) : x ∈ zU n := by
  induction hmn with
  | refl => exact hx
  | @step k _ ih =>
    match k with
    | 0 => exact zU0_sub_zU1 ih
    | 1 => exact zU1_sub_zU2 ih
    | 2 => exact zU2_sub_zU3 ih
    | 3 => exact zU3_sub_zU4 ih
    | 4 => exact zU4_sub_zU5 ih
    | _ + 5 => exact ih

theorem zU_trans {n : Nat} (hn : 1 ≤ n) {x y : ZFCSet.{5}} (hxy : x ∈ y) (hy : y ∈ zU n) :
    x ∈ zU n := by
  match n with
  | 0 => exact (Nat.not_succ_le_zero 0 hn).elim
  | 1 =>
    obtain ⟨b, hb⟩ := zMemU1Iff.mp hy; subst hb
    obtain ⟨y₁, hy₁, h1⟩ := zMemLiftIff.mp hxy; subst h1
    obtain ⟨y₂, hy₂, h2⟩ := zMemLiftIff.mp hy₁; subst h2
    obtain ⟨y₃, hy₃, h3⟩ := zMemLiftIff.mp hy₂; subst h3
    obtain ⟨y₄, hy₄, h4⟩ := zMemLiftIff.mp hy₃; subst h4
    obtain ⟨a, _, h5⟩ := zMemLiftIff.mp hy₄; subst h5
    exact zMemU1Iff.mpr ⟨a, rfl⟩
  | 2 =>
    obtain ⟨b, hb⟩ := zMemU2Iff.mp hy; subst hb
    obtain ⟨y₁, hy₁, h1⟩ := zMemLiftIff.mp hxy; subst h1
    obtain ⟨y₂, hy₂, h2⟩ := zMemLiftIff.mp hy₁; subst h2
    obtain ⟨y₃, hy₃, h3⟩ := zMemLiftIff.mp hy₂; subst h3
    obtain ⟨a, _, h4⟩ := zMemLiftIff.mp hy₃; subst h4
    exact zMemU2Iff.mpr ⟨a, rfl⟩
  | 3 =>
    obtain ⟨b, hb⟩ := zMemU3Iff.mp hy; subst hb
    obtain ⟨y₁, hy₁, h1⟩ := zMemLiftIff.mp hxy; subst h1
    obtain ⟨y₂, hy₂, h2⟩ := zMemLiftIff.mp hy₁; subst h2
    obtain ⟨a, _, h3⟩ := zMemLiftIff.mp hy₂; subst h3
    exact zMemU3Iff.mpr ⟨a, rfl⟩
  | 4 =>
    obtain ⟨b, hb⟩ := zMemU4Iff.mp hy; subst hb
    obtain ⟨y₁, hy₁, h1⟩ := zMemLiftIff.mp hxy; subst h1
    obtain ⟨a, _, h2⟩ := zMemLiftIff.mp hy₁; subst h2
    exact zMemU4Iff.mpr ⟨a, rfl⟩
  | _ + 5 =>
    exact zTypeU_trans hxy hy

theorem zEmpty_mem_zU (n : Nat) : (zEmpty : ZFCSet.{5}) ∈ zU n :=
  zU_cumul (Nat.zero_le n) zEmpty_mem_zPropU

theorem zTrue_mem_zU (n : Nat) : (zTrue : ZFCSet.{5}) ∈ zU n :=
  zU_cumul (Nat.zero_le n) zTrue_mem_zPropU

theorem zProp_mem_zU (n : Nat) (P : Prop) : (zProp P : ZFCSet.{5}) ∈ zU n :=
  zU_cumul (Nat.zero_le n) (zProp_mem_zPropU P)

theorem zStar_mem_zU {n : Nat} (hn : 1 ≤ n) : (zStar : ZFCSet.{5}) ∈ zU n :=
  zU_cumul hn (zMemU1Iff.mpr ⟨zStar.{0}, by rw [zLift_zStar, zLift_zStar, zLift_zStar, zLift_zStar, zLift_zStar]⟩)

theorem zNat_mem_zU {n : Nat} (hn : 1 ≤ n) (k : Nat) : (zNat k : ZFCSet.{5}) ∈ zU n :=
  zU_cumul hn (zMemU1Iff.mpr ⟨zNat.{0} k, by rw [zLift_zNat, zLift_zNat, zLift_zNat, zLift_zNat, zLift_zNat]⟩)

theorem zSingleton_mem_zU {n : Nat} (hn : 1 ≤ n) {x : ZFCSet.{5}} (hx : x ∈ zU n) :
    zSingleton x ∈ zU n := by
  match n with
  | 0 => exact (Nat.not_succ_le_zero 0 hn).elim
  | 1 =>
    obtain ⟨a, ha⟩ := zMemU1Iff.mp hx; subst ha
    exact zMemU1Iff.mpr ⟨zSingleton a, by rw [zLift_zSingleton, zLift_zSingleton, zLift_zSingleton, zLift_zSingleton, zLift_zSingleton]⟩
  | 2 =>
    obtain ⟨a, ha⟩ := zMemU2Iff.mp hx; subst ha
    exact zMemU2Iff.mpr ⟨zSingleton a, by rw [zLift_zSingleton, zLift_zSingleton, zLift_zSingleton, zLift_zSingleton]⟩
  | 3 =>
    obtain ⟨a, ha⟩ := zMemU3Iff.mp hx; subst ha
    exact zMemU3Iff.mpr ⟨zSingleton a, by rw [zLift_zSingleton, zLift_zSingleton, zLift_zSingleton]⟩
  | 4 =>
    obtain ⟨a, ha⟩ := zMemU4Iff.mp hx; subst ha
    exact zMemU4Iff.mpr ⟨zSingleton a, by rw [zLift_zSingleton, zLift_zSingleton]⟩
  | _ + 5 =>
    obtain ⟨a, ha⟩ := zMemU5Iff.mp hx; subst ha
    exact zMemU5Iff.mpr ⟨zSingleton a, by rw [zLift_zSingleton]⟩

theorem zUpair_mem_zU {n : Nat} (hn : 1 ≤ n) {x y : ZFCSet.{5}}
    (hx : x ∈ zU n) (hy : y ∈ zU n) : zUpair x y ∈ zU n := by
  match n with
  | 0 => exact (Nat.not_succ_le_zero 0 hn).elim
  | 1 =>
    obtain ⟨a, ha⟩ := zMemU1Iff.mp hx; subst ha
    obtain ⟨b, hb⟩ := zMemU1Iff.mp hy; subst hb
    exact zMemU1Iff.mpr ⟨zUpair a b, by rw [zLift_zUpair, zLift_zUpair, zLift_zUpair, zLift_zUpair, zLift_zUpair]⟩
  | 2 =>
    obtain ⟨a, ha⟩ := zMemU2Iff.mp hx; subst ha
    obtain ⟨b, hb⟩ := zMemU2Iff.mp hy; subst hb
    exact zMemU2Iff.mpr ⟨zUpair a b, by rw [zLift_zUpair, zLift_zUpair, zLift_zUpair, zLift_zUpair]⟩
  | 3 =>
    obtain ⟨a, ha⟩ := zMemU3Iff.mp hx; subst ha
    obtain ⟨b, hb⟩ := zMemU3Iff.mp hy; subst hb
    exact zMemU3Iff.mpr ⟨zUpair a b, by rw [zLift_zUpair, zLift_zUpair, zLift_zUpair]⟩
  | 4 =>
    obtain ⟨a, ha⟩ := zMemU4Iff.mp hx; subst ha
    obtain ⟨b, hb⟩ := zMemU4Iff.mp hy; subst hb
    exact zMemU4Iff.mpr ⟨zUpair a b, by rw [zLift_zUpair, zLift_zUpair]⟩
  | _ + 5 =>
    obtain ⟨a, ha⟩ := zMemU5Iff.mp hx; subst ha
    obtain ⟨b, hb⟩ := zMemU5Iff.mp hy; subst hb
    exact zMemU5Iff.mpr ⟨zUpair a b, by rw [zLift_zUpair]⟩

theorem zPair_mem_zU {n : Nat} (hn : 1 ≤ n) {x y : ZFCSet.{5}}
    (hx : x ∈ zU n) (hy : y ∈ zU n) : zPair x y ∈ zU n :=
  zUpair_mem_zU hn (zSingleton_mem_zU hn hx) (zUpair_mem_zU hn hx hy)

theorem zUnion_mem_zU {n : Nat} (hn : 1 ≤ n) {x : ZFCSet.{5}} (hx : x ∈ zU n) :
    zUnion x ∈ zU n := by
  match n with
  | 0 => exact (Nat.not_succ_le_zero 0 hn).elim
  | 1 =>
    obtain ⟨a, ha⟩ := zMemU1Iff.mp hx; subst ha
    exact zMemU1Iff.mpr ⟨zUnion a, by rw [zLift_zUnion, zLift_zUnion, zLift_zUnion, zLift_zUnion, zLift_zUnion]⟩
  | 2 =>
    obtain ⟨a, ha⟩ := zMemU2Iff.mp hx; subst ha
    exact zMemU2Iff.mpr ⟨zUnion a, by rw [zLift_zUnion, zLift_zUnion, zLift_zUnion, zLift_zUnion]⟩
  | 3 =>
    obtain ⟨a, ha⟩ := zMemU3Iff.mp hx; subst ha
    exact zMemU3Iff.mpr ⟨zUnion a, by rw [zLift_zUnion, zLift_zUnion, zLift_zUnion]⟩
  | 4 =>
    obtain ⟨a, ha⟩ := zMemU4Iff.mp hx; subst ha
    exact zMemU4Iff.mpr ⟨zUnion a, by rw [zLift_zUnion, zLift_zUnion]⟩
  | _ + 5 =>
    obtain ⟨a, ha⟩ := zMemU5Iff.mp hx; subst ha
    exact zMemU5Iff.mpr ⟨zUnion a, by rw [zLift_zUnion]⟩

theorem zInsert_mem_zU {n : Nat} (hn : 1 ≤ n) {x y : ZFCSet.{5}}
    (hx : x ∈ zU n) (hy : y ∈ zU n) : zInsert x y ∈ zU n :=
  zUnion_mem_zU hn (zUpair_mem_zU hn (zSingleton_mem_zU hn hx) hy)

theorem zSep_mem_zU {n : Nat} (hn : 1 ≤ n) {s : ZFCSet.{5}} (hs : s ∈ zU n)
    (P : ZFCSet.{5} → Prop) : zSep s P ∈ zU n := by
  match n with
  | 0 => exact (Nat.not_succ_le_zero 0 hn).elim
  | 1 =>
    obtain ⟨a, ha⟩ := zMemU1Iff.mp hs; subst ha
    refine zMemU1Iff.mpr ⟨zSep a (fun x => P (zLift (zLift (zLift (zLift (zLift x)))))), ?_⟩
    have h1 := zLift_zSep a (fun x => P (zLift (zLift (zLift (zLift x)))))
    have h2 := zLift_zSep (zLift a) (fun x => P (zLift (zLift (zLift x))))
    have h3 := zLift_zSep (zLift (zLift a)) (fun x => P (zLift (zLift x)))
    have h4 := zLift_zSep (zLift (zLift (zLift a))) (fun x => P (zLift x))
    have h5 := zLift_zSep (zLift (zLift (zLift (zLift a)))) P
    rw [h1, h2, h3, h4, h5]
  | 2 =>
    obtain ⟨a, ha⟩ := zMemU2Iff.mp hs; subst ha
    refine zMemU2Iff.mpr ⟨zSep a (fun x => P (zLift (zLift (zLift (zLift x))))), ?_⟩
    have h1 := zLift_zSep a (fun x => P (zLift (zLift (zLift x))))
    have h2 := zLift_zSep (zLift a) (fun x => P (zLift (zLift x)))
    have h3 := zLift_zSep (zLift (zLift a)) (fun x => P (zLift x))
    have h4 := zLift_zSep (zLift (zLift (zLift a))) P
    rw [h1, h2, h3, h4]
  | 3 =>
    obtain ⟨a, ha⟩ := zMemU3Iff.mp hs; subst ha
    refine zMemU3Iff.mpr ⟨zSep a (fun x => P (zLift (zLift (zLift x)))), ?_⟩
    have h1 := zLift_zSep a (fun x => P (zLift (zLift x)))
    have h2 := zLift_zSep (zLift a) (fun x => P (zLift x))
    have h3 := zLift_zSep (zLift (zLift a)) P
    rw [h1, h2, h3]
  | 4 =>
    obtain ⟨a, ha⟩ := zMemU4Iff.mp hs; subst ha
    refine zMemU4Iff.mpr ⟨zSep a (fun x => P (zLift (zLift x))), ?_⟩
    have h1 := zLift_zSep a (fun x => P (zLift x))
    have h2 := zLift_zSep (zLift a) P
    rw [h1, h2]
  | _ + 5 =>
    obtain ⟨a, ha⟩ := zMemU5Iff.mp hs; subst ha
    exact zMemU5Iff.mpr ⟨zSep a (fun x => P (zLift x)), (zLift_zSep a P).symm⟩

theorem zTag_mem_zU {n : Nat} (hn : 1 ≤ n) (k : Nat) {x : ZFCSet.{5}} (hx : x ∈ zU n) :
    zTag k x ∈ zU n :=
  zPair_mem_zU hn (zNat_mem_zU hn k) hx

theorem zInl_mem_zU {n : Nat} (hn : 1 ≤ n) {x : ZFCSet.{5}} (hx : x ∈ zU n) :
    zInl x ∈ zU n :=
  zTag_mem_zU hn 0 hx

theorem zInr_mem_zU {n : Nat} (hn : 1 ≤ n) {x : ZFCSet.{5}} (hx : x ∈ zU n) :
    zInr x ∈ zU n :=
  zTag_mem_zU hn 1 hx

theorem zTuple_mem_zU {n : Nat} (hn : 1 ≤ n) {xs : List ZFCSet.{5}}
    (hxs : ∀ x, x ∈ xs → x ∈ zU n) : zTuple xs ∈ zU n := by
  induction xs with
  | nil => exact zEmpty_mem_zU n
  | cons x xs ih =>
    exact zPair_mem_zU hn (hxs x List.mem_cons_self)
      (ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)))

theorem zCollect_mem_zU1 {I : Type 0} {f : I → ZFCSet.{5}} (hf : ∀ i, f i ∈ zU 1) :
    zCollect (ULift.{5, 0} I) (fun i => f i.down) ∈ zU 1 := by
  let g : I → ZFCSet.{0} := fun i => Classical.choose (zMemU1Iff.mp (hf i))
  have hg : ∀ i, f i = zLift (zLift (zLift (zLift (zLift (g i))))) :=
    fun i => Classical.choose_spec (zMemU1Iff.mp (hf i))
  refine zMemU1Iff.mpr ⟨zCollect I g, ?_⟩
  rw [zLift_zCollect, zLift_zCollect, zLift_zCollect, zLift_zCollect, zLift_zCollect]
  apply zMemExt
  intro z
  rw [zMemCollect, zMemCollect]
  constructor
  · intro ⟨⟨i⟩, h⟩; exact ⟨⟨⟨⟨⟨⟨i⟩⟩⟩⟩⟩, h.trans (hg i)⟩
  · intro ⟨⟨⟨⟨⟨⟨i⟩⟩⟩⟩⟩, h⟩; exact ⟨⟨i⟩, h.trans (hg i).symm⟩

theorem zCollect_mem_zU2 {I : Type 1} {f : I → ZFCSet.{5}} (hf : ∀ i, f i ∈ zU 2) :
    zCollect (ULift.{5, 1} I) (fun i => f i.down) ∈ zU 2 := by
  let g : I → ZFCSet.{1} := fun i => Classical.choose (zMemU2Iff.mp (hf i))
  have hg : ∀ i, f i = zLift (zLift (zLift (zLift (g i)))) :=
    fun i => Classical.choose_spec (zMemU2Iff.mp (hf i))
  refine zMemU2Iff.mpr ⟨zCollect I g, ?_⟩
  rw [zLift_zCollect, zLift_zCollect, zLift_zCollect, zLift_zCollect]
  apply zMemExt
  intro z
  rw [zMemCollect, zMemCollect]
  constructor
  · intro ⟨⟨i⟩, h⟩; exact ⟨⟨⟨⟨⟨i⟩⟩⟩⟩, h.trans (hg i)⟩
  · intro ⟨⟨⟨⟨⟨i⟩⟩⟩⟩, h⟩; exact ⟨⟨i⟩, h.trans (hg i).symm⟩

theorem zCollect_mem_zU3 {I : Type 2} {f : I → ZFCSet.{5}} (hf : ∀ i, f i ∈ zU 3) :
    zCollect (ULift.{5, 2} I) (fun i => f i.down) ∈ zU 3 := by
  let g : I → ZFCSet.{2} := fun i => Classical.choose (zMemU3Iff.mp (hf i))
  have hg : ∀ i, f i = zLift (zLift (zLift (g i))) :=
    fun i => Classical.choose_spec (zMemU3Iff.mp (hf i))
  refine zMemU3Iff.mpr ⟨zCollect I g, ?_⟩
  rw [zLift_zCollect, zLift_zCollect, zLift_zCollect]
  apply zMemExt
  intro z
  rw [zMemCollect, zMemCollect]
  constructor
  · intro ⟨⟨i⟩, h⟩; exact ⟨⟨⟨⟨i⟩⟩⟩, h.trans (hg i)⟩
  · intro ⟨⟨⟨⟨i⟩⟩⟩, h⟩; exact ⟨⟨i⟩, h.trans (hg i).symm⟩

theorem zCollect_mem_zU4 {I : Type 3} {f : I → ZFCSet.{5}} (hf : ∀ i, f i ∈ zU 4) :
    zCollect (ULift.{5, 3} I) (fun i => f i.down) ∈ zU 4 := by
  let g : I → ZFCSet.{3} := fun i => Classical.choose (zMemU4Iff.mp (hf i))
  have hg : ∀ i, f i = zLift (zLift (g i)) :=
    fun i => Classical.choose_spec (zMemU4Iff.mp (hf i))
  refine zMemU4Iff.mpr ⟨zCollect I g, ?_⟩
  rw [zLift_zCollect, zLift_zCollect]
  apply zMemExt
  intro z
  rw [zMemCollect, zMemCollect]
  constructor
  · intro ⟨⟨i⟩, h⟩; exact ⟨⟨⟨i⟩⟩, h.trans (hg i)⟩
  · intro ⟨⟨⟨i⟩⟩, h⟩; exact ⟨⟨i⟩, h.trans (hg i).symm⟩

theorem zCollect_mem_zU5 {I : Type 4} {f : I → ZFCSet.{5}} (hf : ∀ i, f i ∈ zU 5) :
    zCollect (ULift.{5, 4} I) (fun i => f i.down) ∈ zU 5 :=
  zCollect_mem_zTypeU hf

theorem zReplace_mem_zU {n : Nat} (hn : 1 ≤ n) {s : ZFCSet.{5}} {f : ZFCSet.{5} → ZFCSet.{5}}
    (hs : s ∈ zU n) (hf : ∀ x, x ∈ s → f x ∈ zU n) : zReplace s f ∈ zU n := by
  match n with
  | 0 => exact (Nat.not_succ_le_zero 0 hn).elim
  | 1 =>
    obtain ⟨a, ha⟩ := zMemU1Iff.mp hs; subst ha
    have heq : zReplace (zLift (zLift (zLift (zLift (zLift a))))) f =
        zCollect (ULift.{5, 0} a.Idx)
          (fun i => f (zLift (zLift (zLift (zLift (zLift (a.elem i.down))))))) := by
      apply zMemExt; intro y; rw [zMemReplace, zMemCollect]
      constructor
      · intro ⟨x, hx, hy⟩; subst hy
        obtain ⟨x₄, hx₄, h1⟩ := zMemLiftIff.mp hx; subst h1
        obtain ⟨x₃, hx₃, h2⟩ := zMemLiftIff.mp hx₄; subst h2
        obtain ⟨x₂, hx₂, h3⟩ := zMemLiftIff.mp hx₃; subst h3
        obtain ⟨x₁, hx₁, h4⟩ := zMemLiftIff.mp hx₂; subst h4
        obtain ⟨x₀, hx₀, h5⟩ := zMemLiftIff.mp hx₁; subst h5
        obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
        exact ⟨⟨i⟩, rfl⟩
      · intro ⟨⟨i⟩, hy⟩; subst hy
        exact ⟨_, zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr
          (zLift_mem_iff.mpr (zLift_mem_iff.mpr (a.elemMem i))))), rfl⟩
    rw [heq]
    exact zCollect_mem_zU1 (fun i =>
      hf _ (zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr
        (zLift_mem_iff.mpr (zLift_mem_iff.mpr (a.elemMem i)))))))
  | 2 =>
    obtain ⟨a, ha⟩ := zMemU2Iff.mp hs; subst ha
    have heq : zReplace (zLift (zLift (zLift (zLift a)))) f =
        zCollect (ULift.{5, 1} a.Idx)
          (fun i => f (zLift (zLift (zLift (zLift (a.elem i.down)))))) := by
      apply zMemExt; intro y; rw [zMemReplace, zMemCollect]
      constructor
      · intro ⟨x, hx, hy⟩; subst hy
        obtain ⟨x₃, hx₃, h1⟩ := zMemLiftIff.mp hx; subst h1
        obtain ⟨x₂, hx₂, h2⟩ := zMemLiftIff.mp hx₃; subst h2
        obtain ⟨x₁, hx₁, h3⟩ := zMemLiftIff.mp hx₂; subst h3
        obtain ⟨x₀, hx₀, h4⟩ := zMemLiftIff.mp hx₁; subst h4
        obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
        exact ⟨⟨i⟩, rfl⟩
      · intro ⟨⟨i⟩, hy⟩; subst hy
        exact ⟨_, zLift_mem_iff.mpr (zLift_mem_iff.mpr
          (zLift_mem_iff.mpr (zLift_mem_iff.mpr (a.elemMem i)))), rfl⟩
    rw [heq]
    exact zCollect_mem_zU2 (fun i =>
      hf _ (zLift_mem_iff.mpr (zLift_mem_iff.mpr
        (zLift_mem_iff.mpr (zLift_mem_iff.mpr (a.elemMem i))))))
  | 3 =>
    obtain ⟨a, ha⟩ := zMemU3Iff.mp hs; subst ha
    have heq : zReplace (zLift (zLift (zLift a))) f =
        zCollect (ULift.{5, 2} a.Idx)
          (fun i => f (zLift (zLift (zLift (a.elem i.down))))) := by
      apply zMemExt; intro y; rw [zMemReplace, zMemCollect]
      constructor
      · intro ⟨x, hx, hy⟩; subst hy
        obtain ⟨x₂, hx₂, h1⟩ := zMemLiftIff.mp hx; subst h1
        obtain ⟨x₁, hx₁, h2⟩ := zMemLiftIff.mp hx₂; subst h2
        obtain ⟨x₀, hx₀, h3⟩ := zMemLiftIff.mp hx₁; subst h3
        obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
        exact ⟨⟨i⟩, rfl⟩
      · intro ⟨⟨i⟩, hy⟩; subst hy
        exact ⟨_, zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr (a.elemMem i))), rfl⟩
    rw [heq]
    exact zCollect_mem_zU3 (fun i =>
      hf _ (zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr (a.elemMem i)))))
  | 4 =>
    obtain ⟨a, ha⟩ := zMemU4Iff.mp hs; subst ha
    have heq : zReplace (zLift (zLift a)) f =
        zCollect (ULift.{5, 3} a.Idx) (fun i => f (zLift (zLift (a.elem i.down)))) := by
      apply zMemExt; intro y; rw [zMemReplace, zMemCollect]
      constructor
      · intro ⟨x, hx, hy⟩; subst hy
        obtain ⟨x₁, hx₁, h1⟩ := zMemLiftIff.mp hx; subst h1
        obtain ⟨x₀, hx₀, h2⟩ := zMemLiftIff.mp hx₁; subst h2
        obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
        exact ⟨⟨i⟩, rfl⟩
      · intro ⟨⟨i⟩, hy⟩; subst hy
        exact ⟨_, zLift_mem_iff.mpr (zLift_mem_iff.mpr (a.elemMem i)), rfl⟩
    rw [heq]
    exact zCollect_mem_zU4 (fun i =>
      hf _ (zLift_mem_iff.mpr (zLift_mem_iff.mpr (a.elemMem i))))
  | _ + 5 =>
    obtain ⟨a, ha⟩ := zMemU5Iff.mp hs; subst ha
    have heq : zReplace (zLift a) f =
        zCollect (ULift.{5, 4} a.Idx) (fun i => f (zLift (a.elem i.down))) := by
      apply zMemExt; intro y; rw [zMemReplace, zMemCollect]
      constructor
      · intro ⟨x, hx, hy⟩; subst hy
        obtain ⟨x₀, hx₀, h1⟩ := zMemLiftIff.mp hx; subst h1
        obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
        exact ⟨⟨i⟩, rfl⟩
      · intro ⟨⟨i⟩, hy⟩; subst hy
        exact ⟨_, zLift_mem_iff.mpr (a.elemMem i), rfl⟩
    rw [heq]
    exact zCollect_mem_zU5 (fun i => hf _ (zLift_mem_iff.mpr (a.elemMem i)))

/-! ## 5. Dependent Products (`zPi`), Functions-as-Graphs (`zLam`, `zApp`), Exact β & η -/

/-- Impredicative universe maximum matching Lean's `Level.imax`. -/
def imaxNat (a b : Nat) : Nat := if b = 0 then 0 else max a b

/-- Functional graph `{ ⟨a, f a⟩ | a ∈ A }`. -/
noncomputable def zGraph (A : ZFCSet.{u}) (f : ZFCSet.{u} → ZFCSet.{u}) : ZFCSet.{u} :=
  zReplace A (fun a => zPair a (f a))

theorem zMemGraph {A z : ZFCSet.{u}} {f : ZFCSet.{u} → ZFCSet.{u}} :
    z ∈ zGraph A f ↔ ∃ a, a ∈ A ∧ z = zPair a (f a) :=
  zMemReplace

theorem zGraph_congr {A : ZFCSet.{u}} {f g : ZFCSet.{u} → ZFCSet.{u}}
    (h : ∀ a, a ∈ A → f a = g a) : zGraph A f = zGraph A g := by
  apply zMemExt
  intro z
  rw [zMemGraph, zMemGraph]
  exact ⟨fun ⟨a, ha, hz⟩ => ⟨a, ha, hz.trans (congrArg (zPair a) (h a ha))⟩,
    fun ⟨a, ha, hz⟩ => ⟨a, ha, hz.trans (congrArg (zPair a) (h a ha).symm)⟩⟩

theorem zGraph_ne_zStar (A : ZFCSet.{u}) (f : ZFCSet.{u} → ZFCSet.{u}) :
    zGraph A f ≠ zStar := fun h => by
  have h0 : zEmpty ∈ zGraph A f := h.symm ▸ z0_mem_zStar
  obtain ⟨a, _, hp⟩ := zMemGraph.mp h0
  exact zPair_ne_zEmpty a (f a) hp.symm

/-- Predicate characterizing functional graphs from `A` into `B`. -/
structure IsFuncGraph (A : ZFCSet.{u}) (B : ZFCSet.{u} → ZFCSet.{u}) (g : ZFCSet.{u}) : Prop where
  edges : ∀ z, z ∈ g → ∃ a b, a ∈ A ∧ b ∈ B a ∧ z = zPair a b
  total : ∀ a, a ∈ A → ∃ b, zPair a b ∈ g
  unique : ∀ a b₁ b₂, zPair a b₁ ∈ g → zPair a b₂ ∈ g → b₁ = b₂

theorem IsFuncGraph.appTyped {A g a b : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}}
    (h : IsFuncGraph A B g) (hp : zPair a b ∈ g) : a ∈ A ∧ b ∈ B a := by
  obtain ⟨a', b', ha', hb', heq⟩ := h.edges (zPair a b) hp
  obtain ⟨haEq, hbEq⟩ := zPair_inj.mp heq
  subst haEq; subst hbEq
  exact ⟨ha', hb'⟩

theorem zGraph_isFuncGraph {A : ZFCSet.{u}} {B f : ZFCSet.{u} → ZFCSet.{u}}
    (hf : ∀ a, a ∈ A → f a ∈ B a) : IsFuncGraph A B (zGraph A f) where
  edges z hz := by
    obtain ⟨a, ha, hze⟩ := zMemGraph.mp hz
    exact ⟨a, f a, ha, hf a ha, hze⟩
  total a ha := ⟨f a, zMemGraph.mpr ⟨a, ha, rfl⟩⟩
  unique a b₁ b₂ h1 h2 := by
    obtain ⟨a₁, _, hp1⟩ := zMemGraph.mp h1
    obtain ⟨a₂, _, hp2⟩ := zMemGraph.mp h2
    obtain ⟨ha1, hb1⟩ := zPair_inj.mp hp1
    obtain ⟨ha2, hb2⟩ := zPair_inj.mp hp2
    rw [hb1, hb2, ← ha1, ← ha2]

/-- Small `Type u` index of extensional choice functions representing graphs in `zPiGraph A B`. -/
noncomputable def PiFunc (A : ZFCSet.{u}) (B : ZFCSet.{u} → ZFCSet.{u}) : Type u :=
  { f : (i : A.Idx) → (B (A.elem i)).Idx //
    ∀ i k, A.elem i = A.elem k →
      (B (A.elem i)).elem (f i) = (B (A.elem k)).elem (f k) }

/-- Set of all functional graphs from `A` into `B`. -/
noncomputable def zPiGraph (A : ZFCSet.{u}) (B : ZFCSet.{u} → ZFCSet.{u}) : ZFCSet.{u} :=
  zCollect (PiFunc A B) (fun f =>
    zCollect A.Idx (fun i => zPair (A.elem i) ((B (A.elem i)).elem (f.val i))))

theorem zMemPiGraph {A g : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}} :
    g ∈ zPiGraph A B ↔ IsFuncGraph A B g := by
  rw [zPiGraph, zMemCollect]
  constructor
  · intro ⟨f, hfg⟩; subst hfg
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, hzi⟩ := zMemCollect.mp hz
      exact ⟨A.elem i, (B (A.elem i)).elem (f.val i), A.elemMem i, (B (A.elem i)).elemMem _, hzi⟩
    · intro a ha
      obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp ha; subst hi
      exact ⟨(B (A.elem i)).elem (f.val i), zMemCollect.mpr ⟨i, rfl⟩⟩
    · intro a b₁ b₂ h1 h2
      obtain ⟨i, hi⟩ := zMemCollect.mp h1
      obtain ⟨k, hk⟩ := zMemCollect.mp h2
      obtain ⟨hai, hb1⟩ := zPair_inj.mp hi
      obtain ⟨hak, hb2⟩ := zPair_inj.mp hk
      rw [hb1, hb2]
      exact f.property i k (hai.symm.trans hak)
  · intro hg
    have hEx : ∀ i : A.Idx, ∃ j : (B (A.elem i)).Idx,
        zPair (A.elem i) ((B (A.elem i)).elem j) ∈ g := by
      intro i
      obtain ⟨b, hb⟩ := hg.total (A.elem i) (A.elemMem i)
      obtain ⟨j, hj⟩ := ZFCSet.memIffExistsElem.mp (hg.appTyped hb).2; subst hj
      exact ⟨j, hb⟩
    let f : (i : A.Idx) → (B (A.elem i)).Idx := fun i => Classical.choose (hEx i)
    have hf : ∀ i, zPair (A.elem i) ((B (A.elem i)).elem (f i)) ∈ g :=
      fun i => Classical.choose_spec (hEx i)
    have hExt : ∀ i k, A.elem i = A.elem k →
        (B (A.elem i)).elem (f i) = (B (A.elem k)).elem (f k) := by
      intro i k hik
      let y := (B (A.elem k)).elem (f k)
      have hfk : zPair (A.elem i) y ∈ g := by rw [hik]; exact hf k
      exact hg.unique (A.elem i) _ y (hf i) hfk
    refine ⟨⟨f, hExt⟩, zMemExt (fun z => ?_)⟩
    rw [zMemCollect]
    constructor
    · intro hz
      obtain ⟨a, b, ha, _, hzp⟩ := hg.edges z hz; subst hzp
      obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp ha; subst hi
      exact ⟨i, congrArg (zPair (A.elem i)) (hg.unique _ _ _ hz (hf i))⟩
    · intro ⟨i, hzi⟩; subst hzi
      exact hf i

theorem zStar_not_mem_zPiGraph (A : ZFCSet.{u}) (B : ZFCSet.{u} → ZFCSet.{u}) :
    zStar ∉ zPiGraph A B := fun h => by
  have hg := zMemPiGraph.mp h
  obtain ⟨a, b, _, _, hp⟩ := hg.edges zEmpty z0_mem_zStar
  exact zPair_ne_zEmpty a b hp.symm

/-- Graph lookup on a functional graph. -/
noncomputable def zGraphApp (g a : ZFCSet.{u}) : ZFCSet.{u} :=
  if h : ∃ y, zPair a y ∈ g then Classical.choose h else zEmpty

theorem zGraphApp_of_unique {g a y : ZFCSet.{u}}
    (hy : zPair a y ∈ g) (huniq : ∀ y', zPair a y' ∈ g → y' = y) :
    zGraphApp g a = y := by
  unfold zGraphApp
  have hex : ∃ y', zPair a y' ∈ g := ⟨y, hy⟩
  rw [dif_pos hex]
  exact huniq _ (Classical.choose_spec hex)

theorem zGraphApp_zGraph {A a : ZFCSet.{u}} {f : ZFCSet.{u} → ZFCSet.{u}} (ha : a ∈ A) :
    zGraphApp (zGraph A f) a = f a := by
  apply zGraphApp_of_unique (zMemGraph.mpr ⟨a, ha, rfl⟩)
  intro y' hy'
  obtain ⟨a', _, hp⟩ := zMemGraph.mp hy'
  obtain ⟨haEq, hyEq⟩ := zPair_inj.mp hp
  rw [hyEq, haEq]

theorem zGraphApp_mem_of_isFuncGraph {A g a : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}}
    (hg : IsFuncGraph A B g) (ha : a ∈ A) :
    zPair a (zGraphApp g a) ∈ g ∧ zGraphApp g a ∈ B a := by
  obtain ⟨b, hb⟩ := hg.total a ha
  have heq : zGraphApp g a = b := zGraphApp_of_unique hb (fun y' hy' => hg.unique a y' b hy' hb)
  rw [heq]
  exact ⟨hb, (hg.appTyped hb).2⟩

theorem zGraph_zGraphApp {A g : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}}
    (hg : IsFuncGraph A B g) :
    zGraph A (fun a => zGraphApp g a) = g := by
  apply zMemExt
  intro z
  rw [zMemGraph]
  constructor
  · intro ⟨a, ha, hzp⟩; subst hzp
    exact (zGraphApp_mem_of_isFuncGraph hg ha).1
  · intro hz
    obtain ⟨a, b, ha, _, hzp⟩ := hg.edges z hz; subst hzp
    have heq := zGraphApp_of_unique hz (fun y' hy' => hg.unique a y' b hy' hz)
    exact ⟨a, ha, congrArg (zPair a) heq.symm⟩

theorem zLift_zPiGraph {A : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}}
    {C : ZFCSet.{u + 1} → ZFCSet.{u + 1}}
    (agree : ∀ a, a ∈ A → zLift (B a) = C (zLift a)) :
    zLift (zPiGraph A B) = zPiGraph (zLift A) C := by
  apply zMemExt
  intro g
  rw [zMemLiftIff, zMemPiGraph]
  constructor
  · intro ⟨g₀, hg₀, hgg₀⟩; subst hgg₀
    have hfg := zMemPiGraph.mp hg₀
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, hw, hzw⟩ := zMemLiftIff.mp hz; subst hzw
      obtain ⟨a, b, ha, hb, hwp⟩ := hfg.edges w hw; subst hwp
      exact ⟨zLift a, zLift b, zLift_mem_iff.mpr ha,
        by rw [← agree a ha]; exact zLift_mem_iff.mpr hb, zLift_zPair a b⟩
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := zMemLiftIff.mp hx; subst hxa
      obtain ⟨b, hb⟩ := hfg.total a ha
      exact ⟨zLift b, zLift_zPair a b ▸ zLift_mem_iff.mpr hb⟩
    · intro x y₁ y₂ h1 h2
      obtain ⟨w₁, hw₁, heq₁⟩ := zMemLiftIff.mp h1
      obtain ⟨w₂, hw₂, heq₂⟩ := zMemLiftIff.mp h2
      obtain ⟨a₁, b₁, _, _, hw1p⟩ := hfg.edges w₁ hw₁; subst hw1p
      obtain ⟨a₂, b₂, _, _, hw2p⟩ := hfg.edges w₂ hw₂; subst hw2p
      rw [zLift_zPair] at heq₁ heq₂
      obtain ⟨hx₁, hy₁⟩ := zPair_inj.mp heq₁
      obtain ⟨hx₂, hy₂⟩ := zPair_inj.mp heq₂
      have ha12 : a₁ = a₂ := zLift_inj.mp (hx₁.symm.trans hx₂)
      subst ha12
      have hb12 : b₁ = b₂ := hfg.unique a₁ b₁ b₂ hw₁ hw₂
      rw [hy₁, hy₂, hb12]
  · intro hg
    have hPick : ∀ a, a ∈ A → ∃ b : ZFCSet.{u}, b ∈ B a ∧ zPair (zLift a) (zLift b) ∈ g := by
      intro a ha
      have hPair := zGraphApp_mem_of_isFuncGraph hg (zLift_mem_iff.mpr ha)
      have hLiftB : zGraphApp g (zLift a) ∈ zLift (B a) := (agree a ha).symm ▸ hPair.2
      obtain ⟨b, hb, heq⟩ := zMemLiftIff.mp hLiftB
      exact ⟨b, hb, heq ▸ hPair.1⟩
    let f₀ : ZFCSet.{u} → ZFCSet.{u} := fun a =>
      if h : a ∈ A then Classical.choose (hPick a h) else zEmpty
    have hf₀ : ∀ a, (ha : a ∈ A) → f₀ a ∈ B a ∧ zPair (zLift a) (zLift (f₀ a)) ∈ g := by
      intro a ha
      dsimp only [f₀]
      rw [dif_pos ha]
      exact Classical.choose_spec (hPick a ha)
    refine ⟨zGraph A f₀, zMemPiGraph.mpr (zGraph_isFuncGraph (fun a ha => (hf₀ a ha).1)), ?_⟩
    apply zMemExt
    intro z
    rw [zMemLiftIff]
    constructor
    · intro hz
      obtain ⟨x, y, hx, _, hzp⟩ := hg.edges z hz; subst hzp
      obtain ⟨a, ha, hxa⟩ := zMemLiftIff.mp hx; subst hxa
      have hy : y = zLift (f₀ a) := hg.unique (zLift a) y (zLift (f₀ a)) hz (hf₀ a ha).2
      exact ⟨zPair a (f₀ a), zMemGraph.mpr ⟨a, ha, rfl⟩, hy ▸ (zLift_zPair a (f₀ a)).symm⟩
    · intro ⟨w, hw, hzw⟩; subst hzw
      obtain ⟨a, ha, hwp⟩ := zMemGraph.mp hw; subst hwp
      rw [zLift_zPair]
      exact (hf₀ a ha).2

theorem zPiGraph_mem_zTypeU {A : ZFCSet.{u + 1}} {B : ZFCSet.{u + 1} → ZFCSet.{u + 1}}
    (hA : A ∈ zTypeU) (hB : ∀ a, a ∈ A → B a ∈ zTypeU) :
    zPiGraph A B ∈ zTypeU := by
  obtain ⟨A₀, hA₀⟩ := zMemTypeUIff.mp hA; subst hA₀
  let B₀ : ZFCSet.{u} → ZFCSet.{u} := fun a =>
    if h : a ∈ A₀ then Classical.choose (zMemTypeUIff.mp (hB (zLift a) (zLift_mem_iff.mpr h)))
    else zEmpty
  have hAgree : ∀ a, a ∈ A₀ → zLift (B₀ a) = B (zLift a) := by
    intro a ha
    dsimp only [B₀]
    rw [dif_pos ha]
    exact (Classical.choose_spec (zMemTypeUIff.mp (hB (zLift a) (zLift_mem_iff.mpr ha)))).symm
  exact zMemTypeUIff.mpr ⟨zPiGraph A₀ B₀, (zLift_zPiGraph hAgree).symm⟩

private theorem zPiGraph_mem_zLift {U : ZFCSet.{u}}
    (hClosed : ∀ {A : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}},
      A ∈ U → (∀ a, a ∈ A → B a ∈ U) → zPiGraph A B ∈ U)
    {A : ZFCSet.{u + 1}} {B : ZFCSet.{u + 1} → ZFCSet.{u + 1}}
    (hA : A ∈ zLift U) (hB : ∀ a, a ∈ A → B a ∈ zLift U) :
    zPiGraph A B ∈ zLift U := by
  obtain ⟨A₀, hA₀U, hA₀⟩ := zMemLiftIff.mp hA; subst hA₀
  let B₀ : ZFCSet.{u} → ZFCSet.{u} := fun a =>
    if h : a ∈ A₀ then Classical.choose (zMemLiftIff.mp (hB (zLift a) (zLift_mem_iff.mpr h)))
    else zEmpty
  have hB₀U : ∀ a, a ∈ A₀ → B₀ a ∈ U := fun a ha => by
    dsimp only [B₀]; rw [dif_pos ha]
    exact (Classical.choose_spec (zMemLiftIff.mp (hB (zLift a) (zLift_mem_iff.mpr ha)))).1
  have hAgree : ∀ a, a ∈ A₀ → zLift (B₀ a) = B (zLift a) := fun a ha => by
    dsimp only [B₀]; rw [dif_pos ha]
    exact (Classical.choose_spec (zMemLiftIff.mp (hB (zLift a) (zLift_mem_iff.mpr ha)))).2.symm
  exact zMemLiftIff.mpr ⟨zPiGraph A₀ B₀, hClosed hA₀U hB₀U, (zLift_zPiGraph hAgree).symm⟩

theorem zPiGraph_mem_zU {n : Nat} (hn : 1 ≤ n) {A : ZFCSet.{5}} {B : ZFCSet.{5} → ZFCSet.{5}}
    (hA : A ∈ zU n) (hB : ∀ a, a ∈ A → B a ∈ zU n) :
    zPiGraph A B ∈ zU n := by
  match n with
  | 0 => exact (Nat.not_succ_le_zero 0 hn).elim
  | 1 =>
    exact zPiGraph_mem_zLift (zPiGraph_mem_zLift (zPiGraph_mem_zLift
      (zPiGraph_mem_zLift zPiGraph_mem_zTypeU))) hA hB
  | 2 =>
    exact zPiGraph_mem_zLift (zPiGraph_mem_zLift
      (zPiGraph_mem_zLift zPiGraph_mem_zTypeU)) hA hB
  | 3 =>
    exact zPiGraph_mem_zLift (zPiGraph_mem_zLift zPiGraph_mem_zTypeU) hA hB
  | 4 =>
    exact zPiGraph_mem_zLift zPiGraph_mem_zTypeU hA hB
  | _ + 5 =>
    exact zPiGraph_mem_zTypeU hA hB

/-! ### Dependent Product `zPi`, Abstraction `zLam`, Application `zApp` -/

/-- Constant `zStar` graph on domain `A`. Replaced uniformly by `zStar` in non-`Prop` `zPi`
so that `zLam`, `zApp`, `zBeta`, and `zEta` hold unconditionally without a goodness filter. -/
noncomputable def zConstStarGraph (A : ZFCSet.{u}) : ZFCSet.{u} :=
  zGraph A (fun _ => zStar)

/-- Dependent product `Π (a : A), B a`: impredicative in `zPropU` whenever every fiber is in
`zPropU`, and functional graphs (with the constant-`zStar` graph represented by `zStar`)
otherwise. -/
noncomputable def zPi (A : ZFCSet.{u}) (B : ZFCSet.{u} → ZFCSet.{u}) : ZFCSet.{u} :=
  if ∀ a, a ∈ A → B a ∈ zPropU then
    zProp (∀ a, a ∈ A → zStar ∈ B a)
  else
    zReplace (zPiGraph A B) (fun g => if g = zConstStarGraph A then zStar else g)

/-- Lambda abstraction `λ (a : A), f a`. -/
noncomputable def zLam (A : ZFCSet.{u}) (f : ZFCSet.{u} → ZFCSet.{u}) : ZFCSet.{u} :=
  if ∀ a, a ∈ A → f a = zStar then zStar else zGraph A f

/-- Function application `f a`. -/
noncomputable def zApp (f a : ZFCSet.{u}) : ZFCSet.{u} :=
  if f = zStar then zStar else zGraphApp f a

theorem zPi_congr {A : ZFCSet.{u}} {B B' : ZFCSet.{u} → ZFCSet.{u}}
    (hB : ∀ a, a ∈ A → B a = B' a) : zPi A B = zPi A B' := by
  have hPropIff : (∀ a, a ∈ A → B a ∈ zPropU) ↔ (∀ a, a ∈ A → B' a ∈ zPropU) :=
    ⟨fun h a ha => hB a ha ▸ h a ha, fun h a ha => hB a ha ▸ h a ha⟩
  unfold zPi
  by_cases hp : ∀ a, a ∈ A → B a ∈ zPropU
  · rw [if_pos hp, if_pos (hPropIff.mp hp)]
    apply zProp_eq_iff.mpr
    exact ⟨fun h a ha => hB a ha ▸ h a ha, fun h a ha => hB a ha ▸ h a ha⟩
  · rw [if_neg hp, if_neg (fun h => hp (hPropIff.mpr h))]
    have hPiG : zPiGraph A B = zPiGraph A B' := by
      apply zMemExt
      intro g
      rw [zMemPiGraph, zMemPiGraph]
      constructor
      · intro hg
        refine ⟨fun z hz => ?_, hg.total, hg.unique⟩
        obtain ⟨a, b, ha, hb, heq⟩ := hg.edges z hz
        exact ⟨a, b, ha, hB a ha ▸ hb, heq⟩
      · intro hg
        refine ⟨fun z hz => ?_, hg.total, hg.unique⟩
        obtain ⟨a, b, ha, hb, heq⟩ := hg.edges z hz
        exact ⟨a, b, ha, hB a ha ▸ hb, heq⟩
    rw [hPiG]

theorem zLam_congr {A : ZFCSet.{u}} {f g : ZFCSet.{u} → ZFCSet.{u}}
    (h : ∀ a, a ∈ A → f a = g a) : zLam A f = zLam A g := by
  have hStarIff : (∀ a, a ∈ A → f a = zStar) ↔ (∀ a, a ∈ A → g a = zStar) :=
    ⟨fun hs a ha => (h a ha).symm.trans (hs a ha), fun hs a ha => (h a ha).trans (hs a ha)⟩
  unfold zLam
  by_cases hs : ∀ a, a ∈ A → f a = zStar
  · rw [if_pos hs, if_pos (hStarIff.mp hs)]
  · rw [if_neg hs, if_neg (fun h' => hs (hStarIff.mpr h'))]
    exact zGraph_congr h

theorem zPi_mem_zPropU {A : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}}
    (hB : ∀ a, a ∈ A → B a ∈ zPropU) : zPi A B ∈ zPropU := by
  unfold zPi
  rw [if_pos hB]
  exact zProp_mem_zPropU _

theorem zPi_eq_zTrue_of_empty {A : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}}
    (hA : ∀ a, ¬ a ∈ A) : zPi A B = zTrue := by
  unfold zPi
  rw [if_pos (fun a ha => (hA a ha).elim)]
  exact (zProp_eq_iff.mpr ⟨fun _ => True.intro, fun _ a ha => (hA a ha).elim⟩).trans zProp_true

theorem zLam_eq_zStar_of_empty {A : ZFCSet.{u}} {f : ZFCSet.{u} → ZFCSet.{u}}
    (hA : ∀ a, ¬ a ∈ A) : zLam A f = zStar := by
  unfold zLam
  rw [if_pos (fun a ha => (hA a ha).elim)]

theorem zApp_zStar (a : ZFCSet.{u}) : zApp zStar a = zStar := by
  unfold zApp; rw [if_pos rfl]

/-- Closure of `zU` under dependent products (`imaxNat` rule, covering all `u, v ≤ 5`). -/
theorem zPi_mem_zU {u v : Nat}
    {A : ZFCSet.{5}} {B : ZFCSet.{5} → ZFCSet.{5}}
    (hA : A ∈ zU u) (hB : ∀ a, a ∈ A → B a ∈ zU v) :
    zPi A B ∈ zU (imaxNat u v) := by
  unfold zPi imaxNat
  by_cases hp : ∀ a, a ∈ A → B a ∈ zPropU
  · rw [if_pos hp]
    exact zProp_mem_zU _ _
  · rw [if_neg hp]
    have hv0 : v ≠ 0 := by
      intro hvz; subst hvz; exact hp hB
    rw [if_neg hv0]
    let m := max u v
    have hm_pos : 1 ≤ m := Nat.le_trans (Nat.pos_of_ne_zero hv0) (Nat.le_max_right u v)
    have hAm : A ∈ zU m := zU_cumul (Nat.le_max_left u v) hA
    have hBm : ∀ a, a ∈ A → B a ∈ zU m := fun a ha => zU_cumul (Nat.le_max_right u v) (hB a ha)
    have hPiG : zPiGraph A B ∈ zU m := zPiGraph_mem_zU hm_pos hAm hBm
    refine zReplace_mem_zU hm_pos hPiG (fun g hg => ?_)
    by_cases hcs : g = zConstStarGraph A
    · rw [if_pos hcs]; exact zStar_mem_zU hm_pos
    · rw [if_neg hcs]; exact zU_trans hm_pos hg hPiG

theorem zLam_mem_zU {n : Nat} (hn : 1 ≤ n) {A : ZFCSet.{5}} {f : ZFCSet.{5} → ZFCSet.{5}}
    (hA : A ∈ zU n) (hf : ∀ a, a ∈ A → f a ∈ zU n) : zLam A f ∈ zU n := by
  unfold zLam
  by_cases hs : ∀ a, a ∈ A → f a = zStar
  · rw [if_pos hs]; exact zStar_mem_zU hn
  · rw [if_neg hs]
    exact zReplace_mem_zU hn hA (fun a ha => zPair_mem_zU hn (zU_trans hn ha hA) (hf a ha))

/-- Typing rule for lambda abstraction. -/
theorem zLam_mem_zPi {A : ZFCSet.{u}} {B f : ZFCSet.{u} → ZFCSet.{u}}
    (hf : ∀ a, a ∈ A → f a ∈ B a) : zLam A f ∈ zPi A B := by
  unfold zPi zLam
  by_cases hp : ∀ a, a ∈ A → B a ∈ zPropU
  · rw [if_pos hp]
    have hstar : ∀ a, a ∈ A → f a = zStar :=
      fun a ha => zMemPropUEqStar (hp a ha) (hf a ha)
    rw [if_pos hstar]
    exact zMemProp.mpr ⟨rfl, fun a ha => zStar_mem_of_zPropU_inhabited (hp a ha) (hf a ha)⟩
  · rw [if_neg hp]
    by_cases hstar : ∀ a, a ∈ A → f a = zStar
    · rw [if_pos hstar]
      have hConstMem : zConstStarGraph A ∈ zPiGraph A B :=
        zMemPiGraph.mpr (zGraph_isFuncGraph (fun a ha => hstar a ha ▸ hf a ha))
      exact zMemReplace.mpr ⟨zConstStarGraph A, hConstMem, by rw [if_pos rfl]⟩
    · rw [if_neg hstar]
      have hGraphMem : zGraph A f ∈ zPiGraph A B :=
        zMemPiGraph.mpr (zGraph_isFuncGraph hf)
      have hNe : zGraph A f ≠ zConstStarGraph A := fun heq => by
        apply hstar
        intro a ha
        have hmem : zPair a (f a) ∈ zConstStarGraph A := heq ▸ zMemGraph.mpr ⟨a, ha, rfl⟩
        obtain ⟨_, _, hp'⟩ := zMemGraph.mp hmem
        exact (zPair_inj.mp hp').2
      exact zMemReplace.mpr ⟨zGraph A f, hGraphMem, by rw [if_neg hNe]⟩

/-- Typing rule for function application. -/
theorem zApp_mem {A f a : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}}
    (hf : f ∈ zPi A B) (ha : a ∈ A) : zApp f a ∈ B a := by
  unfold zPi at hf
  unfold zApp
  by_cases hp : ∀ x, x ∈ A → B x ∈ zPropU
  · rw [if_pos hp] at hf
    obtain ⟨hfStar, hall⟩ := zMemProp.mp hf; subst hfStar
    rw [if_pos rfl]
    exact hall a ha
  · rw [if_neg hp] at hf
    obtain ⟨g, hg, hfg⟩ := zMemReplace.mp hf
    by_cases hcs : g = zConstStarGraph A
    · rw [if_pos hcs] at hfg; subst hfg
      rw [if_pos rfl]
      have hfg' := zMemPiGraph.mp (hcs ▸ hg)
      exact (hfg'.appTyped (zMemGraph.mpr ⟨a, ha, rfl⟩)).2
    · rw [if_neg hcs] at hfg; subst hfg
      have hne : f ≠ zStar := fun h => zStar_not_mem_zPiGraph A B (h ▸ hg)
      rw [if_neg hne]
      exact (zGraphApp_mem_of_isFuncGraph (zMemPiGraph.mp hg) ha).2

/-- Exact β-reduction on `ZFCSet`. -/
theorem zBeta {A a : ZFCSet.{u}} {f : ZFCSet.{u} → ZFCSet.{u}} (ha : a ∈ A) :
    zApp (zLam A f) a = f a := by
  unfold zLam zApp
  by_cases hstar : ∀ x, x ∈ A → f x = zStar
  · rw [if_pos hstar, if_pos rfl, hstar a ha]
  · rw [if_neg hstar, if_neg (zGraph_ne_zStar A f)]
    exact zGraphApp_zGraph ha

/-- Exact η-expansion on `ZFCSet`. -/
theorem zEta {A f : ZFCSet.{u}} {B : ZFCSet.{u} → ZFCSet.{u}} (hf : f ∈ zPi A B) :
    zLam A (fun a => zApp f a) = f := by
  unfold zPi at hf
  unfold zLam
  by_cases hp : ∀ x, x ∈ A → B x ∈ zPropU
  · rw [if_pos hp] at hf
    obtain ⟨hfStar, _⟩ := zMemProp.mp hf; subst hfStar
    rw [if_pos (fun a _ => zApp_zStar a)]
  · rw [if_neg hp] at hf
    obtain ⟨g, hg, hfg⟩ := zMemReplace.mp hf
    by_cases hcs : g = zConstStarGraph A
    · rw [if_pos hcs] at hfg; subst hfg
      rw [if_pos (fun a _ => zApp_zStar a)]
    · rw [if_neg hcs] at hfg; subst hfg
      have hne : f ≠ zStar := fun h => zStar_not_mem_zPiGraph A B (h ▸ hg)
      have hAppEq : ∀ a, zApp f a = zGraphApp f a := fun a => by unfold zApp; rw [if_neg hne]
      have hNotAll : ¬ (∀ a, a ∈ A → zApp f a = zStar) := by
        intro hall
        apply hcs
        rw [← zGraph_zGraphApp (zMemPiGraph.mp hg)]
        exact zGraph_congr (fun a ha => (hAppEq a).symm.trans (hall a ha))
      rw [if_neg hNotAll]
      exact (zGraph_congr (fun a _ => hAppEq a)).trans (zGraph_zGraphApp (zMemPiGraph.mp hg))

/-! ## 6. Dependent Telescopes (`ValidTel`, `zPiTel`, `zLamTel`, `zAppTel`) -/

/-- Structural accumulator helper for `ValidTel`. -/
def ValidTelAux : List (List ZFCSet.{5} → ZFCSet.{5}) → List ZFCSet.{5} → List ZFCSet.{5} → Prop
  | [], _, [] => True
  | B :: Bs, acc, b :: bvals => b ∈ B acc ∧ ValidTelAux Bs (acc ++ [b]) bvals
  | _, _, _ => False

/-- Validity of a binder-argument list against a dependent telescope of domains. -/
abbrev ValidTel (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (bvals : List ZFCSet.{5}) : Prop :=
  ValidTelAux bs [] bvals

/-- Structural accumulator helper for `TelSmall`. -/
def TelSmallAux (U : ZFCSet.{5}) : List (List ZFCSet.{5} → ZFCSet.{5}) → List ZFCSet.{5} → Prop
  | [], _ => True
  | B :: Bs, acc => B acc ∈ U ∧ ∀ b, b ∈ B acc → TelSmallAux U Bs (acc ++ [b])

/-- Smallness of every domain in a dependent telescope relative to a universe `U`. -/
abbrev TelSmall (U : ZFCSet.{5}) (bs : List (List ZFCSet.{5} → ZFCSet.{5})) : Prop :=
  TelSmallAux U bs []

/-- Structural accumulator helper for `zPiTel`. -/
noncomputable def zPiTelAux :
    List (List ZFCSet.{5} → ZFCSet.{5}) → List ZFCSet.{5} →
    (List ZFCSet.{5} → ZFCSet.{5}) → ZFCSet.{5}
  | [], _, cod => cod []
  | B :: Bs, acc, cod =>
      zPi (B acc) (fun b => zPiTelAux Bs (acc ++ [b]) (fun xs => cod (b :: xs)))

/-- Iterated dependent product over a telescope of binder domains. -/
noncomputable abbrev zPiTel (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    (cod : List ZFCSet.{5} → ZFCSet.{5}) : ZFCSet.{5} :=
  zPiTelAux bs [] cod

/-- Structural accumulator helper for `zLamTel`. -/
noncomputable def zLamTelAux :
    List (List ZFCSet.{5} → ZFCSet.{5}) → List ZFCSet.{5} →
    (List ZFCSet.{5} → ZFCSet.{5}) → ZFCSet.{5}
  | [], _, body => body []
  | B :: Bs, acc, body =>
      zLam (B acc) (fun b => zLamTelAux Bs (acc ++ [b]) (fun xs => body (b :: xs)))

/-- Iterated lambda abstraction over a telescope of binder domains. -/
noncomputable abbrev zLamTel (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    (body : List ZFCSet.{5} → ZFCSet.{5}) : ZFCSet.{5} :=
  zLamTelAux bs [] body

/-- Left-associated iterated application `f a₁ … a_k`. -/
noncomputable def zAppTel : ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}
  | f, [] => f
  | f, a :: as => zAppTel (zApp f a) as

theorem zAppTel_append (f : ZFCSet.{5}) (xs ys : List ZFCSet.{5}) :
    zAppTel f (xs ++ ys) = zAppTel (zAppTel f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (zApp f x)

theorem zAppTel_zStar (xs : List ZFCSet.{5}) : zAppTel zStar xs = zStar := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change zAppTel (zApp zStar x) xs = zStar
    rw [zApp_zStar]
    exact ih

theorem zLamTelAux_congr (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {f g : List ZFCSet.{5} → ZFCSet.{5}}
    (h : ∀ xs, ValidTelAux bs acc xs → f xs = g xs) : zLamTelAux bs acc f = zLamTelAux bs acc g := by
  induction bs generalizing acc f g with
  | nil => exact h [] trivial
  | cons B Bs ih =>
    exact zLam_congr (fun b hb => ih (acc ++ [b]) (fun xs hxs => h (b :: xs) ⟨hb, hxs⟩))

theorem zLamTel_congr (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    {f g : List ZFCSet.{5} → ZFCSet.{5}}
    (h : ∀ xs, ValidTel bs xs → f xs = g xs) : zLamTel bs f = zLamTel bs g :=
  zLamTelAux_congr bs [] h

theorem zPiTelAux_mem_zPropU (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {cod : List ZFCSet.{5} → ZFCSet.{5}}
    (hcod : ∀ xs, ValidTelAux bs acc xs → cod xs ∈ zPropU) : zPiTelAux bs acc cod ∈ zPropU := by
  induction bs generalizing acc cod with
  | nil => exact hcod [] trivial
  | cons B Bs ih =>
    exact zPi_mem_zPropU (fun b hb => ih (acc ++ [b]) (fun xs hxs => hcod (b :: xs) ⟨hb, hxs⟩))

theorem zPiTel_mem_zPropU (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    {cod : List ZFCSet.{5} → ZFCSet.{5}}
    (hcod : ∀ xs, ValidTel bs xs → cod xs ∈ zPropU) : zPiTel bs cod ∈ zPropU :=
  zPiTelAux_mem_zPropU bs [] hcod

theorem zPiTelAux_mem_zU {n : Nat} (hn1 : 1 ≤ n)
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {cod : List ZFCSet.{5} → ZFCSet.{5}}
    (hbs : TelSmallAux (zU n) bs acc) (hcod : ∀ xs, ValidTelAux bs acc xs → cod xs ∈ zU n) :
    zPiTelAux bs acc cod ∈ zU n := by
  induction bs generalizing acc cod with
  | nil => exact hcod [] trivial
  | cons B Bs ih =>
    have hImax : imaxNat n n = n := by
      unfold imaxNat
      rw [if_neg (Nat.ne_of_gt hn1), Nat.max_self]
    rw [← hImax]
    exact zPi_mem_zU hbs.1 (fun b hb =>
      ih (acc ++ [b]) (hbs.2 b hb) (fun xs hxs => hcod (b :: xs) ⟨hb, hxs⟩))

theorem zPiTel_mem_zU {n : Nat} (hn1 : 1 ≤ n)
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) {cod : List ZFCSet.{5} → ZFCSet.{5}}
    (hbs : TelSmall (zU n) bs) (hcod : ∀ xs, ValidTel bs xs → cod xs ∈ zU n) :
    zPiTel bs cod ∈ zU n :=
  zPiTelAux_mem_zU hn1 bs [] hbs hcod

theorem zLamTelAux_mem_zU {n : Nat} (hn : 1 ≤ n)
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {body : List ZFCSet.{5} → ZFCSet.{5}}
    (hbs : TelSmallAux (zU n) bs acc) (hbody : ∀ xs, ValidTelAux bs acc xs → body xs ∈ zU n) :
    zLamTelAux bs acc body ∈ zU n := by
  induction bs generalizing acc body with
  | nil => exact hbody [] trivial
  | cons B Bs ih =>
    exact zLam_mem_zU hn hbs.1 (fun b hb =>
      ih (acc ++ [b]) (hbs.2 b hb) (fun xs hxs => hbody (b :: xs) ⟨hb, hxs⟩))

theorem zLamTel_mem_zU {n : Nat} (hn : 1 ≤ n)
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) {body : List ZFCSet.{5} → ZFCSet.{5}}
    (hbs : TelSmall (zU n) bs) (hbody : ∀ xs, ValidTel bs xs → body xs ∈ zU n) :
    zLamTel bs body ∈ zU n :=
  zLamTelAux_mem_zU hn bs [] hbs hbody

theorem zLamTelAux_mem_zPiTelAux (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {cod body : List ZFCSet.{5} → ZFCSet.{5}}
    (h : ∀ xs, ValidTelAux bs acc xs → body xs ∈ cod xs) :
    zLamTelAux bs acc body ∈ zPiTelAux bs acc cod := by
  induction bs generalizing acc cod body with
  | nil => exact h [] trivial
  | cons B Bs ih =>
    exact zLam_mem_zPi (fun b hb => ih (acc ++ [b]) (fun xs hxs => h (b :: xs) ⟨hb, hxs⟩))

theorem zLamTel_mem_zPiTel (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    {cod body : List ZFCSet.{5} → ZFCSet.{5}}
    (h : ∀ xs, ValidTel bs xs → body xs ∈ cod xs) :
    zLamTel bs body ∈ zPiTel bs cod :=
  zLamTelAux_mem_zPiTelAux bs [] h

theorem zAppTel_mem_aux (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {cod : List ZFCSet.{5} → ZFCSet.{5}} {f : ZFCSet.{5}} {xs : List ZFCSet.{5}}
    (hf : f ∈ zPiTelAux bs acc cod) (hxs : ValidTelAux bs acc xs) :
    zAppTel f xs ∈ cod xs := by
  induction bs generalizing acc cod f xs with
  | nil =>
    cases xs with
    | nil => exact hf
    | cons _ _ => exact hxs.elim
  | cons B Bs ih =>
    cases xs with
    | nil => exact hxs.elim
    | cons b xs =>
      exact ih (acc ++ [b]) (cod := fun ys => cod (b :: ys)) (zApp_mem hf hxs.1) hxs.2

theorem zAppTel_mem (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    {cod : List ZFCSet.{5} → ZFCSet.{5}} {f : ZFCSet.{5}} {xs : List ZFCSet.{5}}
    (hf : f ∈ zPiTel bs cod) (hxs : ValidTel bs xs) :
    zAppTel f xs ∈ cod xs :=
  zAppTel_mem_aux bs [] hf hxs

theorem zAppTel_zLamTelAux (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {body : List ZFCSet.{5} → ZFCSet.{5}} {xs : List ZFCSet.{5}}
    (hxs : ValidTelAux bs acc xs) :
    zAppTel (zLamTelAux bs acc body) xs = body xs := by
  induction bs generalizing acc body xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact hxs.elim
  | cons B Bs ih =>
    cases xs with
    | nil => exact hxs.elim
    | cons b xs =>
      change zAppTel (zApp (zLam (B acc) _) b) xs = body (b :: xs)
      rw [zBeta hxs.1]
      exact ih (acc ++ [b]) hxs.2

theorem zAppTel_zLamTel (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    {body : List ZFCSet.{5} → ZFCSet.{5}} {xs : List ZFCSet.{5}}
    (hxs : ValidTel bs xs) :
    zAppTel (zLamTel bs body) xs = body xs :=
  zAppTel_zLamTelAux bs [] hxs

theorem zEtaTelAux (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {cod : List ZFCSet.{5} → ZFCSet.{5}} {f : ZFCSet.{5}}
    (hf : f ∈ zPiTelAux bs acc cod) :
    zLamTelAux bs acc (zAppTel f) = f := by
  induction bs generalizing acc cod f with
  | nil => rfl
  | cons B Bs ih =>
    change zLam (B acc) (fun b => zLamTelAux Bs (acc ++ [b]) (zAppTel (zApp f b))) = f
    exact (zLam_congr (fun b hb => ih (acc ++ [b]) (zApp_mem hf hb))).trans (zEta hf)

theorem zEtaTel (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    {cod : List ZFCSet.{5} → ZFCSet.{5}} {f : ZFCSet.{5}}
    (hf : f ∈ zPiTel bs cod) :
    zLamTel bs (zAppTel f) = f :=
  zEtaTelAux bs [] hf

theorem zPiTelAux_empty_eq_zTrue (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    (hne : bs ≠ []) (hno : ¬ ∃ xs, ValidTelAux bs acc xs) (cod : List ZFCSet.{5} → ZFCSet.{5}) :
    zPiTelAux bs acc cod = zTrue := by
  induction bs generalizing acc cod with
  | nil => exact (hne rfl).elim
  | cons B Bs ih =>
    cases Bs with
    | nil =>
      apply zPi_eq_zTrue_of_empty
      intro b hb
      exact hno ⟨[b], hb, trivial⟩
    | cons B' Bs' =>
      have hInner : ∀ b, b ∈ B acc →
          zPiTelAux (B' :: Bs') (acc ++ [b]) (fun xs => cod (b :: xs)) = zTrue := by
        intro b hb
        exact ih (acc ++ [b]) (by intro h; cases h) (fun ⟨xs, hxs⟩ => hno ⟨b :: xs, hb, hxs⟩) _
      change zPi (B acc) (fun b => zPiTelAux (B' :: Bs') (acc ++ [b]) (fun xs => cod (b :: xs))) = zTrue
      unfold zPi
      have hPropAll : ∀ b, b ∈ B acc →
          zPiTelAux (B' :: Bs') (acc ++ [b]) (fun xs => cod (b :: xs)) ∈ zPropU := by
        intro b hb
        rw [hInner b hb]
        exact zTrue_mem_zPropU
      rw [if_pos hPropAll]
      refine (zProp_eq_iff.mpr ⟨fun _ => True.intro, fun _ b hb => ?_⟩).trans zProp_true
      dsimp only
      rw [hInner b hb]
      exact zMemSingleton.mpr rfl

theorem zPiTel_empty_eq_zTrue (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    (hne : bs ≠ []) (hno : ¬ ∃ xs, ValidTel bs xs) (cod : List ZFCSet.{5} → ZFCSet.{5}) :
    zPiTel bs cod = zTrue :=
  zPiTelAux_empty_eq_zTrue bs [] hne hno cod

theorem zLamTelAux_empty_eq_zStar (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    (hne : bs ≠ []) (hno : ¬ ∃ xs, ValidTelAux bs acc xs) (body : List ZFCSet.{5} → ZFCSet.{5}) :
    zLamTelAux bs acc body = zStar := by
  induction bs generalizing acc body with
  | nil => exact (hne rfl).elim
  | cons B Bs ih =>
    cases Bs with
    | nil =>
      apply zLam_eq_zStar_of_empty
      intro b hb
      exact hno ⟨[b], hb, trivial⟩
    | cons B' Bs' =>
      change zLam (B acc) (fun b => zLamTelAux (B' :: Bs') (acc ++ [b]) (fun xs => body (b :: xs))) = zStar
      unfold zLam
      rw [if_pos (fun b hb =>
        ih (acc ++ [b]) (by intro h; cases h) (fun ⟨xs, hxs⟩ => hno ⟨b :: xs, hb, hxs⟩) _)]

theorem zLamTel_empty_eq_zStar (bs : List (List ZFCSet.{5} → ZFCSet.{5}))
    (hne : bs ≠ []) (hno : ¬ ∃ xs, ValidTel bs xs) (body : List ZFCSet.{5} → ZFCSet.{5}) :
    zLamTel bs body = zStar :=
  zLamTelAux_empty_eq_zStar bs [] hne hno body

/-! ## 7. Semantic Descriptive Inductive Shapes (`FieldShape`, `CtorShape`, `IndShape`) -/

/-- One field of an inductive constructor in descriptive form (`KERNEL-0 §2.3`).
`pvals` lists the values of preceding `plain` fields in declaration order.
For `recField`, `bvals` lists the values of preceding local binders of that recursive field. -/
inductive FieldShape where
  | plain (dom : List ZFCSet.{5} → ZFCSet.{5})
  | recField
      (binders : List (List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}))
      (targetIdx : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5})

/-- Semantic shape of a single constructor: a dependent telescope of fields plus return index. -/
structure CtorShape where
  fields : List FieldShape
  retIdx : List ZFCSet.{5} → ZFCSet.{5}

/-- Semantic shape of an indexed inductive family (parameters already instantiated). -/
structure IndShape where
  idxSet : ZFCSet.{5}
  ctors : List CtorShape

/-- Number of recursive fields in a field list. -/
def countRecFields : List FieldShape → Nat
  | [] => 0
  | .plain _ :: rest => countRecFields rest
  | .recField _ _ :: rest => countRecFields rest + 1

/-- Number of plain fields in a field list. -/
def countPlainFields : List FieldShape → Nat
  | [] => 0
  | .plain _ :: rest => countPlainFields rest + 1
  | .recField _ _ :: rest => countPlainFields rest

/-- Extract the values of `plain` fields from a full constructor argument list. -/
def extractPlainVals : List FieldShape → List ZFCSet.{5} → List ZFCSet.{5}
  | [], _ => []
  | .plain _ :: rest, a :: args => a :: extractPlainVals rest args
  | .recField _ _ :: rest, _ :: args => extractPlainVals rest args
  | _, [] => []

/-- Validity of a constructor argument list `args` against `fs` relative to family `fam`. -/
def CtorFieldsValid (fam : ZFCSet.{5} → ZFCSet.{5}) :
    List FieldShape → List ZFCSet.{5} → List ZFCSet.{5} → Prop
  | [], _, [] => True
  | .plain dom :: rest, pvals, a :: args =>
      a ∈ dom pvals ∧ CtorFieldsValid fam rest (pvals ++ [a]) args
  | .recField binders targetIdx :: rest, pvals, f :: args =>
      f ∈ zPiTel (binders.map (fun B bvals => B pvals bvals))
            (fun bvals => fam (targetIdx pvals bvals)) ∧
      CtorFieldsValid fam rest pvals args
  | _, _, _ => False

/-- Validity of constructor arguments `args` for constructor `c` in family `fam`. -/
def CtorArgsValid (fam : ZFCSet.{5} → ZFCSet.{5}) (c : CtorShape)
    (args : List ZFCSet.{5}) : Prop :=
  CtorFieldsValid fam c.fields [] args

/-- Curried dependent product over a constructor's field telescope. -/
noncomputable def zFieldsPi (fam : ZFCSet.{5} → ZFCSet.{5}) :
    List FieldShape → List ZFCSet.{5} → List ZFCSet.{5} →
    (List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}) → ZFCSet.{5}
  | [], pvals, allArgs, cod => cod pvals allArgs
  | .plain dom :: rest, pvals, allArgs, cod =>
      zPi (dom pvals) (fun a => zFieldsPi fam rest (pvals ++ [a]) (allArgs ++ [a]) cod)
  | .recField binders targetIdx :: rest, pvals, allArgs, cod =>
      let bs := binders.map (fun B bvals => B pvals bvals)
      zPi (zPiTel bs (fun bvals => fam (targetIdx pvals bvals)))
        (fun f => zFieldsPi fam rest pvals (allArgs ++ [f]) cod)

/-- Curried lambda abstraction over a constructor's field telescope. -/
noncomputable def zFieldsLam (fam : ZFCSet.{5} → ZFCSet.{5}) :
    List FieldShape → List ZFCSet.{5} → List ZFCSet.{5} →
    (List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}) → ZFCSet.{5}
  | [], pvals, allArgs, body => body pvals allArgs
  | .plain dom :: rest, pvals, allArgs, body =>
      zLam (dom pvals) (fun a => zFieldsLam fam rest (pvals ++ [a]) (allArgs ++ [a]) body)
  | .recField binders targetIdx :: rest, pvals, allArgs, body =>
      let bs := binders.map (fun B bvals => B pvals bvals)
      zLam (zPiTel bs (fun bvals => fam (targetIdx pvals bvals)))
        (fun f => zFieldsLam fam rest pvals (allArgs ++ [f]) body)

/-- Curried constructor type `Π fields, fam (c.retIdx plainVals)`. -/
noncomputable def zCtorType (fam : ZFCSet.{5} → ZFCSet.{5}) (c : CtorShape) : ZFCSet.{5} :=
  zFieldsPi fam c.fields [] [] (fun pvals _ => fam (c.retIdx pvals))

/-- Dependent product binding all induction hypotheses (one per `recField`, after all fields). -/
noncomputable def zIhsPi (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5}) :
    List FieldShape → List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5}
  | [], _, _, cod => cod
  | .plain _ :: rest, pvals, a :: args, cod =>
      zIhsPi motive rest (pvals ++ [a]) args cod
  | .recField binders targetIdx :: rest, pvals, f :: args, cod =>
      let bs := binders.map (fun B bvals => B pvals bvals)
      zPi (zPiTel bs (fun bvals => motive (targetIdx pvals bvals) (zAppTel f bvals)))
        (fun _ => zIhsPi motive rest pvals args cod)
  | _, _, [], cod => cod

/-- Minor premise type for constructor `c` (`Π fields, Π ihs, motive (retIdx) (ctorVal args)`). -/
noncomputable def zMinorType (fam : ZFCSet.{5} → ZFCSet.{5})
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (ctorVal : List ZFCSet.{5} → ZFCSet.{5}) (c : CtorShape) : ZFCSet.{5} :=
  zFieldsPi fam c.fields [] [] (fun pvals allArgs =>
    zIhsPi motive c.fields [] allArgs (motive (c.retIdx pvals) (ctorVal allArgs)))

/-- Build the list of induction-hypothesis values for `ι`-reduction of constructor `c`. -/
noncomputable def zBuildRecIhs (recFn : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5}) :
    List FieldShape → List ZFCSet.{5} → List ZFCSet.{5} → List ZFCSet.{5}
  | [], _, _ => []
  | .plain _ :: rest, pvals, a :: args =>
      zBuildRecIhs recFn rest (pvals ++ [a]) args
  | .recField binders targetIdx :: rest, pvals, f :: args =>
      let bs := binders.map (fun B bvals => B pvals bvals)
      zLamTel bs (fun bvals => recFn (targetIdx pvals bvals) (zAppTel f bvals)) ::
        zBuildRecIhs recFn rest pvals args
  | _, _, [] => []

/-- Smallness of all constructor fields relative to a universe `U` (`CtorUnivOk` at `l > 0`). -/
def FieldsSmall (U : ZFCSet.{5}) : List FieldShape → List ZFCSet.{5} → Prop
  | [], _ => True
  | .plain dom :: rest, pvals =>
      dom pvals ∈ U ∧ ∀ p, p ∈ dom pvals → FieldsSmall U rest (pvals ++ [p])
  | .recField binders _ :: rest, pvals =>
      TelSmall U (binders.map (fun B bvals => B pvals bvals)) ∧ FieldsSmall U rest pvals

/-- Smallness of a constructor relative to `U`. -/
def CtorSmall (U : ZFCSet.{5}) (c : CtorShape) : Prop :=
  FieldsSmall U c.fields []

/-- Smallness of every constructor of an inductive shape relative to `U`. -/
def IndShapeSmall (U : ZFCSet.{5}) (S : IndShape) : Prop :=
  ∀ c, c ∈ S.ctors → CtorSmall U c

/-- Subsingleton side condition: every `plain` field domain of `c` belongs to `zPropU`. -/
def FieldsPlainProp : List FieldShape → List ZFCSet.{5} → Prop
  | [], _ => True
  | .plain dom :: rest, pvals =>
      dom pvals ∈ zPropU ∧ ∀ p, p ∈ dom pvals → FieldsPlainProp rest (pvals ++ [p])
  | .recField _ _ :: rest, pvals => FieldsPlainProp rest pvals

/-- Every `plain` field of constructor `c` lands in `zPropU` (matches `all_prop_fields` at `l = 0`). -/
def CtorPlainProp (c : CtorShape) : Prop :=
  FieldsPlainProp c.fields []

theorem zFieldsLam_mem_zFieldsPi {fam : ZFCSet.{5} → ZFCSet.{5}}
    (fs : List FieldShape) (pvals allArgs : List ZFCSet.{5})
    {cod body : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}}
    (h : ∀ args, CtorFieldsValid fam fs pvals args →
      body (pvals ++ extractPlainVals fs args) (allArgs ++ args) ∈
        cod (pvals ++ extractPlainVals fs args) (allArgs ++ args)) :
    zFieldsLam fam fs pvals allArgs body ∈ zFieldsPi fam fs pvals allArgs cod := by
  induction fs generalizing pvals allArgs with
  | nil =>
    simpa [zFieldsLam, zFieldsPi, extractPlainVals] using h [] trivial
  | cons f rest ih =>
    cases f with
    | plain dom =>
      refine zLam_mem_zPi (fun a ha => ih (pvals ++ [a]) (allArgs ++ [a]) (fun args hargs => ?_))
      have h1 := h (a :: args) ⟨ha, hargs⟩
      simpa [extractPlainVals, List.append_assoc] using h1
    | recField binders targetIdx =>
      refine zLam_mem_zPi (fun fn hfn => ih pvals (allArgs ++ [fn]) (fun args hargs => ?_))
      have h1 := h (fn :: args) ⟨hfn, hargs⟩
      simpa [extractPlainVals, List.append_assoc] using h1

theorem zAppTel_zFieldsLam {fam : ZFCSet.{5} → ZFCSet.{5}}
    (fs : List FieldShape) (pvals allArgs args : List ZFCSet.{5})
    {body : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}}
    (hargs : CtorFieldsValid fam fs pvals args) :
    zAppTel (zFieldsLam fam fs pvals allArgs body) args =
      body (pvals ++ extractPlainVals fs args) (allArgs ++ args) := by
  induction fs generalizing pvals allArgs args with
  | nil =>
    cases args with
    | nil => simp [zFieldsLam, zAppTel, extractPlainVals]
    | cons _ _ => exact hargs.elim
  | cons f rest ih =>
    cases args with
    | nil =>
      cases f <;> exact hargs.elim
    | cons a args =>
      cases f with
      | plain dom =>
        change zAppTel (zApp (zLam (dom pvals) _) a) args = _
        rw [zBeta hargs.1, ih (pvals ++ [a]) (allArgs ++ [a]) args hargs.2]
        simp [extractPlainVals, List.append_assoc]
      | recField binders targetIdx =>
        change zAppTel (zApp (zLam _ _) a) args = _
        rw [zBeta hargs.1, ih pvals (allArgs ++ [a]) args hargs.2]
        simp [extractPlainVals, List.append_assoc]

theorem zAppTel_zFieldsPi_mem {fam : ZFCSet.{5} → ZFCSet.{5}}
    (fs : List FieldShape) (pvals allArgs args : List ZFCSet.{5})
    {cod : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}} {fn : ZFCSet.{5}}
    (hfn : fn ∈ zFieldsPi fam fs pvals allArgs cod)
    (hargs : CtorFieldsValid fam fs pvals args) :
    zAppTel fn args ∈ cod (pvals ++ extractPlainVals fs args) (allArgs ++ args) := by
  induction fs generalizing pvals allArgs args fn with
  | nil =>
    cases args with
    | nil => simpa [zFieldsPi, zAppTel, extractPlainVals] using hfn
    | cons _ _ => exact hargs.elim
  | cons f rest ih =>
    cases args with
    | nil =>
      cases f <;> exact hargs.elim
    | cons a args =>
      cases f with
      | plain dom =>
        have hstep := ih (pvals ++ [a]) (allArgs ++ [a]) args (zApp_mem hfn hargs.1) hargs.2
        simpa [extractPlainVals, List.append_assoc] using hstep
      | recField binders targetIdx =>
        have hstep := ih pvals (allArgs ++ [a]) args (zApp_mem hfn hargs.1) hargs.2
        simpa [extractPlainVals, List.append_assoc] using hstep

theorem zFieldsPi_mem_zPropU {fam : ZFCSet.{5} → ZFCSet.{5}}
    (fs : List FieldShape) (pvals allArgs : List ZFCSet.{5})
    {cod : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}}
    (hcod : ∀ args, CtorFieldsValid fam fs pvals args →
      cod (pvals ++ extractPlainVals fs args) (allArgs ++ args) ∈ zPropU) :
    zFieldsPi fam fs pvals allArgs cod ∈ zPropU := by
  induction fs generalizing pvals allArgs with
  | nil => simpa [zFieldsPi, extractPlainVals] using hcod [] trivial
  | cons f rest ih =>
    cases f with
    | plain dom =>
      refine zPi_mem_zPropU (fun a ha => ih (pvals ++ [a]) (allArgs ++ [a]) (fun args hargs => ?_))
      have h1 := hcod (a :: args) ⟨ha, hargs⟩
      simpa [extractPlainVals, List.append_assoc] using h1
    | recField binders targetIdx =>
      refine zPi_mem_zPropU (fun fn hfn => ih pvals (allArgs ++ [fn]) (fun args hargs => ?_))
      have h1 := hcod (fn :: args) ⟨hfn, hargs⟩
      simpa [extractPlainVals, List.append_assoc] using h1

/-! ## 8. Level-0 (`zPropU`) Impredicative Inductive Families (Knaster–Tarski `lfp`) -/

/-- Monotone step condition for a predicate `P : ZFCSet.{5} → Prop` on one constructor's fields. -/
def PropFieldsSat (P : ZFCSet.{5} → Prop) :
    List FieldShape → List ZFCSet.{5} → List ZFCSet.{5} → Prop
  | [], pvals, pvalsOut => pvalsOut = pvals
  | .plain dom :: rest, pvals, pvalsOut =>
      ∃ a, a ∈ dom pvals ∧ PropFieldsSat P rest (pvals ++ [a]) pvalsOut
  | .recField binders targetIdx :: rest, pvals, pvalsOut =>
      (∀ bvals, ValidTel (binders.map (fun B xs => B pvals xs)) bvals →
        P (targetIdx pvals bvals)) ∧
      PropFieldsSat P rest pvals pvalsOut

/-- Predicate `P` is closed under all constructors of `S`. -/
def PropIndClosed (S : IndShape) (P : ZFCSet.{5} → Prop) : Prop :=
  ∀ c, c ∈ S.ctors → ∀ pvals, PropFieldsSat P c.fields [] pvals → P (c.retIdx pvals)

/-- Impredicative Knaster–Tarski least fixed point of `S` in `ZFCSet.{5} → Prop`. -/
def PropIndPred (S : IndShape) (idx : ZFCSet.{5}) : Prop :=
  ∀ P : ZFCSet.{5} → Prop, PropIndClosed S P → P idx

theorem PropFieldsSat.mono {P Q : ZFCSet.{5} → Prop} (hPQ : ∀ x, P x → Q x) :
    ∀ {fs pvals pvalsOut}, PropFieldsSat P fs pvals pvalsOut → PropFieldsSat Q fs pvals pvalsOut
  | [], _, _, h => h
  | .plain _ :: _, _, _, ⟨a, ha, hr⟩ => ⟨a, ha, PropFieldsSat.mono hPQ hr⟩
  | .recField _ _ :: _, _, _, ⟨hrec, hr⟩ =>
      ⟨fun bvals hb => hPQ _ (hrec bvals hb), PropFieldsSat.mono hPQ hr⟩

/-- `PropIndPred S` is itself closed under all constructors of `S` (Knaster–Tarski fixpoint). -/
theorem propIndPred_closed (S : IndShape) : PropIndClosed S (PropIndPred S) := by
  intro c hc pvals hsat P hP
  exact hP c hc pvals (PropFieldsSat.mono (fun x hx => hx P hP) hsat)

/-- Knaster–Tarski least fixed point theorem: `PropIndPred S` is the least `PropIndClosed` predicate. -/
theorem zPropInd_lfp (S : IndShape) (idx : ZFCSet.{5}) :
    PropIndPred S idx ↔ ∀ P : ZFCSet.{5} → Prop, PropIndClosed S P → P idx :=
  Iff.rfl

/-- Inversion (fixpoint equation) for `PropIndPred S`. -/
theorem propIndPred_inv {S : IndShape} {idx : ZFCSet.{5}} (h : PropIndPred S idx) :
    ∃ c, c ∈ S.ctors ∧ ∃ pvals, PropFieldsSat (PropIndPred S) c.fields [] pvals ∧
      idx = c.retIdx pvals := by
  let Q : ZFCSet.{5} → Prop := fun i =>
    ∃ c, c ∈ S.ctors ∧ ∃ pvals, PropFieldsSat (PropIndPred S) c.fields [] pvals ∧
      i = c.retIdx pvals
  have hQsub : ∀ x, Q x → PropIndPred S x := by
    intro x ⟨c, hc, pvals, hsat, hx⟩; subst hx
    exact propIndPred_closed S c hc pvals hsat
  exact h Q (fun c hc pvals hsat => ⟨c, hc, pvals, PropFieldsSat.mono hQsub hsat, rfl⟩)

/-- Level-0 semantic inductive family in `zPropU`. -/
noncomputable def zPropIndFamily (S : IndShape) (idx : ZFCSet.{5}) : ZFCSet.{5} :=
  zProp (PropIndPred S idx)

theorem zPropIndFamily_mem_zPropU (S : IndShape) (idx : ZFCSet.{5}) :
    zPropIndFamily S idx ∈ zPropU :=
  zProp_mem_zPropU _

theorem zPropIndFamily_mem_zU (S : IndShape) (idx : ZFCSet.{5}) (n : Nat) :
    zPropIndFamily S idx ∈ zU n :=
  zProp_mem_zU n _

theorem zPropIndFamily_mem_zPropU_on_idxSet (S : IndShape) :
    ∀ idx, idx ∈ S.idxSet → zPropIndFamily S idx ∈ zPropU :=
  fun idx _ => zPropIndFamily_mem_zPropU S idx

theorem zMemPropIndFamily {S : IndShape} {idx x : ZFCSet.{5}} :
    x ∈ zPropIndFamily S idx ↔ x = zStar ∧ PropIndPred S idx :=
  zMemProp

private theorem ctorFieldsValid_to_propFieldsSat (S : IndShape)
    {fs : List FieldShape} {pvals args : List ZFCSet.{5}}
    (h : CtorFieldsValid (zPropIndFamily S) fs pvals args) :
    PropFieldsSat (PropIndPred S) fs pvals (pvals ++ extractPlainVals fs args) := by
  induction fs generalizing pvals args with
  | nil =>
    cases args with
    | nil => simp [PropFieldsSat, extractPlainVals]
    | cons _ _ => exact h.elim
  | cons f rest ih =>
    cases args with
    | nil =>
      cases f <;> exact h.elim
    | cons a args =>
      cases f with
      | plain dom =>
        refine ⟨a, h.1, ?_⟩
        have hstep := ih h.2
        simpa [extractPlainVals, List.append_assoc] using hstep
      | recField binders targetIdx =>
        refine ⟨fun bvals hb => ?_, ih h.2⟩
        have happ := zAppTel_mem (binders.map (fun B xs => B pvals xs)) h.1 hb
        exact (zMemPropIndFamily.mp happ).2

/-- Constructor introduction for `zPropIndFamily`. -/
theorem zPropIndCtor_mem (S : IndShape) (c : Fin S.ctors.length) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zPropIndFamily S) (S.ctors[c]) args) :
    zStar ∈ zPropIndFamily S ((S.ctors[c]).retIdx (extractPlainVals (S.ctors[c]).fields args)) := by
  refine zMemPropIndFamily.mpr ⟨rfl, ?_⟩
  have hsat := ctorFieldsValid_to_propFieldsSat S hArgs
  simpa using propIndPred_closed S (S.ctors[c]) (List.getElem_mem c.isLt) _ hsat

/-- Curried constructor typing for `zPropIndFamily`: every `Prop` constructor is `zStar`. -/
theorem zPropIndCtor_curried_mem (S : IndShape) (c : Fin S.ctors.length) :
    zStar ∈ zCtorType (zPropIndFamily S) (S.ctors[c]) := by
  have hPiProp : zCtorType (zPropIndFamily S) (S.ctors[c]) ∈ zPropU :=
    zFieldsPi_mem_zPropU _ _ _ (fun _ _ => zPropIndFamily_mem_zPropU S _)
  have hLamMem : zFieldsLam (zPropIndFamily S) (S.ctors[c]).fields [] [] (fun _ _ => zStar) ∈
      zCtorType (zPropIndFamily S) (S.ctors[c]) := by
    apply zFieldsLam_mem_zFieldsPi
    intro args hargs
    simpa using zPropIndCtor_mem S c args hargs
  exact zStar_mem_of_zPropU_inhabited hPiProp hLamMem

/-! ### `Prop`-motive elimination (arbitrary `Prop` inductives: `Or`, `Exists`, `Trace`, `LTrace`) -/

private theorem propFieldsSat_to_ctorArgs_and_ihs (S : IndShape)
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    {fs : List FieldShape} {pvals pvalsOut : List ZFCSet.{5}}
    (hsat : PropFieldsSat (fun i => PropIndPred S i ∧ zStar ∈ motive i zStar) fs pvals pvalsOut) :
    ∃ args : List ZFCSet.{5},
      CtorFieldsValid (zPropIndFamily S) fs pvals args ∧
      pvalsOut = pvals ++ extractPlainVals fs args ∧
      ∀ (fn cod : ZFCSet.{5}),
        fn ∈ zIhsPi motive fs pvals args cod →
        zAppTel fn (zBuildRecIhs (fun _ _ => zStar) fs pvals args) ∈ cod := by
  induction fs generalizing pvals with
  | nil =>
    exact ⟨[], trivial, by simpa [extractPlainVals] using hsat, fun _ _ hfn => hfn⟩
  | cons f rest ih =>
    cases f with
    | plain _ =>
      obtain ⟨a, ha, hrest⟩ := hsat
      obtain ⟨args, hvalid, hout, hih⟩ := ih hrest
      refine ⟨a :: args, ⟨ha, hvalid⟩, ?_, fun fn cod hfn => hih fn cod hfn⟩
      simpa [extractPlainVals, List.append_assoc] using hout
    | recField binders targetIdx =>
      obtain ⟨hrec, hrest⟩ := hsat
      obtain ⟨args, hvalid, hout, hih⟩ := ih hrest
      let bs := binders.map (fun B xs => B pvals xs)
      have hRecMem : zStar ∈ zPiTel bs (fun bvals => zPropIndFamily S (targetIdx pvals bvals)) := by
        have hPiProp : zPiTel bs (fun bvals => zPropIndFamily S (targetIdx pvals bvals)) ∈ zPropU :=
          zPiTel_mem_zPropU bs (fun _ _ => zPropIndFamily_mem_zPropU S _)
        have hLam : zLamTel bs (fun _ => zStar) ∈
            zPiTel bs (fun bvals => zPropIndFamily S (targetIdx pvals bvals)) :=
          zLamTel_mem_zPiTel bs (fun bvals hb =>
            zMemPropIndFamily.mpr ⟨rfl, (hrec bvals hb).1⟩)
        exact zStar_mem_of_zPropU_inhabited hPiProp hLam
      refine ⟨zStar :: args, ⟨hRecMem, hvalid⟩, hout, fun fn cod hfn => ?_⟩
      have hIhMem : zLamTel bs (fun _ => zStar) ∈
          zPiTel bs (fun bvals => motive (targetIdx pvals bvals) (zAppTel zStar bvals)) := by
        refine zLamTel_mem_zPiTel bs (fun bvals hb => ?_)
        rw [zAppTel_zStar]
        exact (hrec bvals hb).2
      exact hih (zApp fn (zLamTel bs (fun _ => zStar))) cod (zApp_mem hfn hIhMem)

/-- `Prop`-motive elimination for any level-0 inductive family `S`. -/
theorem zPropInd_propElim_mem (S : IndShape)
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (hMotive : ∀ idx p, p ∈ zPropIndFamily S idx → motive idx p ∈ zPropU)
    (minors : Fin S.ctors.length → ZFCSet.{5})
    (hMinors : ∀ c, minors c ∈ zMinorType (zPropIndFamily S) motive (fun _ => zStar) (S.ctors[c]))
    (idx p : ZFCSet.{5}) (hp : p ∈ zPropIndFamily S idx) :
    zStar ∈ motive idx p := by
  obtain ⟨hpStar, hpred⟩ := zMemPropIndFamily.mp hp; subst hpStar
  suffices h : PropIndPred S idx ∧ zStar ∈ motive idx zStar from h.2
  refine hpred (fun i => PropIndPred S i ∧ zStar ∈ motive i zStar) ?_
  intro c hc pvals hsat
  obtain ⟨ci, hci⟩ : ∃ ci : Fin S.ctors.length, S.ctors[ci] = c := by
    have ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hc
    exact ⟨⟨k, hk⟩, hget⟩
  subst hci
  obtain ⟨args, hvalid, hout, hih⟩ := propFieldsSat_to_ctorArgs_and_ihs S motive hsat
  have hPredRet : PropIndPred S ((S.ctors[ci]).retIdx pvals) := by
    rw [hout]
    simpa using (zMemPropIndFamily.mp (zPropIndCtor_mem S ci args hvalid)).2
  have hFieldsApp := zAppTel_zFieldsPi_mem (S.ctors[ci]).fields [] [] args (hMinors ci) hvalid
  have hRes := hih _ _ hFieldsApp
  have hRes' : zAppTel (zAppTel (minors ci) args)
      (zBuildRecIhs (fun _ _ => zStar) (S.ctors[ci]).fields [] args) ∈
      motive ((S.ctors[ci]).retIdx pvals) zStar := by
    simpa [hout] using hRes
  exact ⟨hPredRet, zStar_mem_of_zPropU_inhabited
    (hMotive _ _ (zMemPropIndFamily.mpr ⟨rfl, hPredRet⟩)) hRes'⟩

/-- Exact `ι`-reduction for `Prop`-motive elimination on any level-0 inductive family `S`. -/
theorem zPropInd_propElim_iota (S : IndShape)
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (hMotive : ∀ idx p, p ∈ zPropIndFamily S idx → motive idx p ∈ zPropU)
    (minors : Fin S.ctors.length → ZFCSet.{5})
    (hMinors : ∀ c, minors c ∈ zMinorType (zPropIndFamily S) motive (fun _ => zStar) (S.ctors[c]))
    (c : Fin S.ctors.length) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zPropIndFamily S) (S.ctors[c]) args) :
    zStar = zAppTel (minors c)
      (args ++ zBuildRecIhs (fun _ _ => zStar) (S.ctors[c]).fields [] args) := by
  have hFieldsApp := zAppTel_zFieldsPi_mem (S.ctors[c]).fields [] [] args (hMinors c) hArgs
  have hStep : ∀ (fs : List FieldShape) (pvals as : List ZFCSet.{5}) (fn cod : ZFCSet.{5}),
      CtorFieldsValid (zPropIndFamily S) fs pvals as →
      fn ∈ zIhsPi motive fs pvals as cod →
      zAppTel fn (zBuildRecIhs (fun _ _ => zStar) fs pvals as) ∈ cod := by
    intro fs
    induction fs with
    | nil =>
      intro _ as fn cod hval hfn
      cases as with
      | nil => exact hfn
      | cons _ _ => exact hval.elim
    | cons f rest ih =>
      intro pvals as fn cod hval hfn
      cases as with
      | nil => cases f <;> exact hval.elim
      | cons a as =>
        cases f with
        | plain _ => exact ih (pvals ++ [a]) as fn cod hval.2 hfn
        | recField binders targetIdx =>
          let bs := binders.map (fun B xs => B pvals xs)
          have hIhMem : zLamTel bs (fun _ => zStar) ∈
              zPiTel bs (fun bvals => motive (targetIdx pvals bvals) (zAppTel a bvals)) := by
            refine zLamTel_mem_zPiTel bs (fun bvals hb => ?_)
            exact zPropInd_propElim_mem S motive hMotive minors hMinors
              (targetIdx pvals bvals) (zAppTel a bvals) (zAppTel_mem bs hval.1 hb)
          exact ih pvals as _ cod hval.2 (zApp_mem hfn hIhMem)
  have hRes := hStep (S.ctors[c]).fields [] args _ _ hArgs hFieldsApp
  rw [zAppTel_append]
  have hCtorMem := zPropIndCtor_mem S c args hArgs
  exact (zMemPropUEqStar (hMotive _ _ hCtorMem) (by simpa using hRes)).symm

/-! ### Empty `Prop` Large Elimination (`False`) -/

/-- Any level-0 inductive family with `ctors = []` is literally `zEmpty` at every index. -/
theorem zPropEmpty_eq_empty (S : IndShape) (hEmpty : S.ctors = []) (idx : ZFCSet.{5}) :
    zPropIndFamily S idx = zEmpty := by
  apply zEqEmptyIff.mpr
  intro x hx
  obtain ⟨_, hpred⟩ := zMemPropIndFamily.mp hx
  obtain ⟨c, hc, _⟩ := propIndPred_inv hpred
  rw [hEmpty] at hc
  cases hc

/-- Large elimination for empty level-0 inductive families into any motive at any level. -/
theorem zPropEmpty_elim (S : IndShape) (hEmpty : S.ctors = [])
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5}) (idx p : ZFCSet.{5})
    (hp : p ∈ zPropIndFamily S idx) : zEmpty ∈ motive idx p :=
  (zNotMemEmpty p (zPropEmpty_eq_empty S hEmpty idx ▸ hp)).elim

/-! ### Subsingleton `Prop` Large Elimination (`Eq`, `And`, `True`, and recursive subsingletons) -/

private theorem replicate_add {α : Type u} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Recursor for a single-constructor `Prop` inductive with all-`Prop` fields, targeting
arbitrary motives at any universe level `0` through `3`. -/
noncomputable def zPropSubsingletonRec (c : CtorShape) (minor : ZFCSet.{5})
    (_idx _major : ZFCSet.{5}) : ZFCSet.{5} :=
  zAppTel minor (List.replicate (c.fields.length + countRecFields c.fields) zStar)

/-- Every `recField` in `fs` (evaluated along `zStar` plain values) has a non-empty binder
telescope with no valid binder tuple. -/
private def RecTelsEmpty : List FieldShape → List ZFCSet.{5} → Prop
  | [], _ => True
  | .plain _ :: rest, pvals => RecTelsEmpty rest (pvals ++ [zStar])
  | .recField binders _ :: rest, pvals =>
      binders ≠ [] ∧ (¬ ∃ bvals, ValidTel (binders.map (fun B xs => B pvals xs)) bvals) ∧
      RecTelsEmpty rest pvals

/-- Every `plain` field domain in `fs` (along `zStar` plain values) is inhabited by `zStar`. -/
private def PlainDomainsInhab : List FieldShape → List ZFCSet.{5} → Prop
  | [], _ => True
  | .plain dom :: rest, pvals => zStar ∈ dom pvals ∧ PlainDomainsInhab rest (pvals ++ [zStar])
  | .recField _ _ :: rest, pvals => PlainDomainsInhab rest pvals

private theorem propFieldsSat_plainProp_unique {P : ZFCSet.{5} → Prop}
    {fs : List FieldShape} {pvals pvalsOut : List ZFCSet.{5}}
    (hProp : FieldsPlainProp fs pvals) (hsat : PropFieldsSat P fs pvals pvalsOut) :
    pvalsOut = pvals ++ List.replicate (countPlainFields fs) zStar ∧
    PlainDomainsInhab fs pvals := by
  induction fs generalizing pvals with
  | nil =>
    exact ⟨by simpa [countPlainFields] using hsat, trivial⟩
  | cons f rest ih =>
    cases f with
    | plain _ =>
      obtain ⟨a, ha, hrest⟩ := hsat
      have haStar : a = zStar := zMemPropUEqStar hProp.1 ha
      subst haStar
      obtain ⟨hout, hinhab⟩ := ih (hProp.2 zStar ha) hrest
      refine ⟨?_, ⟨ha, hinhab⟩⟩
      rw [hout]
      simp [countPlainFields, List.replicate_succ, List.append_assoc]
    | recField _ _ =>
      exact ih hProp hsat.2

private theorem propFieldsSat_recTelsEmpty_of_no_self {P : ZFCSet.{5} → Prop}
    {fs : List FieldShape} {pvals pvalsOut : List ZFCSet.{5}}
    (hProp : FieldsPlainProp fs pvals)
    (hNoP : ∀ x, ¬ P x)
    (hsat : PropFieldsSat P fs pvals pvalsOut) :
    RecTelsEmpty fs pvals := by
  induction fs generalizing pvals with
  | nil => trivial
  | cons f rest ih =>
    cases f with
    | plain _ =>
      obtain ⟨a, ha, hrest⟩ := hsat
      have haStar : a = zStar := zMemPropUEqStar hProp.1 ha
      subst haStar
      exact ih (hProp.2 zStar ha) hrest
    | recField binders _ =>
      have hno : ¬ ∃ bvals, ValidTel (binders.map (fun B xs => B pvals xs)) bvals :=
        fun ⟨bvals, hb⟩ => hNoP _ (hsat.1 bvals hb)
      have hne : binders ≠ [] := fun hnil => by
        subst hnil
        exact hno ⟨[], trivial⟩
      exact ⟨hne, hno, ih hProp hsat.2⟩

/-- Key structural theorem for single-constructor all-`Prop`-field inductives: whenever
`PropIndPred S idx` holds, `idx` is uniquely determined, every plain domain contains `zStar`,
and every recursive field's binder telescope is empty (otherwise well-foundedness fails). -/
private theorem propSubsingleton_inversion (S : IndShape) (c : CtorShape)
    (hOne : S.ctors = [c]) (hPlainProp : CtorPlainProp c)
    {idx : ZFCSet.{5}} (hpred : PropIndPred S idx) :
    idx = c.retIdx (List.replicate (countPlainFields c.fields) zStar) ∧
    PlainDomainsInhab c.fields [] ∧
    RecTelsEmpty c.fields [] := by
  let Q : ZFCSet.{5} → Prop := fun i =>
    i = c.retIdx (List.replicate (countPlainFields c.fields) zStar) ∧
    PlainDomainsInhab c.fields [] ∧
    RecTelsEmpty c.fields []
  refine hpred Q ?_
  intro c' hc' pvals hsat
  rw [hOne] at hc'
  have hcEq : c' = c := List.mem_singleton.mp hc'
  cases hcEq
  obtain ⟨hpvals, hinhab⟩ := propFieldsSat_plainProp_unique hPlainProp hsat
  refine ⟨by simpa using congrArg c.retIdx hpvals, hinhab, ?_⟩
  by_cases hAny : ∃ i, Q i
  · obtain ⟨_, _, _, hRec⟩ := hAny
    exact hRec
  · exact propFieldsSat_recTelsEmpty_of_no_self hPlainProp (fun x hx => hAny ⟨x, hx⟩) hsat

private theorem ctorArgsValid_replicate_zStar (S : IndShape)
    {fs : List FieldShape} {pvals : List ZFCSet.{5}}
    (hInhab : PlainDomainsInhab fs pvals) (hEmpty : RecTelsEmpty fs pvals) :
    CtorFieldsValid (zPropIndFamily S) fs pvals (List.replicate fs.length zStar) := by
  induction fs generalizing pvals with
  | nil => trivial
  | cons f rest ih =>
    cases f with
    | plain _ =>
      exact ⟨hInhab.1, ih hInhab.2 hEmpty⟩
    | recField _ _ =>
      refine ⟨?_, ih hInhab hEmpty.2.2⟩
      rw [zPiTel_empty_eq_zTrue _ (by intro h; exact hEmpty.1 (List.map_eq_nil_iff.mp h)) hEmpty.2.1]
      exact zMemSingleton.mpr rfl

private theorem extractPlainVals_replicate_zStar (fs : List FieldShape) :
    extractPlainVals fs (List.replicate fs.length zStar) =
      List.replicate (countPlainFields fs) zStar := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    cases f with
    | plain _ =>
      rw [List.length_cons, List.replicate_succ]
      change zStar :: extractPlainVals rest (List.replicate rest.length zStar) = _
      rw [ih, countPlainFields, List.replicate_succ]
    | recField _ _ =>
      rw [List.length_cons, List.replicate_succ]
      exact ih

private theorem zIhsPi_apply_replicate_zStar (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    {fs : List FieldShape} {pvals : List ZFCSet.{5}} {fn cod : ZFCSet.{5}}
    (hEmpty : RecTelsEmpty fs pvals)
    (hfn : fn ∈ zIhsPi motive fs pvals (List.replicate fs.length zStar) cod) :
    zAppTel fn (List.replicate (countRecFields fs) zStar) ∈ cod := by
  induction fs generalizing pvals fn with
  | nil => exact hfn
  | cons f rest ih =>
    rw [List.length_cons, List.replicate_succ] at hfn
    cases f with
    | plain _ =>
      exact ih hEmpty hfn
    | recField binders targetIdx =>
      dsimp only [zIhsPi] at hfn
      have hDomEq : zPiTel (binders.map (fun B xs => B pvals xs))
          (fun bvals => motive (targetIdx pvals bvals) (zAppTel zStar bvals)) = zTrue :=
        zPiTel_empty_eq_zTrue _ (by intro h; exact hEmpty.1 (List.map_eq_nil_iff.mp h)) hEmpty.2.1 _
      have hStarDom : zStar ∈ zPiTel (binders.map (fun B xs => B pvals xs))
          (fun bvals => motive (targetIdx pvals bvals) (zAppTel zStar bvals)) :=
        hDomEq ▸ zMemSingleton.mpr rfl
      have hApp := zApp_mem hfn hStarDom
      have hstep := ih hEmpty.2.2 hApp
      simpa [countRecFields, List.replicate_succ] using hstep

private theorem ctorFieldsValid_plainProp_eq_replicate (S : IndShape)
    {fs : List FieldShape} {pvals args : List ZFCSet.{5}}
    (hProp : FieldsPlainProp fs pvals)
    (hArgs : CtorFieldsValid (zPropIndFamily S) fs pvals args) :
    args = List.replicate fs.length zStar := by
  induction fs generalizing pvals args with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => exact hArgs.elim
  | cons f rest ih =>
    cases args with
    | nil => cases f <;> exact hArgs.elim
    | cons a args =>
      cases f with
      | plain _ =>
        have haStar : a = zStar := zMemPropUEqStar hProp.1 hArgs.1
        subst haStar
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (zStar :: ·) (ih (hProp.2 zStar hArgs.1) hArgs.2)
      | recField binders targetIdx =>
        have hPiProp : zPiTel (binders.map (fun B xs => B pvals xs))
            (fun bvals => zPropIndFamily S (targetIdx pvals bvals)) ∈ zPropU :=
          zPiTel_mem_zPropU _ (fun _ _ => zPropIndFamily_mem_zPropU S _)
        have haStar : a = zStar := zMemPropUEqStar hPiProp hArgs.1
        subst haStar
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (zStar :: ·) (ih hProp hArgs.2)

private theorem zBuildRecIhs_of_recTelsEmpty (recFn : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    {fs : List FieldShape} {pvals : List ZFCSet.{5}}
    (hEmpty : RecTelsEmpty fs pvals) :
    zBuildRecIhs recFn fs pvals (List.replicate fs.length zStar) =
      List.replicate (countRecFields fs) zStar := by
  induction fs generalizing pvals with
  | nil => rfl
  | cons f rest ih =>
    rw [List.length_cons, List.replicate_succ]
    cases f with
    | plain _ => exact ih hEmpty
    | recField binders targetIdx =>
      have hLam : zLamTel (binders.map (fun B xs => B pvals xs))
          (fun bvals => recFn (targetIdx pvals bvals) (zAppTel zStar bvals)) = zStar :=
        zLamTel_empty_eq_zStar _ (by intro h; exact hEmpty.1 (List.map_eq_nil_iff.mp h)) hEmpty.2.1 _
      change zLamTel _ _ :: zBuildRecIhs recFn rest pvals (List.replicate rest.length zStar) = _
      rw [hLam, ih hEmpty.2.2]
      simp [countRecFields, List.replicate_succ]

/-- Large elimination typing for single-constructor all-`Prop`-field inductives (`Eq`, `And`,
`True`, and recursive subsingletons) into arbitrary motives at any universe level. -/
theorem zPropSubsingleton_largeElim_mem (S : IndShape) (c : CtorShape)
    (hOne : S.ctors = [c]) (hPlainProp : CtorPlainProp c)
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (minor : ZFCSet.{5})
    (hMinor : minor ∈ zMinorType (zPropIndFamily S) motive (fun _ => zStar) c)
    (idx p : ZFCSet.{5}) (hp : p ∈ zPropIndFamily S idx) :
    zPropSubsingletonRec c minor idx p ∈ motive idx p := by
  obtain ⟨hpStar, hpred⟩ := zMemPropIndFamily.mp hp; subst hpStar
  obtain ⟨hIdx, hInhab, hEmpty⟩ := propSubsingleton_inversion S c hOne hPlainProp hpred
  have hArgsValid := ctorArgsValid_replicate_zStar S hInhab hEmpty
  have hFieldsApp := zAppTel_zFieldsPi_mem c.fields [] [] (List.replicate c.fields.length zStar)
    hMinor hArgsValid
  have hIhsApp := zIhsPi_apply_replicate_zStar motive hEmpty hFieldsApp
  unfold zPropSubsingletonRec
  rw [replicate_add, zAppTel_append, hIdx]
  simpa [extractPlainVals_replicate_zStar] using hIhsApp

/-- Exact `ι`-reduction for single-constructor all-`Prop`-field large elimination. -/
theorem zPropSubsingleton_largeElim_iota (S : IndShape) (c : CtorShape)
    (hOne : S.ctors = [c]) (hPlainProp : CtorPlainProp c)
    (minor : ZFCSet.{5}) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zPropIndFamily S) c args) :
    zPropSubsingletonRec c minor
      (c.retIdx (extractPlainVals c.fields args)) zStar =
    zAppTel minor
      (args ++ zBuildRecIhs (zPropSubsingletonRec c minor) c.fields [] args) := by
  have hArgsEq : args = List.replicate c.fields.length zStar :=
    ctorFieldsValid_plainProp_eq_replicate S hPlainProp hArgs
  have hSat := ctorFieldsValid_to_propFieldsSat S hArgs
  have hPred : PropIndPred S (c.retIdx (extractPlainVals c.fields args)) := by
    have hcMem : c ∈ S.ctors := hOne ▸ List.mem_singleton_self c
    simpa using propIndPred_closed S c hcMem _ hSat
  obtain ⟨_, _, hEmpty⟩ := propSubsingleton_inversion S c hOne hPlainProp hPred
  rw [hArgsEq, zBuildRecIhs_of_recTelsEmpty _ hEmpty]
  unfold zPropSubsingletonRec
  rw [replicate_add]

/-! ## 9. Level `1..5` Indexed Inductive Families (`WTree` in `Type (l - 1)`) -/

/-- Smallness interface for a universe `carrier : ZFCSet.{5}` whose sets have canonical `Type u`
element bijections (instantiated at `u = 0, 1, 2, 3, 4` for `zU 1 .. zU 5`). -/
structure SmallUniv (carrier : ZFCSet.{5}) : Type (max 6 (u + 1)) where
  Elem : (D : ZFCSet.{5}) → D ∈ carrier → Type u
  val : ∀ {D hD}, Elem D hD → ZFCSet.{5}
  val_mem : ∀ {D hD} (e : Elem D hD), val e ∈ D
  val_inj : ∀ {D hD} {e₁ e₂ : Elem D hD}, val e₁ = val e₂ → e₁ = e₂
  val_surj : ∀ {D hD} {x : ZFCSet.{5}}, x ∈ D → ∃ e : Elem D hD, val e = x
  collect : (I : Type u) → (I → ZFCSet.{5}) → ZFCSet.{5}
  mem_collect : ∀ {I f x}, x ∈ collect I f ↔ ∃ i : I, x = f i
  collect_mem : ∀ {I f}, (∀ i : I, f i ∈ carrier) → collect I f ∈ carrier
  trans : ∀ {x y}, x ∈ y → y ∈ carrier → x ∈ carrier
  empty_mem : zEmpty ∈ carrier
  star_mem : zStar ∈ carrier
  pair_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → zPair x y ∈ carrier
  tag_mem : ∀ k {x}, x ∈ carrier → zTag k x ∈ carrier
  tuple_mem : ∀ {xs}, (∀ x, x ∈ xs → x ∈ carrier) → zTuple xs ∈ carrier
  lam_mem : ∀ {A f}, A ∈ carrier → (∀ a, a ∈ A → f a ∈ carrier) → zLam A f ∈ carrier

/-- Construct the canonical `Type u` element bijection for any `D` lifted from `ZFCSet.{u}`. -/
private noncomputable def mkSmallElem {D : ZFCSet.{5}} (liftFn : ZFCSet.{u} → ZFCSet.{5})
    (hD : ∃ a : ZFCSet.{u}, D = liftFn a) : Type u :=
  let a := Classical.choose hD
  Quot (fun i j : a.Idx => liftFn (a.elem i) = liftFn (a.elem j))

private noncomputable def mkSmallElemVal {D : ZFCSet.{5}} (liftFn : ZFCSet.{u} → ZFCSet.{5})
    (hD : ∃ a : ZFCSet.{u}, D = liftFn a) : mkSmallElem liftFn hD → ZFCSet.{5} :=
  Quot.lift (fun i => liftFn ((Classical.choose hD).elem i)) (fun _ _ h => h)

private theorem mkSmallElemVal_inj {D : ZFCSet.{5}} (liftFn : ZFCSet.{u} → ZFCSet.{5})
    (hD : ∃ a : ZFCSet.{u}, D = liftFn a) {e₁ e₂ : mkSmallElem liftFn hD}
    (h : mkSmallElemVal liftFn hD e₁ = mkSmallElemVal liftFn hD e₂) : e₁ = e₂ := by
  induction e₁ using Quot.ind with
  | _ i =>
    induction e₂ using Quot.ind with
    | _ j => exact Quot.sound h

/-- `SmallUniv.{0}` instance for `zU 1`. -/
noncomputable def smallU1 : SmallUniv.{0} (zU 1) where
  Elem D hD := mkSmallElem (fun a => zLift (zLift (zLift (zLift (zLift a))))) (zMemU1Iff.mp hD)
  val {D hD} := mkSmallElemVal (fun a => zLift (zLift (zLift (zLift (zLift a))))) (zMemU1Iff.mp hD)
  val_mem {D hD} e := by
    induction e using Quot.ind with
    | _ i =>
      have h1 : zLift (zLift (zLift (zLift (zLift ((Classical.choose (zMemU1Iff.mp hD)).elem i))))) ∈
          zLift (zLift (zLift (zLift (zLift (Classical.choose (zMemU1Iff.mp hD)))))) :=
        zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr
          (ZFCSet.elemMem (Classical.choose (zMemU1Iff.mp hD)) i)))))
      rw [← Classical.choose_spec (zMemU1Iff.mp hD)] at h1
      exact h1
  val_inj {D hD} {_ _} h := mkSmallElemVal_inj _ (zMemU1Iff.mp hD) h
  val_surj {D hD} {x} hx := by
    have hspec := Classical.choose_spec (zMemU1Iff.mp hD)
    rw [hspec] at hx
    obtain ⟨x₄, hx₄, h1⟩ := zMemLiftIff.mp hx; subst h1
    obtain ⟨x₃, hx₃, h2⟩ := zMemLiftIff.mp hx₄; subst h2
    obtain ⟨x₂, hx₂, h3⟩ := zMemLiftIff.mp hx₃; subst h3
    obtain ⟨x₁, hx₁, h4⟩ := zMemLiftIff.mp hx₂; subst h4
    obtain ⟨x₀, hx₀, h5⟩ := zMemLiftIff.mp hx₁; subst h5
    obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
    exact ⟨Quot.mk _ i, rfl⟩
  collect I f := zCollect (ULift.{5, 0} I) (fun i => f i.down)
  mem_collect := by
    intro I f x; rw [zMemCollect]
    exact ⟨fun ⟨⟨i⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩
  collect_mem hf := zCollect_mem_zU1 hf
  trans hxy hy := zU_trans (Nat.le_refl 1) hxy hy
  empty_mem := zEmpty_mem_zU 1
  star_mem := zStar_mem_zU (Nat.le_refl 1)
  pair_mem hx hy := zPair_mem_zU (Nat.le_refl 1) hx hy
  tag_mem k {_} hx := zTag_mem_zU (Nat.le_refl 1) k hx
  tuple_mem hxs := zTuple_mem_zU (Nat.le_refl 1) hxs
  lam_mem hA hf := zLam_mem_zU (Nat.le_refl 1) hA hf

/-- `SmallUniv.{1}` instance for `zU 2`. -/
noncomputable def smallU2 : SmallUniv.{1} (zU 2) where
  Elem D hD := mkSmallElem (fun a => zLift (zLift (zLift (zLift a)))) (zMemU2Iff.mp hD)
  val {D hD} := mkSmallElemVal (fun a => zLift (zLift (zLift (zLift a)))) (zMemU2Iff.mp hD)
  val_mem {D hD} e := by
    induction e using Quot.ind with
    | _ i =>
      have h1 : zLift (zLift (zLift (zLift ((Classical.choose (zMemU2Iff.mp hD)).elem i)))) ∈
          zLift (zLift (zLift (zLift (Classical.choose (zMemU2Iff.mp hD))))) :=
        zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr
          (ZFCSet.elemMem (Classical.choose (zMemU2Iff.mp hD)) i))))
      rw [← Classical.choose_spec (zMemU2Iff.mp hD)] at h1
      exact h1
  val_inj {D hD} {_ _} h := mkSmallElemVal_inj _ (zMemU2Iff.mp hD) h
  val_surj {D hD} {x} hx := by
    have hspec := Classical.choose_spec (zMemU2Iff.mp hD)
    rw [hspec] at hx
    obtain ⟨x₃, hx₃, h1⟩ := zMemLiftIff.mp hx; subst h1
    obtain ⟨x₂, hx₂, h2⟩ := zMemLiftIff.mp hx₃; subst h2
    obtain ⟨x₁, hx₁, h3⟩ := zMemLiftIff.mp hx₂; subst h3
    obtain ⟨x₀, hx₀, h4⟩ := zMemLiftIff.mp hx₁; subst h4
    obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
    exact ⟨Quot.mk _ i, rfl⟩
  collect I f := zCollect (ULift.{5, 1} I) (fun i => f i.down)
  mem_collect := by
    intro I f x; rw [zMemCollect]
    exact ⟨fun ⟨⟨i⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩
  collect_mem hf := zCollect_mem_zU2 hf
  trans hxy hy := zU_trans (by decide) hxy hy
  empty_mem := zEmpty_mem_zU 2
  star_mem := zStar_mem_zU (by decide)
  pair_mem hx hy := zPair_mem_zU (by decide) hx hy
  tag_mem k {_} hx := zTag_mem_zU (by decide) k hx
  tuple_mem hxs := zTuple_mem_zU (by decide) hxs
  lam_mem hA hf := zLam_mem_zU (by decide) hA hf

/-- `SmallUniv.{2}` instance for `zU 3`. -/
noncomputable def smallU3 : SmallUniv.{2} (zU 3) where
  Elem D hD := mkSmallElem (fun a => zLift (zLift (zLift a))) (zMemU3Iff.mp hD)
  val {D hD} := mkSmallElemVal (fun a => zLift (zLift (zLift a))) (zMemU3Iff.mp hD)
  val_mem {D hD} e := by
    induction e using Quot.ind with
    | _ i =>
      have h1 : zLift (zLift (zLift ((Classical.choose (zMemU3Iff.mp hD)).elem i))) ∈
          zLift (zLift (zLift (Classical.choose (zMemU3Iff.mp hD)))) :=
        zLift_mem_iff.mpr (zLift_mem_iff.mpr (zLift_mem_iff.mpr
          (ZFCSet.elemMem (Classical.choose (zMemU3Iff.mp hD)) i)))
      rw [← Classical.choose_spec (zMemU3Iff.mp hD)] at h1
      exact h1
  val_inj {D hD} {_ _} h := mkSmallElemVal_inj _ (zMemU3Iff.mp hD) h
  val_surj {D hD} {x} hx := by
    have hspec := Classical.choose_spec (zMemU3Iff.mp hD)
    rw [hspec] at hx
    obtain ⟨x₂, hx₂, h1⟩ := zMemLiftIff.mp hx; subst h1
    obtain ⟨x₁, hx₁, h2⟩ := zMemLiftIff.mp hx₂; subst h2
    obtain ⟨x₀, hx₀, h3⟩ := zMemLiftIff.mp hx₁; subst h3
    obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
    exact ⟨Quot.mk _ i, rfl⟩
  collect I f := zCollect (ULift.{5, 2} I) (fun i => f i.down)
  mem_collect := by
    intro I f x; rw [zMemCollect]
    exact ⟨fun ⟨⟨i⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩
  collect_mem hf := zCollect_mem_zU3 hf
  trans hxy hy := zU_trans (by decide) hxy hy
  empty_mem := zEmpty_mem_zU 3
  star_mem := zStar_mem_zU (by decide)
  pair_mem hx hy := zPair_mem_zU (by decide) hx hy
  tag_mem k {_} hx := zTag_mem_zU (by decide) k hx
  tuple_mem hxs := zTuple_mem_zU (by decide) hxs
  lam_mem hA hf := zLam_mem_zU (by decide) hA hf

/-- `SmallUniv.{3}` instance for `zU 4`. -/
noncomputable def smallU4 : SmallUniv.{3} (zU 4) where
  Elem D hD := mkSmallElem (fun a => zLift (zLift a)) (zMemU4Iff.mp hD)
  val {D hD} := mkSmallElemVal (fun a => zLift (zLift a)) (zMemU4Iff.mp hD)
  val_mem {D hD} e := by
    induction e using Quot.ind with
    | _ i =>
      have h1 : zLift (zLift ((Classical.choose (zMemU4Iff.mp hD)).elem i)) ∈
          zLift (zLift (Classical.choose (zMemU4Iff.mp hD))) :=
        zLift_mem_iff.mpr (zLift_mem_iff.mpr
          (ZFCSet.elemMem (Classical.choose (zMemU4Iff.mp hD)) i))
      rw [← Classical.choose_spec (zMemU4Iff.mp hD)] at h1
      exact h1
  val_inj {D hD} {_ _} h := mkSmallElemVal_inj _ (zMemU4Iff.mp hD) h
  val_surj {D hD} {x} hx := by
    have hspec := Classical.choose_spec (zMemU4Iff.mp hD)
    rw [hspec] at hx
    obtain ⟨x₁, hx₁, h1⟩ := zMemLiftIff.mp hx; subst h1
    obtain ⟨x₀, hx₀, h2⟩ := zMemLiftIff.mp hx₁; subst h2
    obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
    exact ⟨Quot.mk _ i, rfl⟩
  collect I f := zCollect (ULift.{5, 3} I) (fun i => f i.down)
  mem_collect := by
    intro I f x; rw [zMemCollect]
    exact ⟨fun ⟨⟨i⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩
  collect_mem hf := zCollect_mem_zU4 hf
  trans hxy hy := zU_trans (by decide) hxy hy
  empty_mem := zEmpty_mem_zU 4
  star_mem := zStar_mem_zU (by decide)
  pair_mem hx hy := zPair_mem_zU (by decide) hx hy
  tag_mem k {_} hx := zTag_mem_zU (by decide) k hx
  tuple_mem hxs := zTuple_mem_zU (by decide) hxs
  lam_mem hA hf := zLam_mem_zU (by decide) hA hf

/-- `SmallUniv.{4}` instance for `zU 5`. -/
noncomputable def smallU5 : SmallUniv.{4} (zU 5) where
  Elem D hD := mkSmallElem zLift (zMemU5Iff.mp hD)
  val {D hD} := mkSmallElemVal zLift (zMemU5Iff.mp hD)
  val_mem {D hD} e := by
    induction e using Quot.ind with
    | _ i =>
      have h1 : zLift ((Classical.choose (zMemU5Iff.mp hD)).elem i) ∈
          zLift (Classical.choose (zMemU5Iff.mp hD)) :=
        zLift_mem_iff.mpr (ZFCSet.elemMem (Classical.choose (zMemU5Iff.mp hD)) i)
      rw [← Classical.choose_spec (zMemU5Iff.mp hD)] at h1
      exact h1
  val_inj {D hD} {_ _} h := mkSmallElemVal_inj _ (zMemU5Iff.mp hD) h
  val_surj {D hD} {x} hx := by
    have hspec := Classical.choose_spec (zMemU5Iff.mp hD)
    rw [hspec] at hx
    obtain ⟨x₀, hx₀, h1⟩ := zMemLiftIff.mp hx; subst h1
    obtain ⟨i, hi⟩ := ZFCSet.memIffExistsElem.mp hx₀; subst hi
    exact ⟨Quot.mk _ i, rfl⟩
  collect I f := zCollect (ULift.{5, 4} I) (fun i => f i.down)
  mem_collect := by
    intro I f x; rw [zMemCollect]
    exact ⟨fun ⟨⟨i⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩
  collect_mem hf := zCollect_mem_zU5 hf
  trans hxy hy := zU_trans (by decide) hxy hy
  empty_mem := zEmpty_mem_zU 5
  star_mem := zStar_mem_zU (by decide)
  pair_mem hx hy := zPair_mem_zU (by decide) hx hy
  tag_mem k {_} hx := zTag_mem_zU (by decide) k hx
  tuple_mem hxs := zTuple_mem_zU (by decide) hxs
  lam_mem hA hf := zLam_mem_zU (by decide) hA hf

/-- Inverse of `U.val`: maps any `x ∈ D` into `U.Elem D hD`. -/
noncomputable def SmallUniv.ofMem {C : ZFCSet.{5}} (U : SmallUniv.{u} C) {D : ZFCSet.{5}}
    (hD : D ∈ C) (x : ZFCSet.{5}) (hx : x ∈ D) : U.Elem D hD :=
  Classical.choose (U.val_surj hx)

theorem SmallUniv.valOfMem {C : ZFCSet.{5}} (U : SmallUniv.{u} C) {D : ZFCSet.{5}}
    (hD : D ∈ C) (x : ZFCSet.{5}) (hx : x ∈ D) : U.val (U.ofMem hD x hx) = x :=
  Classical.choose_spec (U.val_surj hx)

theorem SmallUniv.ofMem_val {C : ZFCSet.{5}} (U : SmallUniv.{u} C) {D : ZFCSet.{5}}
    (hD : D ∈ C) (e : U.Elem D hD) : U.ofMem hD (U.val e) (U.val_mem e) = e :=
  U.val_inj (U.valOfMem hD (U.val e) (U.val_mem e))

/-! ### Small Dependent Telescopes (`PlainVals`, `BinderVals`, `ChildSlot`) and `WTree` -/

/-- Small `Type u` telescope of `plain` field values for a constructor's field list. -/
def PlainVals {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    FieldsSmall C fs pvals → Type u
  | [], _, _ => PUnit.{u + 1}
  | .plain dom :: rest, pvals, h =>
      PSigma (fun (e : U.Elem (dom pvals) h.1) =>
        PlainVals U rest (pvals ++ [U.val e]) (h.2 (U.val e) (U.val_mem e)))
  | .recField _ _ :: rest, pvals, h =>
      PlainVals U rest pvals h.2

/-- Collect all `plain` field values from a `PlainVals` tuple (appended onto `pvals`). -/
def PlainVals.allVals {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) → {h : FieldsSmall C fs pvals} →
    PlainVals U fs pvals h → List ZFCSet.{5}
  | [], pvals, _, _ => pvals
  | .plain _ :: rest, pvals, _, ⟨e, pv⟩ => PlainVals.allVals U rest (pvals ++ [U.val e]) pv
  | .recField _ _ :: rest, pvals, _, pv => PlainVals.allVals U rest pvals pv

/-- Structural accumulator helper for `BinderVals`. -/
def BinderValsAux {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) → (acc : List ZFCSet.{5}) →
    TelSmallAux C bs acc → Type u
  | [], _, _ => PUnit.{u + 1}
  | B :: Bs, acc, h =>
      PSigma (fun (e : U.Elem (B acc) h.1) =>
        BinderValsAux U Bs (acc ++ [U.val e]) (h.2 (U.val e) (U.val_mem e)))

/-- Small `Type u` telescope of binder values for one recursive field. -/
abbrev BinderVals {C : ZFCSet.{5}} (U : SmallUniv.{u} C)
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (h : TelSmall C bs) : Type u :=
  BinderValsAux U bs [] h

/-- List of binder values of a `BinderValsAux` tuple. -/
def BinderValsAux.vals {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) → (acc : List ZFCSet.{5}) →
    {h : TelSmallAux C bs acc} →
    BinderValsAux U bs acc h → List ZFCSet.{5}
  | [], _, _, _ => []
  | _ :: Bs, acc, _, ⟨e, rest⟩ => U.val e :: BinderValsAux.vals U Bs (acc ++ [U.val e]) rest

theorem BinderValsAux.valid {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) → (acc : List ZFCSet.{5}) →
    {h : TelSmallAux C bs acc} →
    (b : BinderValsAux U bs acc h) → ValidTelAux bs acc (BinderValsAux.vals U bs acc b)
  | [], _, _, _ => trivial
  | _ :: Bs, acc, _, ⟨e, rest⟩ => ⟨U.val_mem e, BinderValsAux.valid U Bs (acc ++ [U.val e]) rest⟩

theorem BinderValsAux.valsInj {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) → (acc : List ZFCSet.{5}) →
    {h : TelSmallAux C bs acc} →
    {b₁ b₂ : BinderValsAux U bs acc h} →
    BinderValsAux.vals U bs acc b₁ = BinderValsAux.vals U bs acc b₂ → b₁ = b₂
  | [], _, _, PUnit.unit, PUnit.unit, _ => rfl
  | _ :: Bs, acc, _, ⟨e₁, r₁⟩, ⟨e₂, r₂⟩, heq => by
    have hHead : U.val e₁ = U.val e₂ := (List.cons.inj heq).1
    have hTail : BinderValsAux.vals U Bs (acc ++ [U.val e₁]) r₁ =
        BinderValsAux.vals U Bs (acc ++ [U.val e₂]) r₂ := (List.cons.inj heq).2
    have he : e₁ = e₂ := U.val_inj hHead
    subst he
    exact congrArg (PSigma.mk e₁) (BinderValsAux.valsInj U Bs (acc ++ [U.val e₁]) hTail)

/-- Lift a `ValidTelAux` argument list into `BinderValsAux`. -/
noncomputable def BinderValsAux.ofValid {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) → (acc : List ZFCSet.{5}) →
    (h : TelSmallAux C bs acc) →
    (bvals : List ZFCSet.{5}) → ValidTelAux bs acc bvals → BinderValsAux U bs acc h
  | [], _, _, [], _ => PUnit.unit
  | [], _, _, _ :: _, hv => hv.elim
  | _ :: _, _, _, [], hv => hv.elim
  | _ :: Bs, acc, h, b :: bvals, hv =>
      let e := U.ofMem h.1 b hv.1
      have he : U.val e = b := U.valOfMem h.1 b hv.1
      ⟨e, BinderValsAux.ofValid U Bs (acc ++ [U.val e])
            (h.2 (U.val e) (U.val_mem e)) bvals (he.symm ▸ hv.2)⟩

theorem BinderValsAux.valsOfValid {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) → (acc : List ZFCSet.{5}) →
    (h : TelSmallAux C bs acc) →
    (bvals : List ZFCSet.{5}) → (hv : ValidTelAux bs acc bvals) →
    BinderValsAux.vals U bs acc (BinderValsAux.ofValid U bs acc h bvals hv) = bvals
  | [], _, _, [], _ => rfl
  | [], _, _, _ :: _, hv => hv.elim
  | _ :: _, _, _, [], hv => hv.elim
  | _ :: Bs, _, h, b :: bvals, hv =>
      (congrArg (· :: _) (U.valOfMem h.1 b hv.1)).trans
        (congrArg (b :: ·) (BinderValsAux.valsOfValid U Bs _ _ bvals _))

theorem BinderValsAux.ofValid_vals {C : ZFCSet.{5}} (U : SmallUniv.{u} C)
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {h : TelSmallAux C bs acc} (b : BinderValsAux U bs acc h) :
    BinderValsAux.ofValid U bs acc h (BinderValsAux.vals U bs acc b)
      (BinderValsAux.valid U bs acc b) = b :=
  BinderValsAux.valsInj U bs acc (BinderValsAux.valsOfValid U bs acc h _ _)

/-- Small `Type u` index of all recursive child slots of a constructor given its `PlainVals`. -/
def ChildSlot {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → PlainVals U fs pvals h → Type u
  | [], _, _, _ => PEmpty.{u + 1}
  | .plain _ :: rest, pvals, h, ⟨e, pv⟩ =>
      ChildSlot U rest (pvals ++ [U.val e]) (h.2 (U.val e) (U.val_mem e)) pv
  | .recField binders _ :: rest, pvals, h, pv =>
      Sum (BinderVals U (binders.map (fun B xs => B pvals xs)) h.1)
          (ChildSlot U rest pvals h.2 pv)

/-- Target index of a recursive child slot. -/
def childTarget {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → (pv : PlainVals U fs pvals h) →
    ChildSlot U fs pvals h pv → ZFCSet.{5}
  | [], _, _, _, s => nomatch s
  | .plain _ :: rest, pvals, h, ⟨e, pv⟩, s =>
      childTarget U rest (pvals ++ [U.val e]) (h.2 (U.val e) (U.val_mem e)) pv s
  | .recField binders targetIdx :: _, pvals, _, _, .inl b =>
      targetIdx pvals (BinderValsAux.vals U (binders.map (fun B xs => B pvals xs)) [] b)
  | .recField _ _ :: rest, pvals, h, pv, .inr s =>
      childTarget U rest pvals h.2 pv s

/-- Small indexed well-founded tree in `Type u` realizing any `IndShape` whose fields fit in `C`. -/
inductive WTree {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape) (hS : IndShapeSmall C S) :
    ZFCSet.{5} → Type u where
  | mk (c : Fin S.ctors.length)
       (pv : PlainVals U (S.ctors[c]).fields [] (hS _ (List.getElem_mem c.isLt)))
       (ch : (s : ChildSlot U (S.ctors[c]).fields [] (hS _ (List.getElem_mem c.isLt)) pv) →
             WTree U S hS (childTarget U (S.ctors[c]).fields [] (hS _ (List.getElem_mem c.isLt)) pv s))
       : WTree U S hS ((S.ctors[c]).retIdx (PlainVals.allVals U (S.ctors[c]).fields [] pv))

/-- Assemble the list of constructor field values in `ZFCSet.{5}` from `PlainVals` and child values. -/
noncomputable def buildFieldArgs {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → (pv : PlainVals U fs pvals h) →
    (ChildSlot U fs pvals h pv → ZFCSet.{5}) → List ZFCSet.{5}
  | [], _, _, _, _ => []
  | .plain _ :: rest, pvals, h, ⟨e, pv⟩, chVal =>
      U.val e :: buildFieldArgs U rest (pvals ++ [U.val e]) (h.2 (U.val e) (U.val_mem e)) pv chVal
  | .recField binders _ :: rest, pvals, h, pv, chVal =>
      let bs := binders.map (fun B xs => B pvals xs)
      let fn := zLamTel bs (fun bvals =>
        if hb : ValidTel bs bvals then
          chVal (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb))
        else zEmpty)
      fn :: buildFieldArgs U rest pvals h.2 pv (fun s => chVal (.inr s))

/-- Assemble the list of induction-hypothesis values in `ZFCSet.{5}` from `PlainVals` and IH values. -/
noncomputable def buildIhArgs {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → (pv : PlainVals U fs pvals h) →
    (ChildSlot U fs pvals h pv → ZFCSet.{5}) → List ZFCSet.{5}
  | [], _, _, _, _ => []
  | .plain _ :: rest, pvals, h, ⟨e, pv⟩, ihVal =>
      buildIhArgs U rest (pvals ++ [U.val e]) (h.2 (U.val e) (U.val_mem e)) pv ihVal
  | .recField binders _ :: rest, pvals, h, pv, ihVal =>
      let bs := binders.map (fun B xs => B pvals xs)
      let fn := zLamTel bs (fun bvals =>
        if hb : ValidTel bs bvals then
          ihVal (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb))
        else zEmpty)
      fn :: buildIhArgs U rest pvals h.2 pv (fun s => ihVal (.inr s))

/-- Tagged tuple encoding `WTree U S hS idx → ZFCSet.{5}`. -/
noncomputable def WTree.encode {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S} :
    ∀ {idx : ZFCSet.{5}}, WTree U S hS idx → ZFCSet.{5}
  | _, .mk c pv ch =>
      zTag c.val (zTuple (buildFieldArgs U (S.ctors[c]).fields []
        (hS _ (List.getElem_mem c.isLt)) pv (fun s => (ch s).encode)))

/-- Structural recursor evaluator on `WTree` for arbitrary `ZFCSet.{5}` minor premises. -/
noncomputable def WTree.evalRec {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S} (minors : Fin S.ctors.length → ZFCSet.{5}) :
    ∀ {idx : ZFCSet.{5}}, WTree U S hS idx → ZFCSet.{5}
  | _, .mk c pv ch =>
      let fArgs := buildFieldArgs U (S.ctors[c]).fields []
        (hS _ (List.getElem_mem c.isLt)) pv (fun s => (ch s).encode)
      let ihArgs := buildIhArgs U (S.ctors[c]).fields []
        (hS _ (List.getElem_mem c.isLt)) pv (fun s => (ch s).evalRec minors)
      zAppTel (minors c) (fArgs ++ ihArgs)

private theorem wtreeCastEncode {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S} {i j : ZFCSet.{5}} (h : i = j) (w : WTree U S hS i) :
    (h ▸ w).encode = w.encode := by
  cases h; rfl

private theorem wtreeCastEvalRec {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S} (minors : Fin S.ctors.length → ZFCSet.{5})
    {i j : ZFCSet.{5}} (h : i = j) (w : WTree U S hS i) :
    (h ▸ w).evalRec minors = w.evalRec minors := by
  cases h; rfl

private theorem zLamTelAux_mem_smallUniv {C : ZFCSet.{5}} (U : SmallUniv.{u} C)
    (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
    {body : List ZFCSet.{5} → ZFCSet.{5}}
    (hbs : TelSmallAux C bs acc) (hbody : ∀ xs, ValidTelAux bs acc xs → body xs ∈ C) :
    zLamTelAux bs acc body ∈ C := by
  induction bs generalizing acc body with
  | nil => exact hbody [] trivial
  | cons B Bs ih =>
    exact U.lam_mem hbs.1 (fun b hb =>
      ih (acc ++ [b]) (hbs.2 b hb) (fun xs hxs => hbody (b :: xs) ⟨hb, hxs⟩))

private theorem buildFieldArgs_mem_carrier {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → (pv : PlainVals U fs pvals h) →
    (chVal : ChildSlot U fs pvals h pv → ZFCSet.{5}) →
    (hch : ∀ s, chVal s ∈ C) →
    ∀ x, x ∈ buildFieldArgs U fs pvals h pv chVal → x ∈ C
  | [], _, _, _, _, _, _, hx => by cases hx
  | .plain _ :: rest, pvals, h, ⟨e, pv⟩, chVal, hch, x, hx => by
    cases hx with
    | head => exact U.trans (U.val_mem e) h.1
    | tail _ htail => exact buildFieldArgs_mem_carrier U rest _ _ pv chVal hch x htail
  | .recField binders _ :: rest, pvals, h, pv, chVal, hch, x, hx => by
    cases hx with
    | head =>
      refine zLamTelAux_mem_smallUniv U _ [] h.1 (fun bvals hb => ?_)
      rw [dif_pos hb]
      exact hch (.inl (BinderValsAux.ofValid U _ [] h.1 bvals hb))
    | tail _ htail =>
      exact buildFieldArgs_mem_carrier U rest pvals h.2 pv (fun s => chVal (.inr s))
        (fun s => hch (.inr s)) x htail

/-- Every encoded `WTree` element belongs to `C`. -/
theorem WTree.encode_mem {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S} :
    ∀ {idx : ZFCSet.{5}} (w : WTree U S hS idx), w.encode ∈ C
  | _, .mk c pv ch =>
      U.tag_mem c.val (U.tuple_mem (buildFieldArgs_mem_carrier U (S.ctors[c]).fields []
        (hS _ (List.getElem_mem c.isLt)) pv (fun s => (ch s).encode)
        (fun s => WTree.encode_mem (ch s))))

private theorem buildFieldArgs_inj {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) →
    (pv₁ pv₂ : PlainVals U fs pvals h) →
    (ch₁ : ChildSlot U fs pvals h pv₁ → ZFCSet.{5}) →
    (ch₂ : ChildSlot U fs pvals h pv₂ → ZFCSet.{5}) →
    buildFieldArgs U fs pvals h pv₁ ch₁ = buildFieldArgs U fs pvals h pv₂ ch₂ →
    ∃ hpv : pv₁ = pv₂, ∀ s, ch₁ s = ch₂ (hpv ▸ s)
  | [], _, _, PUnit.unit, PUnit.unit, _, _, _ => ⟨rfl, fun s => nomatch s⟩
  | .plain _ :: rest, pvals, h, ⟨e₁, pv₁⟩, ⟨e₂, pv₂⟩, ch₁, ch₂, heq => by
    have hHead : U.val e₁ = U.val e₂ := (List.cons.inj heq).1
    have hTail : buildFieldArgs U rest _ _ pv₁ ch₁ = buildFieldArgs U rest _ _ pv₂ ch₂ :=
      (List.cons.inj heq).2
    have he : e₁ = e₂ := U.val_inj hHead
    subst he
    obtain ⟨hpv, hch⟩ := buildFieldArgs_inj U rest _ _ pv₁ pv₂ ch₁ ch₂ hTail
    subst hpv
    exact ⟨rfl, hch⟩
  | .recField binders _ :: rest, pvals, h, pv₁, pv₂, ch₁, ch₂, heq => by
    have hHead := (List.cons.inj heq).1
    have hTail := (List.cons.inj heq).2
    obtain ⟨hpv, hchRest⟩ := buildFieldArgs_inj U rest pvals h.2 pv₁ pv₂
      (fun s => ch₁ (.inr s)) (fun s => ch₂ (.inr s)) hTail
    subst hpv
    refine ⟨rfl, fun s => ?_⟩
    cases s with
    | inl b =>
      let bs := binders.map (fun B xs => B pvals xs)
      have hb := BinderValsAux.valid U bs [] b
      have hApp1 := zAppTel_zLamTel bs hb (body := fun bvals =>
        if hb' : ValidTel bs bvals then
          ch₁ (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb'))
        else zEmpty)
      have hApp2 := zAppTel_zLamTel bs hb (body := fun bvals =>
        if hb' : ValidTel bs bvals then
          ch₂ (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb'))
        else zEmpty)
      have hEqApp : zAppTel (zLamTel bs (fun bvals =>
          if hb' : ValidTel bs bvals then ch₁ (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb')) else zEmpty))
            (BinderValsAux.vals U bs [] b) =
        zAppTel (zLamTel bs (fun bvals =>
          if hb' : ValidTel bs bvals then ch₂ (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb')) else zEmpty))
            (BinderValsAux.vals U bs [] b) := congrArg (fun f => zAppTel f (BinderValsAux.vals U bs [] b)) hHead
      rw [hApp1, hApp2] at hEqApp
      dsimp only at hEqApp
      rw [dif_pos hb, dif_pos hb, BinderValsAux.ofValid_vals U bs [] b] at hEqApp
      exact hEqApp
    | inr s => exact hchRest s

/-- Injectivity of `WTree.encode` across all indices (same encoded value implies same index and
identical tree). -/
theorem WTree.encode_inj_het {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S} :
    ∀ {idx₁ idx₂ : ZFCSet.{5}} {w₁ : WTree U S hS idx₁} {w₂ : WTree U S hS idx₂},
      w₁.encode = w₂.encode → ∃ hIdx : idx₁ = idx₂, hIdx ▸ w₁ = w₂
  | _, _, .mk c₁ pv₁ ch₁, .mk c₂ pv₂ ch₂, heq => by
    have hTag := zTag_inj.mp heq
    have hc : c₁ = c₂ := Fin.ext hTag.1
    subst hc
    have hArgs := zTuple_inj.mp hTag.2
    obtain ⟨hpv, hchEnc⟩ := buildFieldArgs_inj U (S.ctors[c₁]).fields []
      (hS _ (List.getElem_mem c₁.isLt)) pv₁ pv₂
      (fun s => (ch₁ s).encode) (fun s => (ch₂ s).encode) hArgs
    subst hpv
    have hchEq : ch₁ = ch₂ := by
      funext s
      obtain ⟨_, hwS⟩ := WTree.encode_inj_het (hchEnc s)
      exact hwS
    subst hchEq
    exact ⟨rfl, rfl⟩

/-- Injectivity of `WTree.encode` at a fixed index. -/
theorem WTree.encode_inj {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S} {idx : ZFCSet.{5}} {w₁ w₂ : WTree U S hS idx}
    (h : w₁.encode = w₂.encode) : w₁ = w₂ := by
  obtain ⟨_, hw⟩ := WTree.encode_inj_het h
  exact hw

/-! ### Level `1..5` Semantic Family, Constructors, and Recursor -/

/-- Semantic indexed inductive family built from `WTree U S hS idx`. -/
noncomputable def zTypeIndFamily {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (idx : ZFCSet.{5}) : ZFCSet.{5} :=
  U.collect (WTree U S hS idx) (fun w => w.encode)

theorem zMemTypeIndFamily {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S} {idx x : ZFCSet.{5}} :
    x ∈ zTypeIndFamily U S hS idx ↔ ∃ w : WTree U S hS idx, x = w.encode :=
  U.mem_collect

theorem zTypeIndFamily_mem_carrier {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (idx : ZFCSet.{5}) :
    zTypeIndFamily U S hS idx ∈ C :=
  U.collect_mem (fun w => WTree.encode_mem w)

private theorem buildFieldArgs_extractPlain {C : ZFCSet.{5}} (U : SmallUniv.{u} C) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → (pv : PlainVals U fs pvals h) →
    (chVal : ChildSlot U fs pvals h pv → ZFCSet.{5}) →
    pvals ++ extractPlainVals fs (buildFieldArgs U fs pvals h pv chVal) =
      PlainVals.allVals U fs pvals pv
  | [], _, _, PUnit.unit, _ => by simp [extractPlainVals, PlainVals.allVals]
  | .plain _ :: rest, pvals, h, ⟨e, pv⟩, chVal => by
    have ih := buildFieldArgs_extractPlain U rest (pvals ++ [U.val e]) _ pv chVal
    simpa [buildFieldArgs, extractPlainVals, PlainVals.allVals, List.append_assoc] using ih
  | .recField _ _ :: rest, pvals, h, pv, chVal =>
    buildFieldArgs_extractPlain U rest pvals h.2 pv (fun s => chVal (.inr s))

private theorem buildFieldArgs_valid {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → (pv : PlainVals U fs pvals h) →
    (ch : (s : ChildSlot U fs pvals h pv) → WTree U S hS (childTarget U fs pvals h pv s)) →
    CtorFieldsValid (zTypeIndFamily U S hS) fs pvals
      (buildFieldArgs U fs pvals h pv (fun s => (ch s).encode))
  | [], _, _, _, _ => trivial
  | .plain _ :: rest, pvals, h, ⟨e, pv⟩, ch =>
      ⟨U.val_mem e, buildFieldArgs_valid U S hS rest _ _ pv ch⟩
  | .recField binders targetIdx :: rest, pvals, h, pv, ch => by
    refine ⟨?_, buildFieldArgs_valid U S hS rest pvals h.2 pv (fun s => ch (.inr s))⟩
    let bs := binders.map (fun B xs => B pvals xs)
    refine zLamTel_mem_zPiTel bs (fun bvals hb => ?_)
    rw [dif_pos hb]
    have hTarget : targetIdx pvals (BinderValsAux.vals U bs [] (BinderValsAux.ofValid U bs [] h.1 bvals hb)) =
        targetIdx pvals bvals :=
      congrArg (targetIdx pvals) (BinderValsAux.valsOfValid U bs [] h.1 bvals hb)
    exact zMemTypeIndFamily.mpr
      ⟨hTarget ▸ ch (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb)),
       (wtreeCastEncode hTarget _).symm⟩

/-- Reconstruct `PlainVals` and `ch` from any valid `ZFCSet.{5}` constructor argument list. -/
private theorem reconstruct_from_args {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) :
    (fs : List FieldShape) → (pvals args : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) →
    CtorFieldsValid (zTypeIndFamily U S hS) fs pvals args →
    ∃ (pv : PlainVals U fs pvals h)
      (ch : (s : ChildSlot U fs pvals h pv) → WTree U S hS (childTarget U fs pvals h pv s)),
      PlainVals.allVals U fs pvals pv = pvals ++ extractPlainVals fs args ∧
      buildFieldArgs U fs pvals h pv (fun s => (ch s).encode) = args
  | [], pvals, [], _, _ =>
      ⟨PUnit.unit, (fun s => nomatch s), by simp [PlainVals.allVals, extractPlainVals], rfl⟩
  | [], _, _ :: _, _, hv => hv.elim
  | .plain _ :: _, _, [], _, hv => hv.elim
  | .recField _ _ :: _, _, [], _, hv => hv.elim
  | .plain _ :: rest, pvals, a :: args, h, hv => by
    let e := U.ofMem h.1 a hv.1
    have he : U.val e = a := U.valOfMem h.1 a hv.1
    have hrestV : CtorFieldsValid (zTypeIndFamily U S hS) rest (pvals ++ [U.val e]) args :=
      he.symm ▸ hv.2
    obtain ⟨pv, ch, hall, hbuild⟩ :=
      reconstruct_from_args U S hS rest (pvals ++ [U.val e]) args (h.2 (U.val e) (U.val_mem e)) hrestV
    refine ⟨⟨e, pv⟩, ch, ?_, ?_⟩
    · change PlainVals.allVals U rest (pvals ++ [U.val e]) pv = pvals ++ a :: extractPlainVals rest args
      rw [hall, he, List.append_assoc, List.singleton_append]
    · change U.val e :: buildFieldArgs U rest _ _ pv (fun s => (ch s).encode) = a :: args
      exact (congrArg (· :: _) he).trans (congrArg (a :: ·) hbuild)
  | .recField binders targetIdx :: rest, pvals, f :: args, h, hv => by
    obtain ⟨pv, chRest, hall, hbuildRest⟩ :=
      reconstruct_from_args U S hS rest pvals args h.2 hv.2
    let bs := binders.map (fun B xs => B pvals xs)
    have hPick : ∀ b : BinderVals U bs h.1,
        ∃ w : WTree U S hS (targetIdx pvals (BinderValsAux.vals U bs [] b)),
          zAppTel f (BinderValsAux.vals U bs [] b) = w.encode := fun b =>
      zMemTypeIndFamily.mp (zAppTel_mem bs hv.1 (BinderValsAux.valid U bs [] b))
    let chLeft : (b : BinderVals U bs h.1) →
        WTree U S hS (targetIdx pvals (BinderValsAux.vals U bs [] b)) :=
      fun b => Classical.choose (hPick b)
    have hchLeft : ∀ b, (chLeft b).encode = zAppTel f (BinderValsAux.vals U bs [] b) :=
      fun b => (Classical.choose_spec (hPick b)).symm
    let ch : (s : ChildSlot U (.recField binders targetIdx :: rest) pvals h pv) →
        WTree U S hS (childTarget U (.recField binders targetIdx :: rest) pvals h pv s) := fun s =>
      match s with
      | .inl b => chLeft b
      | .inr s' => chRest s'
    have hHead : zLamTel bs (fun bvals =>
        if hb : ValidTel bs bvals then
          (chLeft (BinderValsAux.ofValid U bs [] h.1 bvals hb)).encode
        else zEmpty) = f := by
      have hCongr : zLamTel bs (fun bvals =>
          if hb : ValidTel bs bvals then
            (chLeft (BinderValsAux.ofValid U bs [] h.1 bvals hb)).encode
          else zEmpty) = zLamTel bs (zAppTel f) := by
        apply zLamTel_congr bs
        intro bvals hb
        rw [dif_pos hb, hchLeft, BinderValsAux.valsOfValid U bs [] h.1 bvals hb]
      exact hCongr.trans (zEtaTel bs hv.1)
    refine ⟨pv, ch, hall, ?_⟩
    change zLamTel bs _ :: buildFieldArgs U rest pvals h.2 pv (fun s => (chRest s).encode) = f :: args
    exact (congrArg (· :: _) hHead).trans (congrArg (f :: ·) hbuildRest)

/-- Constructor introduction for `zTypeIndFamily` (tagged tuple membership). -/
theorem zTypeIndCtor_mem {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (c : Fin S.ctors.length) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zTypeIndFamily U S hS) (S.ctors[c]) args) :
    zTag c.val (zTuple args) ∈
      zTypeIndFamily U S hS ((S.ctors[c]).retIdx (extractPlainVals (S.ctors[c]).fields args)) := by
  obtain ⟨pv, ch, hall, hbuild⟩ :=
    reconstruct_from_args U S hS (S.ctors[c]).fields [] args (hS _ (List.getElem_mem c.isLt)) hArgs
  have hRet : (S.ctors[c]).retIdx (PlainVals.allVals U (S.ctors[c]).fields [] pv) =
      (S.ctors[c]).retIdx (extractPlainVals (S.ctors[c]).fields args) := by
    rw [hall]; rfl
  refine zMemTypeIndFamily.mpr ⟨hRet ▸ WTree.mk c pv ch, ?_⟩
  rw [wtreeCastEncode hRet]
  change zTag c.val (zTuple args) = zTag c.val (zTuple (buildFieldArgs U _ [] _ pv (fun s => (ch s).encode)))
  rw [hbuild]

/-- Curried semantic constructor value for `zTypeIndFamily`. -/
noncomputable def zTypeIndCtor {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (c : Fin S.ctors.length) : ZFCSet.{5} :=
  zFieldsLam (zTypeIndFamily U S hS) (S.ctors[c]).fields [] [] (fun _ allArgs =>
    zTag c.val (zTuple allArgs))

theorem zTypeIndCtor_curried_mem {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (c : Fin S.ctors.length) :
    zTypeIndCtor U S hS c ∈ zCtorType (zTypeIndFamily U S hS) (S.ctors[c]) := by
  apply zFieldsLam_mem_zFieldsPi
  intro args hargs
  simpa using zTypeIndCtor_mem U S hS c args hargs

theorem zTypeIndCtor_apply {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (c : Fin S.ctors.length) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zTypeIndFamily U S hS) (S.ctors[c]) args) :
    zAppTel (zTypeIndCtor U S hS c) args = zTag c.val (zTuple args) := by
  simpa [zTypeIndCtor] using zAppTel_zFieldsLam (S.ctors[c]).fields [] [] args hArgs

theorem zTypeIndCtor_inj {c₁ c₂ : Nat} {args₁ args₂ : List ZFCSet.{5}} :
    zTag c₁ (zTuple args₁) = zTag c₂ (zTuple args₂) ↔ c₁ = c₂ ∧ args₁ = args₂ :=
  zTag_inj.trans (and_congr_right (fun _ => zTuple_inj))

/-- Structural recursor on `zTypeIndFamily` into arbitrary motives at any universe level. -/
noncomputable def zTypeIndRec {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (minors : Fin S.ctors.length → ZFCSet.{5})
    (idx x : ZFCSet.{5}) : ZFCSet.{5} :=
  if h : ∃ w : WTree U S hS idx, w.encode = x then
    (Classical.choose h).evalRec minors
  else
    zEmpty

private theorem zTypeIndRec_encode {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (minors : Fin S.ctors.length → ZFCSet.{5})
    {idx : ZFCSet.{5}} (w : WTree U S hS idx) :
    zTypeIndRec U S hS minors idx w.encode = w.evalRec minors := by
  unfold zTypeIndRec
  have hex : ∃ w' : WTree U S hS idx, w'.encode = w.encode := ⟨w, rfl⟩
  rw [dif_pos hex]
  have heq : Classical.choose hex = w := WTree.encode_inj (Classical.choose_spec hex)
  rw [heq]

private theorem zIhsPi_apply_buildIhArgs {C : ZFCSet.{5}} (U : SmallUniv.{u} C)
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5}) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → (pv : PlainVals U fs pvals h) →
    (chEnc chRec : ChildSlot U fs pvals h pv → ZFCSet.{5}) →
    (hRecTyped : ∀ s, chRec s ∈ motive (childTarget U fs pvals h pv s) (chEnc s)) →
    ∀ {fn cod : ZFCSet.{5}},
      fn ∈ zIhsPi motive fs pvals (buildFieldArgs U fs pvals h pv chEnc) cod →
      zAppTel fn (buildIhArgs U fs pvals h pv chRec) ∈ cod
  | [], _, _, _, _, _, _, _, _, hfn => hfn
  | .plain _ :: rest, pvals, h, ⟨_, pv⟩, chEnc, chRec, hRecTyped, _, _, hfn =>
      zIhsPi_apply_buildIhArgs U motive rest _ _ pv chEnc chRec hRecTyped hfn
  | .recField binders targetIdx :: rest, pvals, h, pv, chEnc, chRec, hRecTyped, fn, cod, hfn => by
    let bs := binders.map (fun B xs => B pvals xs)
    let fEnc := zLamTel bs (fun bvals =>
      if hb : ValidTel bs bvals then chEnc (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb)) else zEmpty)
    let fIh := zLamTel bs (fun bvals =>
      if hb : ValidTel bs bvals then chRec (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb)) else zEmpty)
    have hIhMem : fIh ∈ zPiTel bs (fun bvals => motive (targetIdx pvals bvals) (zAppTel fEnc bvals)) := by
      refine zLamTel_mem_zPiTel bs (fun bvals hb => ?_)
      rw [dif_pos hb, zAppTel_zLamTel bs hb, dif_pos hb]
      have hTgt : targetIdx pvals (BinderValsAux.vals U bs [] (BinderValsAux.ofValid U bs [] h.1 bvals hb)) =
          targetIdx pvals bvals :=
        congrArg (targetIdx pvals) (BinderValsAux.valsOfValid U bs [] h.1 bvals hb)
      have hTyped := hRecTyped (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb))
      change chRec _ ∈ motive (targetIdx pvals _) _ at hTyped
      rw [hTgt] at hTyped
      exact hTyped
    exact zIhsPi_apply_buildIhArgs U motive rest pvals h.2 pv
      (fun s => chEnc (.inr s)) (fun s => chRec (.inr s))
      (fun s => hRecTyped (.inr s)) (zApp_mem hfn hIhMem)

private theorem WTree.evalRec_mem {C : ZFCSet.{5}} {U : SmallUniv.{u} C} {S : IndShape}
    {hS : IndShapeSmall C S}
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (minors : Fin S.ctors.length → ZFCSet.{5})
    (hMinors : ∀ c, minors c ∈
      zMinorType (zTypeIndFamily U S hS) motive (fun args => zTag c.val (zTuple args)) (S.ctors[c])) :
    ∀ {idx : ZFCSet.{5}} (w : WTree U S hS idx), w.evalRec minors ∈ motive idx w.encode
  | _, .mk c pv ch => by
    have hArgsValid := buildFieldArgs_valid U S hS (S.ctors[c]).fields []
      (hS _ (List.getElem_mem c.isLt)) pv ch
    have hFieldsApp := zAppTel_zFieldsPi_mem (S.ctors[c]).fields [] [] _ (hMinors c) hArgsValid
    have hIhsApp := zIhsPi_apply_buildIhArgs U motive (S.ctors[c]).fields []
      (hS _ (List.getElem_mem c.isLt)) pv (fun s => (ch s).encode) (fun s => (ch s).evalRec minors)
      (fun s => WTree.evalRec_mem motive minors hMinors (ch s)) hFieldsApp
    have hPlain : extractPlainVals (S.ctors[c]).fields
        (buildFieldArgs U (S.ctors[c]).fields [] (hS _ (List.getElem_mem c.isLt)) pv (fun s => (ch s).encode)) =
        PlainVals.allVals U (S.ctors[c]).fields [] pv := by
      simpa using buildFieldArgs_extractPlain U (S.ctors[c]).fields []
        (hS _ (List.getElem_mem c.isLt)) pv (fun s => (ch s).encode)
    change zAppTel (minors c) (_ ++ _) ∈ motive _ (zTag c.val (zTuple _))
    rw [zAppTel_append]
    simp only [List.nil_append] at hIhsApp
    rw [hPlain] at hIhsApp
    exact hIhsApp

/-- Typing of `zTypeIndRec` for arbitrary motives at any universe level `0` through `5`. -/
theorem zTypeIndRec_mem {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (minors : Fin S.ctors.length → ZFCSet.{5})
    (hMinors : ∀ c, minors c ∈
      zMinorType (zTypeIndFamily U S hS) motive (fun args => zTag c.val (zTuple args)) (S.ctors[c]))
    (idx x : ZFCSet.{5}) (hx : x ∈ zTypeIndFamily U S hS idx) :
    zTypeIndRec U S hS minors idx x ∈ motive idx x := by
  obtain ⟨w, hw⟩ := zMemTypeIndFamily.mp hx; subst hw
  rw [zTypeIndRec_encode]
  exact WTree.evalRec_mem motive minors hMinors w

private theorem buildIhArgs_eq_zBuildRecIhs {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (minors : Fin S.ctors.length → ZFCSet.{5}) :
    (fs : List FieldShape) → (pvals : List ZFCSet.{5}) →
    (h : FieldsSmall C fs pvals) → (pv : PlainVals U fs pvals h) →
    (ch : (s : ChildSlot U fs pvals h pv) → WTree U S hS (childTarget U fs pvals h pv s)) →
    buildIhArgs U fs pvals h pv (fun s => (ch s).evalRec minors) =
      zBuildRecIhs (zTypeIndRec U S hS minors) fs pvals
        (buildFieldArgs U fs pvals h pv (fun s => (ch s).encode))
  | [], _, _, _, _ => rfl
  | .plain _ :: rest, pvals, h, ⟨_, pv⟩, ch =>
      buildIhArgs_eq_zBuildRecIhs U S hS minors rest _ _ pv ch
  | .recField binders targetIdx :: rest, pvals, h, pv, ch => by
    let bs := binders.map (fun B xs => B pvals xs)
    have hHead : zLamTel bs (fun bvals =>
        if hb : ValidTel bs bvals then
          (ch (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb))).evalRec minors
        else zEmpty) =
      zLamTel bs (fun bvals =>
        zTypeIndRec U S hS minors (targetIdx pvals bvals)
          (zAppTel (zLamTel bs (fun bvals' =>
            if hb' : ValidTel bs bvals' then
              (ch (.inl (BinderValsAux.ofValid U bs [] h.1 bvals' hb'))).encode
            else zEmpty)) bvals)) := by
      apply zLamTel_congr bs
      intro bvals hb
      rw [dif_pos hb, zAppTel_zLamTel bs hb, dif_pos hb]
      have hTgt : targetIdx pvals (BinderValsAux.vals U bs [] (BinderValsAux.ofValid U bs [] h.1 bvals hb)) =
          targetIdx pvals bvals :=
        congrArg (targetIdx pvals) (BinderValsAux.valsOfValid U bs [] h.1 bvals hb)
      let w0 : WTree U S hS
          (targetIdx pvals (BinderValsAux.vals U bs [] (BinderValsAux.ofValid U bs [] h.1 bvals hb))) :=
        ch (.inl (BinderValsAux.ofValid U bs [] h.1 bvals hb))
      have hRec := zTypeIndRec_encode U S hS minors (hTgt ▸ w0)
      rw [wtreeCastEncode hTgt, wtreeCastEvalRec minors hTgt] at hRec
      exact hRec.symm
    exact (congrArg (· :: _) hHead).trans
      (congrArg (_ :: ·) (buildIhArgs_eq_zBuildRecIhs U S hS minors rest pvals h.2 pv (fun s => ch (.inr s))))

/-- Exact `ι`-reduction for `zTypeIndRec` (arbitrary `S`, arbitrary `minors`, arbitrary motive level). -/
theorem zTypeIndRec_iota {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (minors : Fin S.ctors.length → ZFCSet.{5})
    (c : Fin S.ctors.length) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zTypeIndFamily U S hS) (S.ctors[c]) args) :
    zTypeIndRec U S hS minors
      ((S.ctors[c]).retIdx (extractPlainVals (S.ctors[c]).fields args))
      (zTag c.val (zTuple args)) =
    zAppTel (minors c)
      (args ++ zBuildRecIhs (zTypeIndRec U S hS minors) (S.ctors[c]).fields [] args) := by
  obtain ⟨pv, ch, hall, hbuild⟩ :=
    reconstruct_from_args U S hS (S.ctors[c]).fields [] args (hS _ (List.getElem_mem c.isLt)) hArgs
  have hRet : (S.ctors[c]).retIdx (PlainVals.allVals U (S.ctors[c]).fields [] pv) =
      (S.ctors[c]).retIdx (extractPlainVals (S.ctors[c]).fields args) := by
    rw [hall]; rfl
  let w : WTree U S hS ((S.ctors[c]).retIdx (extractPlainVals (S.ctors[c]).fields args)) :=
    hRet ▸ WTree.mk c pv ch
  have hwEnc : w.encode = zTag c.val (zTuple args) := by
    dsimp only [w]
    rw [wtreeCastEncode hRet]
    change zTag c.val (zTuple (buildFieldArgs U _ [] _ pv (fun s => (ch s).encode))) =
      zTag c.val (zTuple args)
    rw [hbuild]
  rw [← hwEnc, zTypeIndRec_encode]
  dsimp only [w]
  rw [wtreeCastEvalRec minors hRet]
  change zAppTel (minors c)
    (buildFieldArgs U _ [] _ pv (fun s => (ch s).encode) ++
     buildIhArgs U _ [] _ pv (fun s => (ch s).evalRec minors)) = _
  rw [buildIhArgs_eq_zBuildRecIhs U S hS minors _ [] _ pv ch, hbuild]

/-! ### Level-Indexed Wrappers (`l ∈ {1, 2, 3, 4, 5}`) for `zU l` -/

private theorem absurdLeFive {k : Nat} (h : k + 6 ≤ 5) : False :=
  Nat.not_succ_le_zero k
    (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))))

/-- Level-dispatched `Type`-universe inductive family for `l ∈ {1, 2, 3, 4, 5}`. -/
noncomputable def zTypeIndFamilyAt (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (idx : ZFCSet.{5}) : ZFCSet.{5} :=
  match l, hl, hS with
  | 1, _, hS => zTypeIndFamily smallU1 S hS idx
  | 2, _, hS => zTypeIndFamily smallU2 S hS idx
  | 3, _, hS => zTypeIndFamily smallU3 S hS idx
  | 4, _, hS => zTypeIndFamily smallU4 S hS idx
  | 5, _, hS => zTypeIndFamily smallU5 S hS idx
  | 0, hl, _ => (Nat.not_succ_le_zero 0 hl.1).elim
  | _ + 6, hl, _ => (absurdLeFive hl.2).elim

/-- Every level `l ∈ {1, 2, 3, 4, 5}` indexed inductive family lands in `zU l`. -/
theorem zTypeInd_mem_zU (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (idx : ZFCSet.{5}) :
    zTypeIndFamilyAt l hl S hS idx ∈ zU l := by
  match l, hl, hS with
  | 1, _, hS => exact zTypeIndFamily_mem_carrier smallU1 S hS idx
  | 2, _, hS => exact zTypeIndFamily_mem_carrier smallU2 S hS idx
  | 3, _, hS => exact zTypeIndFamily_mem_carrier smallU3 S hS idx
  | 4, _, hS => exact zTypeIndFamily_mem_carrier smallU4 S hS idx
  | 5, _, hS => exact zTypeIndFamily_mem_carrier smallU5 S hS idx
  | 0, hl, _ => exact (Nat.not_succ_le_zero 0 hl.1).elim
  | _ + 6, hl, _ => exact (absurdLeFive hl.2).elim

/-- Level-dispatched constructor introduction for `l ∈ {1, 2, 3, 4, 5}`. -/
theorem zTypeIndCtorAt_mem (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (c : Fin S.ctors.length) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zTypeIndFamilyAt l hl S hS) (S.ctors[c]) args) :
    zTag c.val (zTuple args) ∈
      zTypeIndFamilyAt l hl S hS
        ((S.ctors[c]).retIdx (extractPlainVals (S.ctors[c]).fields args)) := by
  match l, hl, hS, hArgs with
  | 1, _, hS, hArgs => exact zTypeIndCtor_mem smallU1 S hS c args hArgs
  | 2, _, hS, hArgs => exact zTypeIndCtor_mem smallU2 S hS c args hArgs
  | 3, _, hS, hArgs => exact zTypeIndCtor_mem smallU3 S hS c args hArgs
  | 4, _, hS, hArgs => exact zTypeIndCtor_mem smallU4 S hS c args hArgs
  | 5, _, hS, hArgs => exact zTypeIndCtor_mem smallU5 S hS c args hArgs
  | 0, hl, _, _ => exact (Nat.not_succ_le_zero 0 hl.1).elim
  | _ + 6, hl, _, _ => exact (absurdLeFive hl.2).elim

/-- Level-dispatched curried constructor value for `l ∈ {1, 2, 3, 4, 5}`. -/
noncomputable def zTypeIndCtorAt (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (c : Fin S.ctors.length) : ZFCSet.{5} :=
  zFieldsLam (zTypeIndFamilyAt l hl S hS) (S.ctors[c]).fields [] [] (fun _ allArgs =>
    zTag c.val (zTuple allArgs))

theorem zTypeIndCtorAt_curried_mem (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (c : Fin S.ctors.length) :
    zTypeIndCtorAt l hl S hS c ∈ zCtorType (zTypeIndFamilyAt l hl S hS) (S.ctors[c]) := by
  apply zFieldsLam_mem_zFieldsPi
  intro args hargs
  simpa using zTypeIndCtorAt_mem l hl S hS c args hargs

theorem zTypeIndCtorAt_apply (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (c : Fin S.ctors.length) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zTypeIndFamilyAt l hl S hS) (S.ctors[c]) args) :
    zAppTel (zTypeIndCtorAt l hl S hS c) args = zTag c.val (zTuple args) := by
  simpa [zTypeIndCtorAt] using zAppTel_zFieldsLam (S.ctors[c]).fields [] [] args hArgs

/-- Any `Type`-level inductive family with `ctors = []` is literally `zEmpty` at every index. -/
theorem zTypeEmpty_eq_empty {C : ZFCSet.{5}} (U : SmallUniv.{u} C) (S : IndShape)
    (hS : IndShapeSmall C S) (hEmpty : S.ctors = []) (idx : ZFCSet.{5}) :
    zTypeIndFamily U S hS idx = zEmpty := by
  apply zEqEmptyIff.mpr
  intro x hx
  obtain ⟨w, _⟩ := zMemTypeIndFamily.mp hx
  cases w with
  | mk c _ _ =>
    let n : Nat := c.val
    have hlt : n < S.ctors.length := c.isLt
    rw [hEmpty] at hlt
    exact Nat.not_lt_zero n hlt

/-- Level-dispatched empty-family characterization for `l ∈ {1, 2, 3, 4, 5}`. -/
theorem zTypeEmptyAt_eq_empty (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (hEmpty : S.ctors = []) (idx : ZFCSet.{5}) :
    zTypeIndFamilyAt l hl S hS idx = zEmpty := by
  match l, hl, hS with
  | 1, _, hS => exact zTypeEmpty_eq_empty smallU1 S hS hEmpty idx
  | 2, _, hS => exact zTypeEmpty_eq_empty smallU2 S hS hEmpty idx
  | 3, _, hS => exact zTypeEmpty_eq_empty smallU3 S hS hEmpty idx
  | 4, _, hS => exact zTypeEmpty_eq_empty smallU4 S hS hEmpty idx
  | 5, _, hS => exact zTypeEmpty_eq_empty smallU5 S hS hEmpty idx
  | 0, hl, _ => exact (Nat.not_succ_le_zero 0 hl.1).elim
  | _ + 6, hl, _ => exact (absurdLeFive hl.2).elim

/-- Level-dispatched structural recursor for `l ∈ {1, 2, 3, 4, 5}`. -/
noncomputable def zTypeIndRecAt (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (minors : Fin S.ctors.length → ZFCSet.{5})
    (idx x : ZFCSet.{5}) : ZFCSet.{5} :=
  match l, hl, hS with
  | 1, _, hS => zTypeIndRec smallU1 S hS minors idx x
  | 2, _, hS => zTypeIndRec smallU2 S hS minors idx x
  | 3, _, hS => zTypeIndRec smallU3 S hS minors idx x
  | 4, _, hS => zTypeIndRec smallU4 S hS minors idx x
  | 5, _, hS => zTypeIndRec smallU5 S hS minors idx x
  | 0, hl, _ => (Nat.not_succ_le_zero 0 hl.1).elim
  | _ + 6, hl, _ => (absurdLeFive hl.2).elim

/-- Typing of `zTypeIndRecAt` at any level `l ∈ {1, 2, 3, 4, 5}` and any motive level. -/
theorem zTypeIndRecAt_mem (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (minors : Fin S.ctors.length → ZFCSet.{5})
    (hMinors : ∀ c, minors c ∈
      zMinorType (zTypeIndFamilyAt l hl S hS) motive (fun args => zTag c.val (zTuple args)) (S.ctors[c]))
    (idx x : ZFCSet.{5}) (hx : x ∈ zTypeIndFamilyAt l hl S hS idx) :
    zTypeIndRecAt l hl S hS minors idx x ∈ motive idx x := by
  match l, hl, hS, hMinors, hx with
  | 1, _, hS, hMinors, hx => exact zTypeIndRec_mem smallU1 S hS motive minors hMinors idx x hx
  | 2, _, hS, hMinors, hx => exact zTypeIndRec_mem smallU2 S hS motive minors hMinors idx x hx
  | 3, _, hS, hMinors, hx => exact zTypeIndRec_mem smallU3 S hS motive minors hMinors idx x hx
  | 4, _, hS, hMinors, hx => exact zTypeIndRec_mem smallU4 S hS motive minors hMinors idx x hx
  | 5, _, hS, hMinors, hx => exact zTypeIndRec_mem smallU5 S hS motive minors hMinors idx x hx
  | 0, hl, _, _, _ => exact (Nat.not_succ_le_zero 0 hl.1).elim
  | _ + 6, hl, _, _, _ => exact (absurdLeFive hl.2).elim

/-- Exact `ι`-reduction for `zTypeIndRecAt` at any level `l ∈ {1, 2, 3, 4, 5}` and any motive level. -/
theorem zTypeIndRecAt_iota (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (minors : Fin S.ctors.length → ZFCSet.{5})
    (c : Fin S.ctors.length) (args : List ZFCSet.{5})
    (hArgs : CtorArgsValid (zTypeIndFamilyAt l hl S hS) (S.ctors[c]) args) :
    zTypeIndRecAt l hl S hS minors
      ((S.ctors[c]).retIdx (extractPlainVals (S.ctors[c]).fields args))
      (zTag c.val (zTuple args)) =
    zAppTel (minors c)
      (args ++ zBuildRecIhs (zTypeIndRecAt l hl S hS minors) (S.ctors[c]).fields [] args) := by
  match l, hl, hS, hArgs with
  | 1, _, hS, hArgs => exact zTypeIndRec_iota smallU1 S hS minors c args hArgs
  | 2, _, hS, hArgs => exact zTypeIndRec_iota smallU2 S hS minors c args hArgs
  | 3, _, hS, hArgs => exact zTypeIndRec_iota smallU3 S hS minors c args hArgs
  | 4, _, hS, hArgs => exact zTypeIndRec_iota smallU4 S hS minors c args hArgs
  | 5, _, hS, hArgs => exact zTypeIndRec_iota smallU5 S hS minors c args hArgs
  | 0, hl, _, _ => exact (Nat.not_succ_le_zero 0 hl.1).elim
  | _ + 6, hl, _, _ => exact (absurdLeFive hl.2).elim

end Dao.Analysis.Logic.AczelUniverse
