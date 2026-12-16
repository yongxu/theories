import Init

set_option warningAsError true
set_option genInjectivity false

/-! PRC5 Worker 6B: constructive iterative sets and relational function graphs.
Equality below is bisimulation, never equality of Lean functions or propositions.
This module is a semantic foundation, not a soundness proof for the object calculus.
-/
namespace DaoliUCIC

universe u v

inductive AczelV : Type (u + 1) where
  | mk (I : Type u) (f : I → AczelV) : AczelV

namespace AczelV

def Index : AczelV.{u} → Type u
  | .mk I _ => I

def child : (s : AczelV.{u}) → s.Index → AczelV.{u}
  | .mk _ f => f

def equiv : AczelV.{u} → AczelV.{u} → Prop
  | .mk _ f, .mk _ g =>
    (∀ i, ∃ j, equiv (f i) (g j)) ∧ (∀ j, ∃ i, equiv (f i) (g j))

infix:50 " ≈v " => equiv

theorem equiv_refl (a : AczelV.{u}) : a ≈v a := by
  induction a with
  | mk I f ih => exact ⟨fun i => ⟨i, ih i⟩, fun i => ⟨i, ih i⟩⟩

theorem equiv_symm {a b : AczelV.{u}} (h : a ≈v b) : b ≈v a := by
  induction a generalizing b with
  | mk I f ih =>
    cases b with
    | mk J g =>
      exact ⟨fun j => let ⟨i, hi⟩ := h.2 j; ⟨i, ih i hi⟩,
        fun i => let ⟨j, hj⟩ := h.1 i; ⟨j, ih i hj⟩⟩

theorem equiv_trans {a b c : AczelV.{u}} (h : a ≈v b) (k : b ≈v c) : a ≈v c := by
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

def mem (x : AczelV.{u}) : AczelV.{u} → Prop
  | .mk _ f => ∃ i, x ≈v f i

infix:50 " ∈v " => mem

theorem mem_child (s : AczelV.{u}) (i : s.Index) : s.child i ∈v s := by
  cases s
  exact ⟨i, equiv_refl _⟩

theorem mem_iff {x s : AczelV.{u}} : x ∈v s ↔ ∃ i, x ≈v s.child i := by
  cases s; exact Iff.rfl

theorem mem_congr_left {x y s : AczelV.{u}} (h : x ≈v y) : x ∈v s ↔ y ∈v s := by
  cases s with
  | mk I f =>
    exact ⟨fun ⟨i, hi⟩ => ⟨i, equiv_trans (equiv_symm h) hi⟩,
      fun ⟨i, hi⟩ => ⟨i, equiv_trans h hi⟩⟩

theorem mem_congr_right {x a b : AczelV.{u}} (h : a ≈v b) : x ∈v a ↔ x ∈v b := by
  cases a with
  | mk I f =>
    cases b with
    | mk J g =>
      constructor
      · intro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := h.1 i
        exact ⟨j, equiv_trans hi hj⟩
      · intro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := h.2 j
        exact ⟨i, equiv_trans hj (equiv_symm hi)⟩

theorem ext {a b : AczelV.{u}} : (∀ x, x ∈v a ↔ x ∈v b) ↔ a ≈v b := by
  constructor
  · intro h
    cases a with
    | mk I f =>
      cases b with
      | mk J g =>
        exact ⟨fun i => (h (f i)).1 ⟨i, equiv_refl _⟩,
          fun j => let ⟨i, hi⟩ := (h (g j)).2 ⟨j, equiv_refl _⟩;
            ⟨i, equiv_symm hi⟩⟩
  · intro h x; exact mem_congr_right h

def empty : AczelV.{u} := .mk PEmpty (fun e => nomatch e)

theorem not_mem_empty (x : AczelV.{u}) : ¬ x ∈v empty := fun ⟨i, _⟩ => nomatch i

def singleton (a : AczelV.{u}) : AczelV.{u} := .mk PUnit (fun _ => a)

theorem mem_singleton_iff {x a : AczelV.{u}} : x ∈v singleton a ↔ x ≈v a :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩

theorem singleton_equiv_iff {a b : AczelV.{u}} : singleton a ≈v singleton b ↔ a ≈v b :=
  ⟨fun h => let ⟨_, hab⟩ := h.1 PUnit.unit; hab,
    fun h => ⟨fun _ => ⟨PUnit.unit, h⟩, fun _ => ⟨PUnit.unit, h⟩⟩⟩

def upair (a b : AczelV.{u}) : AczelV.{u} :=
  .mk (ULift Bool) (fun i => if i.down then a else b)

theorem mem_upair_iff {x a b : AczelV.{u}} : x ∈v upair a b ↔ x ≈v a ∨ x ≈v b := by
  constructor
  · intro ⟨⟨i⟩, hi⟩
    cases i with
    | false => exact .inr hi
    | true => exact .inl hi
  · intro h
    cases h with
    | inl h => exact ⟨⟨true⟩, h⟩
    | inr h => exact ⟨⟨false⟩, h⟩

theorem upair_congr {a b c d : AczelV.{u}} (h : a ≈v c) (k : b ≈v d) :
    upair a b ≈v upair c d := by
  apply ext.mp
  intro x
  constructor
  · intro hx
    exact mem_upair_iff.mpr ((mem_upair_iff.mp hx).elim
      (fun ha => .inl (equiv_trans ha h)) (fun hb => .inr (equiv_trans hb k)))
  · intro hx
    exact mem_upair_iff.mpr ((mem_upair_iff.mp hx).elim
      (fun hc => .inl (equiv_trans hc (equiv_symm h)))
      (fun hd => .inr (equiv_trans hd (equiv_symm k))))

theorem upair_equiv_iff {a b c d : AczelV.{u}} :
    upair a b ≈v upair c d ↔ (a ≈v c ∧ b ≈v d) ∨ (a ≈v d ∧ b ≈v c) := by
  constructor
  · intro h
    have ha := mem_upair_iff.mp ((mem_congr_right h).mp
      (mem_upair_iff.mpr (Or.inl (equiv_refl a))))
    have hb := mem_upair_iff.mp ((mem_congr_right h).mp
      (mem_upair_iff.mpr (Or.inr (equiv_refl b))))
    have hc := mem_upair_iff.mp ((mem_congr_right h).mpr
      (mem_upair_iff.mpr (Or.inl (equiv_refl c))))
    have hd := mem_upair_iff.mp ((mem_congr_right h).mpr
      (mem_upair_iff.mpr (Or.inr (equiv_refl d))))
    cases ha with
    | inl hac =>
      cases hd with
      | inr hdb => exact .inl ⟨hac, equiv_symm hdb⟩
      | inl hda =>
        exact .inl ⟨hac, hb.elim
          (fun hbc => equiv_trans hbc (equiv_trans (equiv_symm hac) (equiv_symm hda)))
          id⟩
    | inr had =>
      cases hc with
      | inr hcb => exact .inr ⟨had, equiv_symm hcb⟩
      | inl hca =>
        exact .inr ⟨had, hb.elim id
          (fun hbd => equiv_trans hbd (equiv_trans (equiv_symm had) (equiv_symm hca)))⟩
  · intro h
    cases h with
    | inl h => exact upair_congr h.1 h.2
    | inr h =>
      apply ext.mp
      intro x
      constructor
      · intro hx
        exact mem_upair_iff.mpr ((mem_upair_iff.mp hx).elim
          (fun ha => .inr (equiv_trans ha h.1)) (fun hb => .inl (equiv_trans hb h.2)))
      · intro hx
        exact mem_upair_iff.mpr ((mem_upair_iff.mp hx).elim
          (fun hc => .inr (equiv_trans hc (equiv_symm h.2)))
          (fun hd => .inl (equiv_trans hd (equiv_symm h.1))))

theorem singleton_upair_iff {a b c : AczelV.{u}} :
    singleton a ≈v upair b c ↔ a ≈v b ∧ a ≈v c := by
  constructor
  · intro h
    exact ⟨equiv_symm (mem_singleton_iff.mp ((mem_congr_right h).mpr
      (mem_upair_iff.mpr (.inl (equiv_refl b))))),
      equiv_symm (mem_singleton_iff.mp ((mem_congr_right h).mpr
      (mem_upair_iff.mpr (.inr (equiv_refl c)))))⟩
  · intro h
    apply ext.mp
    intro x
    exact ⟨fun hx => mem_upair_iff.mpr (.inl (equiv_trans (mem_singleton_iff.mp hx) h.1)),
      fun hx => mem_singleton_iff.mpr ((mem_upair_iff.mp hx).elim
        (fun hb => equiv_trans hb (equiv_symm h.1))
        (fun hc => equiv_trans hc (equiv_symm h.2)))⟩

def pair (a b : AczelV.{u}) : AczelV.{u} := upair (singleton a) (upair a b)

theorem pair_equiv_iff {a b c d : AczelV.{u}} :
    pair a b ≈v pair c d ↔ a ≈v c ∧ b ≈v d := by
  constructor
  · intro h
    cases upair_equiv_iff.mp h with
    | inl h =>
      have hac := singleton_equiv_iff.mp h.1
      cases upair_equiv_iff.mp h.2 with
      | inl k => exact ⟨hac, k.2⟩
      | inr k => exact ⟨hac, equiv_trans k.2 (equiv_trans (equiv_symm hac) k.1)⟩
    | inr h =>
      have h₁ := singleton_upair_iff.mp h.1
      have h₂ := singleton_upair_iff.mp (equiv_symm h.2)
      exact ⟨h₁.1, equiv_trans (equiv_symm h₂.2) (equiv_trans h₂.1 h₁.2)⟩
  · intro h
    exact upair_congr (singleton_equiv_iff.mpr h.1) (upair_congr h.1 h.2)

def propSet (P : Prop) : AczelV.{u} := .mk (ULift.{u} (PLift P)) (fun _ => empty)

theorem mem_propSet_iff {x : AczelV.{u}} {P : Prop} :
    x ∈v propSet P ↔ x ≈v empty ∧ P :=
  ⟨fun ⟨i, h⟩ => ⟨h, i.down.down⟩, fun ⟨h, hp⟩ => ⟨⟨⟨hp⟩⟩, h⟩⟩

theorem propSet_equiv_iff {P Q : Prop} :
    (propSet P : AczelV.{u}) ≈v propSet Q ↔ (P ↔ Q) := by
  constructor
  · intro h
    exact ⟨fun hp => (mem_propSet_iff.mp ((mem_congr_right h).mp
      (mem_propSet_iff.mpr ⟨equiv_refl _, hp⟩))).2,
      fun hq => (mem_propSet_iff.mp ((mem_congr_right h).mpr
        (mem_propSet_iff.mpr ⟨equiv_refl _, hq⟩))).2⟩
  · intro h
    exact ⟨fun i => ⟨⟨⟨h.mp i.down.down⟩⟩, equiv_refl _⟩,
      fun j => ⟨⟨⟨h.mpr j.down.down⟩⟩, equiv_refl _⟩⟩

theorem propSet_false_empty (x : AczelV.{u}) : ¬ x ∈v propSet False :=
  fun h => (mem_propSet_iff.mp h).2

theorem propSet_proof_irrel {x y : AczelV.{u}} {P : Prop}
    (h : x ∈v propSet P) (k : y ∈v propSet P) : x ≈v y :=
  equiv_trans (mem_propSet_iff.mp h).1 (equiv_symm (mem_propSet_iff.mp k).1)

def propU : AczelV.{u} := .mk (ULift.{u} Prop) (fun p => propSet p.down)

theorem propSet_mem_propU (P : Prop) : (propSet P : AczelV.{u}) ∈v propU :=
  ⟨⟨P⟩, equiv_refl _⟩

theorem impredicative_forall (A : AczelV.{u}) (P : AczelV.{u} → Prop) :
    (propSet (∀ x, x ∈v A → P x) : AczelV.{u}) ∈v propU := propSet_mem_propU _

/-- Transport is membership preservation on one carrier; it extracts no witness
from a proposition into a data type. -/
theorem cast_is_identity {A B x : AczelV.{u}} (h : A ≈v B) (hx : x ∈v A) : x ∈v B :=
  (mem_congr_right h).mp hx

/-- Families must respect the equivalence used by their domain. -/
def FamilyExt (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}) : Prop :=
  ∀ x y, x ∈v A → y ∈v A → x ≈v y → B x ≈v B y

def GraphRel (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}) : Type u :=
  ∀ i : A.Index, (B (A.child i)).Index → Prop

def Admissible {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (r : GraphRel A B) : Prop :=
  (∀ i, ∃ j, r i j) ∧
  (∀ i k j l, A.child i ≈v A.child k → r i j → r k l →
    (B (A.child i)).child j ≈v (B (A.child k)).child l)

def graphSet {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (r : GraphRel A B) : AczelV.{u} :=
  .mk { p : (i : A.Index) × (B (A.child i)).Index // r p.1 p.2 }
    (fun p => pair (A.child p.val.1) ((B (A.child p.val.1)).child p.val.2))

/-- Both `GraphRel A B` and this subtype inhabit `Type u`, with no resizing. -/
def piSet (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}) : AczelV.{u} :=
  .mk { r : GraphRel A B // Admissible r } (fun r => graphSet r.val)

def AppRel (f x y : AczelV.{u}) : Prop := pair x y ∈v f

theorem app_congr {f g x x' y y' : AczelV.{u}}
    (hf : f ≈v g) (hx : x ≈v x') (hy : y ≈v y') :
    AppRel f x y ↔ AppRel g x' y' :=
  (mem_congr_left (pair_equiv_iff.mpr ⟨hx, hy⟩)).trans (mem_congr_right hf)

theorem mem_graphSet_iff {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {r : GraphRel A B} {z : AczelV.{u}} :
    z ∈v graphSet r ↔ ∃ i j, r i j ∧
      z ≈v pair (A.child i) ((B (A.child i)).child j) := by
  constructor
  · intro ⟨⟨⟨i, j⟩, hr⟩, hz⟩; exact ⟨i, j, hr, hz⟩
  · intro ⟨i, j, hr, hz⟩; exact ⟨⟨⟨i, j⟩, hr⟩, hz⟩

theorem app_graphSet_iff {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {r : GraphRel A B} {x y : AczelV.{u}} :
    AppRel (graphSet r) x y ↔ ∃ i j, r i j ∧
      x ≈v A.child i ∧ y ≈v (B (A.child i)).child j := by
  constructor
  · intro h
    obtain ⟨i, j, hr, hp⟩ := mem_graphSet_iff.mp h
    exact ⟨i, j, hr, pair_equiv_iff.mp hp⟩
  · intro ⟨i, j, hr, hp⟩
    exact mem_graphSet_iff.mpr ⟨i, j, hr, pair_equiv_iff.mpr hp⟩

/-- The edge condition excludes extra, non-pair members of a function graph. -/
structure FunctionalGraph (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u})
    (f : AczelV.{u}) : Prop where
  edges : ∀ z, z ∈v f → ∃ x y, x ∈v A ∧ y ∈v B x ∧ z ≈v pair x y
  total : ∀ x, x ∈v A → ∃ y, AppRel f x y
  unique : ∀ x y z, AppRel f x y → AppRel f x z → y ≈v z

theorem FunctionalGraph.congr {A f g : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (h : FunctionalGraph A B f) (he : f ≈v g) : FunctionalGraph A B g where
  edges z hz := h.edges z ((mem_congr_right he).mpr hz)
  total x hx := let ⟨y, hy⟩ := h.total x hx; ⟨y, (mem_congr_right he).mp hy⟩
  unique x y z hy hz := h.unique x y z
    ((mem_congr_right he).mpr hy) ((mem_congr_right he).mpr hz)

theorem graphSet_functional {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {r : GraphRel A B} (hr : Admissible r) : FunctionalGraph A B (graphSet r) where
  edges z hz := by
    obtain ⟨i, j, _, hp⟩ := mem_graphSet_iff.mp hz
    exact ⟨_, _, mem_child A i, mem_child _ j, hp⟩
  total x hx := by
    obtain ⟨i, hi⟩ := mem_iff.mp hx
    obtain ⟨j, hj⟩ := hr.1 i
    exact ⟨_, app_graphSet_iff.mpr ⟨i, j, hj, hi, equiv_refl _⟩⟩
  unique x y z hy hz := by
    obtain ⟨i, j, hij, hxi, hyj⟩ := app_graphSet_iff.mp hy
    obtain ⟨k, l, hkl, hxk, hzl⟩ := app_graphSet_iff.mp hz
    exact equiv_trans hyj (equiv_trans
      (hr.2 i k j l (equiv_trans (equiv_symm hxi) hxk) hij hkl) (equiv_symm hzl))

theorem FunctionalGraph.app_typed {A f x y : AczelV.{u}}
    {B : AczelV.{u} → AczelV.{u}} (h : FunctionalGraph A B f)
    (extB : FamilyExt A B) (ha : AppRel f x y) : x ∈v A ∧ y ∈v B x := by
  obtain ⟨a, b, haA, hbB, hab⟩ := h.edges (pair x y) ha
  have hp := pair_equiv_iff.mp hab
  have hxA := (mem_congr_left hp.1).mpr haA
  exact ⟨hxA, (mem_congr_right (extB a x haA hxA (equiv_symm hp.1))).mp
    ((mem_congr_left hp.2).mpr hbB)⟩

def representedRel {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (f : AczelV.{u}) : GraphRel A B :=
  fun i j => AppRel f (A.child i) ((B (A.child i)).child j)

theorem representedRel_admissible {A f : AczelV.{u}}
    {B : AczelV.{u} → AczelV.{u}} (h : FunctionalGraph A B f) (extB : FamilyExt A B) :
    Admissible (representedRel (A := A) (B := B) f) := by
  constructor
  · intro i
    obtain ⟨y, hy⟩ := h.total (A.child i) (mem_child A i)
    obtain ⟨j, hj⟩ := mem_iff.mp (h.app_typed extB hy).2
    exact ⟨j, (app_congr (equiv_refl f) (equiv_refl _) hj).mp hy⟩
  · intro i k j l hik hij hkl
    exact h.unique _ _ _ ((app_congr (equiv_refl f) hik (equiv_refl _)).mp hij) hkl

theorem graphSet_representedRel {A f : AczelV.{u}}
    {B : AczelV.{u} → AczelV.{u}} (h : FunctionalGraph A B f) (extB : FamilyExt A B) :
    graphSet (representedRel (A := A) (B := B) f) ≈v f := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨i, j, hr, he⟩ := mem_graphSet_iff.mp hz
    exact (mem_congr_left he).mpr hr
  · intro hz
    obtain ⟨x, y, hx, hy, hxy⟩ := h.edges z hz
    obtain ⟨i, hi⟩ := mem_iff.mp hx
    have hy' := (mem_congr_right (extB x (A.child i) hx (mem_child A i) hi)).mp hy
    obtain ⟨j, hj⟩ := mem_iff.mp hy'
    have hp := pair_equiv_iff.mpr ⟨hi, hj⟩
    have hr : representedRel (A := A) (B := B) f i j :=
      (mem_congr_left hp).mp ((mem_congr_left hxy).mp hz)
    exact mem_graphSet_iff.mpr ⟨i, j, hr, equiv_trans hxy hp⟩

theorem mem_piSet_iff {A f : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) : f ∈v piSet A B ↔ FunctionalGraph A B f := by
  constructor
  · intro ⟨⟨r, hr⟩, he⟩
    exact (graphSet_functional hr).congr (equiv_symm he)
  · intro h
    exact ⟨⟨representedRel f, representedRel_admissible h extB⟩,
      equiv_symm (graphSet_representedRel h extB)⟩

theorem app_exists {A f x : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (hf : f ∈v piSet A B) (hx : x ∈v A) :
    ∃ y, AppRel f x y ∧ y ∈v B x := by
  have h := (mem_piSet_iff extB).mp hf
  obtain ⟨y, hy⟩ := h.total x hx
  exact ⟨y, hy, (h.app_typed extB hy).2⟩

theorem app_unique {A f x y z : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (hf : f ∈v piSet A B)
    (hy : AppRel f x y) (hz : AppRel f x z) : y ≈v z :=
  ((mem_piSet_iff extB).mp hf).unique x y z hy hz

/-- Relational lambda construction needs saturation in the output representative,
not a chosen output. Coherence includes equivalent input representatives. -/
structure BodyTotal (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u})
    (body : AczelV.{u} → AczelV.{u} → Prop) : Prop where
  total : ∀ x, x ∈v A → ∃ y, y ∈v B x ∧ body x y
  coherent : ∀ x x' y y', x ∈v A → x' ∈v A → x ≈v x' →
    body x y → body x' y' → y ≈v y'
  congr : ∀ x x' y y', x ≈v x' → y ≈v y' → (body x y ↔ body x' y')

def lamGraph (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u})
    (body : AczelV.{u} → AczelV.{u} → Prop) : AczelV.{u} :=
  graphSet (A := A) (B := B) (fun i j => body (A.child i) ((B (A.child i)).child j))

theorem lamGraph_mem {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {body : AczelV.{u} → AczelV.{u} → Prop} (h : BodyTotal A B body) :
    lamGraph A B body ∈v piSet A B := by
  refine ⟨⟨_, ?_⟩, equiv_refl _⟩
  constructor
  · intro i
    obtain ⟨y, hy, hb⟩ := h.total (A.child i) (mem_child A i)
    obtain ⟨j, hj⟩ := mem_iff.mp hy
    exact ⟨j, (h.congr _ _ _ _ (equiv_refl _) hj).mp hb⟩
  · intro i k j l hik hij hkl
    exact h.coherent _ _ _ _ (mem_child A i) (mem_child A k) hik hij hkl

theorem beta_sound {A x y : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {body : AczelV.{u} → AczelV.{u} → Prop} (h : BodyTotal A B body)
    (extB : FamilyExt A B) (hx : x ∈v A) (hy : y ∈v B x) :
    AppRel (lamGraph A B body) x y ↔ body x y := by
  constructor
  · intro ha
    obtain ⟨i, j, hb, hi, hj⟩ := app_graphSet_iff.mp ha
    exact (h.congr _ _ _ _ hi hj).mpr hb
  · intro hb
    obtain ⟨i, hi⟩ := mem_iff.mp hx
    obtain ⟨j, hj⟩ := mem_iff.mp
      ((mem_congr_right (extB x (A.child i) hx (mem_child A i) hi)).mp hy)
    exact app_graphSet_iff.mpr ⟨i, j, (h.congr _ _ _ _ hi hj).mp hb, hi, hj⟩

theorem eta_sound {A f : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (hf : f ∈v piSet A B) :
    lamGraph A B (AppRel f) ≈v f :=
  graphSet_representedRel ((mem_piSet_iff extB).mp hf) extB

theorem piSet_congr {A A' : AczelV.{u}} {B B' : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (extB' : FamilyExt A' B')
    (hA : A ≈v A') (hB : ∀ x, x ∈v A → B x ≈v B' x) :
    piSet A B ≈v piSet A' B' := by
  apply ext.mp
  intro f
  constructor
  · intro hf
    have h := (mem_piSet_iff extB).mp hf
    apply (mem_piSet_iff extB').mpr
    refine ⟨?_, ?_, h.unique⟩
    · intro z hz
      obtain ⟨x, y, hx, hy, he⟩ := h.edges z hz
      exact ⟨x, y, (mem_congr_right hA).mp hx, (mem_congr_right (hB x hx)).mp hy, he⟩
    · intro x hx; exact h.total x ((mem_congr_right hA).mpr hx)
  · intro hf
    have h := (mem_piSet_iff extB').mp hf
    apply (mem_piSet_iff extB).mpr
    refine ⟨?_, ?_, h.unique⟩
    · intro z hz
      obtain ⟨x, y, hx, hy, he⟩ := h.edges z hz
      have hx' := (mem_congr_right hA).mpr hx
      exact ⟨x, y, hx', (mem_congr_right (hB x hx')).mpr hy, he⟩
    · intro x hx; exact h.total x ((mem_congr_right hA).mp hx)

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

theorem mem_liftV_iff {x : AczelV.{u + 1}} {a : AczelV.{u}} :
    x ∈v liftV a ↔ ∃ y, y ∈v a ∧ x ≈v liftV y := by
  cases a with
  | mk I f =>
    constructor
    · intro ⟨i, hi⟩; exact ⟨f i.down, ⟨i.down, equiv_refl _⟩, hi⟩
    · intro ⟨y, ⟨i, hi⟩, hx⟩
      exact ⟨⟨i⟩, equiv_trans hx (liftV_equiv_iff.mpr hi)⟩

theorem liftV_empty : liftV (empty : AczelV.{u}) ≈v empty :=
  ⟨(fun i => nomatch i.down), (fun i => nomatch i)⟩

theorem liftV_singleton (a : AczelV.{u}) : liftV (singleton a) ≈v singleton (liftV a) :=
  ⟨fun _ => ⟨PUnit.unit, equiv_refl _⟩,
    fun _ => ⟨⟨PUnit.unit⟩, equiv_refl _⟩⟩

theorem liftV_upair (a b : AczelV.{u}) : liftV (upair a b) ≈v upair (liftV a) (liftV b) := by
  constructor
  · intro ⟨⟨i⟩⟩
    refine ⟨⟨i⟩, ?_⟩
    cases i <;> exact equiv_refl _
  · intro ⟨i⟩
    refine ⟨⟨⟨i⟩⟩, ?_⟩
    cases i <;> exact equiv_refl _

theorem liftV_pair (a b : AczelV.{u}) : liftV (pair a b) ≈v pair (liftV a) (liftV b) :=
  equiv_trans (liftV_upair _ _) (upair_congr (liftV_singleton a) (liftV_upair a b))

theorem liftV_propSet (P : Prop) : liftV (propSet P : AczelV.{u}) ≈v propSet P :=
  ⟨fun i => ⟨⟨⟨i.down.down.down⟩⟩, liftV_empty⟩,
    fun j => ⟨⟨⟨⟨j.down.down⟩⟩⟩, liftV_empty⟩⟩

theorem liftV_propU : liftV (propU : AczelV.{u}) ≈v propU :=
  ⟨fun i => ⟨⟨i.down.down⟩, liftV_propSet _⟩,
    fun j => ⟨⟨⟨j.down⟩⟩, liftV_propSet _⟩⟩

theorem liftV_app_iff {f x y : AczelV.{u}} :
    AppRel (liftV f) (liftV x) (liftV y) ↔ AppRel f x y :=
  (mem_congr_left (liftV_pair x y)).symm.trans liftV_mem_iff

/-- The universe of all lower-level iterative sets is one level higher. -/
def typeU : AczelV.{u + 1} := .mk AczelV.{u} liftV

theorem liftV_mem_typeU (a : AczelV.{u}) : liftV a ∈v typeU := ⟨a, equiv_refl _⟩

theorem mem_typeU_iff {x : AczelV.{u + 1}} :
    x ∈v typeU ↔ ∃ a : AczelV.{u}, x ≈v liftV a := Iff.rfl

theorem propU_mem_typeU : (propU : AczelV.{u + 1}) ∈v typeU :=
  ⟨propU, equiv_symm liftV_propU⟩

theorem not_mem_self (a : AczelV.{u}) : ¬ a ∈v a := by
  induction a with
  | mk I f ih =>
    intro ⟨i, hi⟩
    exact ih i ((mem_congr_right hi).mp (mem_child (.mk I f) i))

theorem no_universal_set : ¬ ∃ U : AczelV.{u}, ∀ x : AczelV.{u}, x ∈v U :=
  fun ⟨U, h⟩ => not_mem_self U (h U)

def unitSet : AczelV.{u} := singleton empty
def boolSet : AczelV.{u} := upair empty (singleton empty)
def emptySet : AczelV.{u} := propSet False
def orSet (P Q : Prop) : AczelV.{u} := propSet (P ∨ Q)
def eqSet (_A a b : AczelV.{u}) : AczelV.{u} := propSet (a ≈v b)
def accSet (A : AczelV.{u}) (R : AczelV.{u} → AczelV.{u} → Prop)
    (x : AczelV.{u}) : AczelV.{u} := propSet (Acc (fun y z => y ∈v A ∧ R y z) x)

theorem empty_not_equiv_singleton : ¬ (empty : AczelV.{u}) ≈v singleton empty := by
  intro h
  exact not_mem_empty empty ((mem_congr_right h).mpr
    (mem_singleton_iff.mpr (equiv_refl _)))

theorem eqSet_refl (A a : AczelV.{u}) : empty ∈v eqSet A a a :=
  mem_propSet_iff.mpr ⟨equiv_refl _, equiv_refl _⟩

/-- Large elimination into any extensional family on the shared carrier. -/
theorem eqSet_elim {A a b p x : AczelV.{u}} {C : AczelV.{u} → AczelV.{u}}
    (extC : FamilyExt A C) (ha : a ∈v A) (hb : b ∈v A)
    (hp : p ∈v eqSet A a b) (hx : x ∈v C a) : x ∈v C b :=
  cast_is_identity (extC a b ha hb (mem_propSet_iff.mp hp).2) hx

theorem orSet_elim {P Q S : Prop} {p : AczelV.{u}}
    (hp : p ∈v orSet P Q) (left : P → S) (right : Q → S) : S :=
  (mem_propSet_iff.mp hp).2.elim left right

/-- Accessibility elimination is into the relational proposition `E`. -/
theorem accSet_induction {A x p : AczelV.{u}} {R : AczelV.{u} → AczelV.{u} → Prop}
    (hp : p ∈v accSet A R x) (E : AczelV.{u} → Prop)
    (step : ∀ z, (∀ y, y ∈v A → R y z → E y) → E z) : E x := by
  have h := (mem_propSet_iff.mp hp).2
  clear hp
  induction h with
  | intro z _ ih => exact step z (fun y hy hr => ih y ⟨hy, hr⟩)

def insert (a s : AczelV.{u}) : AczelV.{u} :=
  .mk (Sum PUnit s.Index) (fun i => match i with | .inl _ => a | .inr j => s.child j)

theorem mem_insert_iff {x a s : AczelV.{u}} : x ∈v insert a s ↔ x ≈v a ∨ x ∈v s := by
  constructor
  · intro ⟨i, hi⟩
    cases i with
    | inl _ => exact .inl hi
    | inr j => exact .inr (mem_iff.mpr ⟨j, hi⟩)
  · intro h
    cases h with
    | inl hi => exact ⟨.inl PUnit.unit, hi⟩
    | inr hj => let ⟨j, h⟩ := mem_iff.mp hj; exact ⟨.inr j, h⟩

def vonNeumann : Nat → AczelV.{u}
  | 0 => empty
  | n + 1 => insert (vonNeumann n) (vonNeumann n)

def natSet : AczelV.{u} := .mk (ULift.{u} Nat) (fun n => vonNeumann n.down)

theorem vonNeumann_mem_natSet (n : Nat) : (vonNeumann n : AczelV.{u}) ∈v natSet :=
  ⟨⟨n⟩, equiv_refl _⟩

theorem mem_natSet_iff {x : AczelV.{u}} : x ∈v natSet ↔ ∃ n, x ≈v vonNeumann n :=
  ⟨fun ⟨n, h⟩ => ⟨n.down, h⟩, fun ⟨n, h⟩ => ⟨⟨n⟩, h⟩⟩

theorem natSet_induction {x : AczelV.{u}} (hx : x ∈v natSet) (P : AczelV.{u} → Prop)
    (extP : ∀ a b, a ≈v b → P a → P b) (zero : P empty)
    (succ : ∀ n, P (vonNeumann n) → P (vonNeumann (n + 1))) : P x := by
  obtain ⟨n, hn⟩ := mem_natSet_iff.mp hx
  have h : ∀ n, P (vonNeumann n) := fun n => Nat.rec zero succ n
  exact extP _ _ (equiv_symm hn) (h n)

/-- Impredicative product formation uses inhabited fibers, not ordinary graphs. -/
def propPiSet (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}) : AczelV.{u} :=
  propSet (∀ x, x ∈v A → ∃ y, y ∈v B x)

theorem propPiSet_mem_propU (A : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}) :
    propPiSet A B ∈v propU := propSet_mem_propU _

theorem propPiSet_intro {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (h : ∀ x, x ∈v A → ∃ y, y ∈v B x) : empty ∈v propPiSet A B :=
  mem_propSet_iff.mpr ⟨equiv_refl _, h⟩

theorem propPiSet_elim {A f x : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (h : f ∈v propPiSet A B) (hx : x ∈v A) : ∃ y, y ∈v B x :=
  (mem_propSet_iff.mp h).2 x hx

theorem propPiSet_congr {A A' : AczelV.{u}} {B B' : AczelV.{u} → AczelV.{u}}
    (hA : A ≈v A') (hB : ∀ x, x ∈v A → B x ≈v B' x) :
    propPiSet A B ≈v propPiSet A' B' := by
  apply propSet_equiv_iff.mpr
  constructor
  · intro h x hx
    have hx' := (mem_congr_right hA).mpr hx
    obtain ⟨y, hy⟩ := h x hx'
    exact ⟨y, (mem_congr_right (hB x hx')).mp hy⟩
  · intro h x hx
    obtain ⟨y, hy⟩ := h x ((mem_congr_right hA).mp hx)
    exact ⟨y, (mem_congr_right (hB x hx)).mpr hy⟩

theorem empty_mem_of_inhabited_prop {P : AczelV.{u}} (hP : P ∈v propU)
    (h : ∃ y, y ∈v P) : empty ∈v P := by
  obtain ⟨Q, hQ⟩ := hP
  obtain ⟨y, hy⟩ := h
  have hq := (mem_propSet_iff.mp ((mem_congr_right hQ).mp hy)).2
  exact (mem_congr_right hQ).mpr (mem_propSet_iff.mpr ⟨equiv_refl _, hq⟩)

theorem propPiSet_app {A f x : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (hB : ∀ a, a ∈v A → B a ∈v propU)
    (hf : f ∈v propPiSet A B) (hx : x ∈v A) : empty ∈v B x :=
  empty_mem_of_inhabited_prop (hB x hx) (propPiSet_elim hf hx)

theorem propPiSet_lam {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {body : AczelV.{u} → AczelV.{u} → Prop} (h : BodyTotal A B body) :
    empty ∈v propPiSet A B :=
  propPiSet_intro (fun x hx => let ⟨y, hy, _⟩ := h.total x hx; ⟨y, hy⟩)

/-- The semantic IMax split is explicit and never truncates universe levels. -/
def splitPiSet (codLevel : Nat) (A : AczelV.{u})
    (B : AczelV.{u} → AczelV.{u}) : AczelV.{u} :=
  if codLevel = 0 then propPiSet A B else piSet A B

/-- Type-directed application erases a proof-valued result. The nonzero branch
retains ordinary functional-graph application. -/
def SplitAppRel (codLevel : Nat) (A : AczelV.{u})
    (B : AczelV.{u} → AczelV.{u}) (f x y : AczelV.{u}) : Prop :=
  if codLevel = 0 then f ∈v propPiSet A B ∧ x ∈v A ∧ y ≈v empty
  else AppRel f x y

theorem splitPiSet_congr {n : Nat} {A A' : AczelV.{u}}
    {B B' : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (extB' : FamilyExt A' B')
    (hA : A ≈v A') (hB : ∀ x, x ∈v A → B x ≈v B' x) :
    splitPiSet n A B ≈v splitPiSet n A' B' := by
  unfold splitPiSet
  split
  · exact propPiSet_congr hA hB
  · exact piSet_congr extB extB' hA hB

theorem split_app_exists {n : Nat} {A f x : AczelV.{u}}
    {B : AczelV.{u} → AczelV.{u}}
    (extB : FamilyExt A B) (propB : n = 0 → ∀ a, a ∈v A → B a ∈v propU)
    (hf : f ∈v splitPiSet n A B) (hx : x ∈v A) :
    ∃ y, SplitAppRel n A B f x y ∧ y ∈v B x := by
  unfold splitPiSet at hf
  unfold SplitAppRel
  split at hf
  · rename_i hn
    refine ⟨empty, ?_, propPiSet_app (propB hn) hf hx⟩
    rw [if_pos hn]
    exact ⟨hf, hx, equiv_refl _⟩
  · rename_i hn
    obtain ⟨y, hy, ht⟩ := app_exists extB hf hx
    refine ⟨y, ?_, ht⟩
    rw [if_neg hn]
    exact hy

theorem split_app_unique {n : Nat} {A f x y z : AczelV.{u}}
    {B : AczelV.{u} → AczelV.{u}} (extB : FamilyExt A B)
    (hf : f ∈v splitPiSet n A B)
    (hy : SplitAppRel n A B f x y) (hz : SplitAppRel n A B f x z) : y ≈v z := by
  unfold splitPiSet at hf
  unfold SplitAppRel at hy hz
  split at hf
  · rename_i hn
    rw [if_pos hn] at hy hz
    exact equiv_trans hy.2.2 (equiv_symm hz.2.2)
  · rename_i hn
    rw [if_neg hn] at hy hz
    exact app_unique extB hf hy hz

/-- Relational fibers are collected from an explicit universe set. This avoids
choosing a denotation separately for each argument. -/
def collectFiber (U : AczelV.{u}) (R : AczelV.{u} → AczelV.{u} → Prop)
    (x : AczelV.{u}) : AczelV.{u} :=
  .mk { p : (i : U.Index) × (U.child i).Index // R x (U.child p.1) }
    (fun p => (U.child p.val.1).child p.val.2)

theorem mem_collectFiber_iff {U x y : AczelV.{u}}
    {R : AczelV.{u} → AczelV.{u} → Prop} :
    y ∈v collectFiber U R x ↔ ∃ i, R x (U.child i) ∧ y ∈v U.child i := by
  constructor
  · intro ⟨⟨⟨i, j⟩, hr⟩, hy⟩
    exact ⟨i, hr, mem_iff.mpr ⟨j, hy⟩⟩
  · intro ⟨i, hr, hy⟩
    obtain ⟨j, hj⟩ := mem_iff.mp hy
    exact ⟨⟨⟨i, j⟩, hr⟩, hj⟩

theorem collectFiber_equiv {U x B : AczelV.{u}}
    {R : AczelV.{u} → AczelV.{u} → Prop}
    (hB : B ∈v U) (hr : R x B)
    (sat : ∀ C D, C ≈v D → R x C → R x D)
    (unique : ∀ C D, R x C → R x D → C ≈v D) : collectFiber U R x ≈v B := by
  apply ext.mp
  intro y
  constructor
  · intro hy
    obtain ⟨i, hi, hy⟩ := mem_collectFiber_iff.mp hy
    exact (mem_congr_right (unique _ _ hi hr)).mp hy
  · intro hy
    obtain ⟨i, hi⟩ := mem_iff.mp hB
    exact mem_collectFiber_iff.mpr ⟨i, sat _ _ hi hr, (mem_congr_right hi).mp hy⟩

theorem collectFiber_congr {U x x' : AczelV.{u}}
    {R : AczelV.{u} → AczelV.{u} → Prop}
    (h : ∀ B, R x B ↔ R x' B) : collectFiber U R x ≈v collectFiber U R x' := by
  apply ext.mp
  intro y
  constructor
  · intro hy
    obtain ⟨i, hi, hy⟩ := mem_collectFiber_iff.mp hy
    exact mem_collectFiber_iff.mpr ⟨i, (h _).mp hi, hy⟩
  · intro hy
    obtain ⟨i, hi, hy⟩ := mem_collectFiber_iff.mp hy
    exact mem_collectFiber_iff.mpr ⟨i, (h _).mpr hi, hy⟩

theorem mem_liftV_children_iff {x : AczelV.{u + 1}} {A : AczelV.{u}} :
    x ∈v liftV A ↔ ∃ i, x ≈v liftV (A.child i) := by
  cases A with
  | mk I f =>
    exact ⟨fun ⟨i, hi⟩ => ⟨i.down, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i⟩, hi⟩⟩

theorem mem_liftV_graphSet_iff {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {r : GraphRel A B} {z : AczelV.{u + 1}} :
    z ∈v liftV (graphSet r) ↔ ∃ i j, r i j ∧
      z ≈v pair (liftV (A.child i)) (liftV ((B (A.child i)).child j)) := by
  constructor
  · intro hz
    obtain ⟨⟨⟨i, j⟩, hr⟩, he⟩ := mem_liftV_children_iff.mp hz
    exact ⟨i, j, hr, equiv_trans he (liftV_pair _ _)⟩
  · intro ⟨i, j, hr, he⟩
    exact mem_liftV_children_iff.mpr ⟨⟨⟨i, j⟩, hr⟩,
      equiv_trans he (equiv_symm (liftV_pair _ _))⟩

theorem FunctionalGraph.liftV_app {A f : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (h : FunctionalGraph A B f) {x y : AczelV.{u + 1}} (ha : AppRel (liftV f) x y) :
    ∃ a b, AppRel f a b ∧ x ≈v liftV a ∧ y ≈v liftV b := by
  obtain ⟨t, ht, hp⟩ := mem_liftV_iff.mp ha
  obtain ⟨a, b, _, _, he⟩ := h.edges t ht
  have pairEq := equiv_trans hp (equiv_trans (liftV_equiv_iff.mpr he) (liftV_pair a b))
  exact ⟨a, b, (mem_congr_left he).mp ht, pair_equiv_iff.mp pairEq⟩

theorem FunctionalGraph.lift_graph {A f : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {C : AczelV.{u + 1} → AczelV.{u + 1}} (h : FunctionalGraph A B f)
    (agree : ∀ a, a ∈v A → liftV (B a) ≈v C (liftV a)) :
    FunctionalGraph (liftV A) C (liftV f) where
  edges z hz := by
    obtain ⟨t, ht, he⟩ := mem_liftV_iff.mp hz
    obtain ⟨a, b, ha, hb, hp⟩ := h.edges t ht
    exact ⟨liftV a, liftV b, liftV_mem_iff.mpr ha,
      (mem_congr_right (agree a ha)).mp (liftV_mem_iff.mpr hb),
      equiv_trans he (equiv_trans (liftV_equiv_iff.mpr hp) (liftV_pair a b))⟩
  total x hx := by
    obtain ⟨a, ha, he⟩ := mem_liftV_iff.mp hx
    obtain ⟨b, hb⟩ := h.total a ha
    exact ⟨liftV b, (app_congr (equiv_refl _) (equiv_symm he) (equiv_refl _)).mp
      (liftV_app_iff.mpr hb)⟩
  unique x y z hy hz := by
    obtain ⟨a, b, hab, hxa, hyb⟩ := h.liftV_app hy
    obtain ⟨c, d, hcd, hxc, hzd⟩ := h.liftV_app hz
    have hac := liftV_equiv_iff.mp (equiv_trans (equiv_symm hxa) hxc)
    have hbd := h.unique c b d ((app_congr (equiv_refl _) hac (equiv_refl _)).mp hab) hcd
    exact equiv_trans hyb (equiv_trans (liftV_equiv_iff.mpr hbd) (equiv_symm hzd))

/-- Lifting commutes with dependent graph products. The upper family is supplied
extensionally on the lifted domain, with explicit agreement on lower values. -/
theorem liftV_piSet {A : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    {C : AczelV.{u + 1} → AczelV.{u + 1}}
    (extB : FamilyExt A B) (extC : FamilyExt (liftV A) C)
    (agree : ∀ a, a ∈v A → liftV (B a) ≈v C (liftV a)) :
    liftV (piSet A B) ≈v piSet (liftV A) C := by
  apply ext.mp
  intro f
  constructor
  · intro hf
    obtain ⟨g, hg, he⟩ := mem_liftV_iff.mp hf
    exact (mem_piSet_iff extC).mpr
      ((((mem_piSet_iff extB).mp hg).lift_graph agree).congr (equiv_symm he))
  · intro hf
    have h := (mem_piSet_iff extC).mp hf
    let r : GraphRel A B := fun i j =>
      AppRel f (liftV (A.child i)) (liftV ((B (A.child i)).child j))
    have hr : Admissible r := by
      constructor
      · intro i
        obtain ⟨y, hy⟩ := h.total _ (liftV_mem_iff.mpr (mem_child A i))
        have hyB := (mem_congr_right (agree _ (mem_child A i))).mpr (h.app_typed extC hy).2
        obtain ⟨j, hj⟩ := mem_liftV_children_iff.mp hyB
        exact ⟨j, (app_congr (equiv_refl _) (equiv_refl _) hj).mp hy⟩
      · intro i k j l hik hij hkl
        exact liftV_equiv_iff.mp (h.unique _ _ _
          ((app_congr (equiv_refl _) (liftV_equiv_iff.mpr hik) (equiv_refl _)).mp hij) hkl)
    have he : liftV (graphSet r) ≈v f := by
      apply ext.mp
      intro z
      constructor
      · intro hz
        obtain ⟨i, j, hij, hp⟩ := mem_liftV_graphSet_iff.mp hz
        exact (mem_congr_left hp).mpr hij
      · intro hz
        obtain ⟨x, y, hx, hy, hp⟩ := h.edges z hz
        obtain ⟨i, hi⟩ := mem_liftV_children_iff.mp hx
        have hy' := (mem_congr_right (extC x _ hx (liftV_mem_iff.mpr (mem_child A i)) hi)).mp hy
        have hyB := (mem_congr_right (agree _ (mem_child A i))).mpr hy'
        obtain ⟨j, hj⟩ := mem_liftV_children_iff.mp hyB
        have hp' := equiv_trans hp (pair_equiv_iff.mpr ⟨hi, hj⟩)
        exact mem_liftV_graphSet_iff.mpr ⟨i, j, (mem_congr_left hp').mp hz, hp'⟩
    exact mem_liftV_iff.mpr ⟨graphSet r, ⟨⟨r, hr⟩, equiv_refl _⟩, equiv_symm he⟩

/-- A bounded relational family has outputs in a supplied universe, is
saturated in the output, and is functional across equivalent inputs. -/
structure RelFamily (A U : AczelV.{u}) (R : AczelV.{u} → AczelV.{u} → Prop) : Prop where
  total : ∀ x, x ∈v A → ∃ B, B ∈v U ∧ R x B
  saturated : ∀ x B C, B ≈v C → R x B → R x C
  coherent : ∀ x x' B C, x ∈v A → x' ∈v A → x ≈v x' → R x B → R x' C → B ≈v C

theorem collectFiber_familyExt {A U : AczelV.{u}} {R : AczelV.{u} → AczelV.{u} → Prop}
    (h : RelFamily A U R) : FamilyExt A (collectFiber U R) := by
  intro x x' hx hx' he
  obtain ⟨B, hB, hrB⟩ := h.total x hx
  obtain ⟨C, hC, hrC⟩ := h.total x' hx'
  have hb := collectFiber_equiv hB hrB (h.saturated x)
    (fun b c hb hc => h.coherent x x b c hx hx (equiv_refl _) hb hc)
  have hc := collectFiber_equiv hC hrC (h.saturated x')
    (fun b c hb hc => h.coherent x' x' b c hx' hx' (equiv_refl _) hb hc)
  exact equiv_trans hb (equiv_trans (h.coherent _ _ _ _ hx hx' he hrB hrC) (equiv_symm hc))

theorem collectFiber_mem_universe {A U x : AczelV.{u}}
    {R : AczelV.{u} → AczelV.{u} → Prop} (h : RelFamily A U R) (hx : x ∈v A) :
    collectFiber U R x ∈v U := by
  obtain ⟨B, hB, hrB⟩ := h.total x hx
  have hb := collectFiber_equiv hB hrB (h.saturated x)
    (fun b c hb hc => h.coherent x x b c hx hx (equiv_refl _) hb hc)
  exact (mem_congr_left hb).mpr hB

/-- Relational primitive recursion. Its outputs remain propositions about
values, so existence never extracts a Lean data value from an existential. -/
inductive NatRecRel (zero : AczelV.{u}) (step : Nat → AczelV.{u} → AczelV.{u} → Prop) :
    Nat → AczelV.{u} → Prop where
  | zero : y ≈v zero → NatRecRel zero step 0 y
  | succ : NatRecRel zero step n x → step n x y → NatRecRel zero step (n + 1) y

theorem natRecRel_zero_iff {zero y : AczelV.{u}} {step : Nat → AczelV.{u} → AczelV.{u} → Prop} :
    NatRecRel zero step 0 y ↔ y ≈v zero :=
  ⟨fun h => by cases h with | zero he => exact he, NatRecRel.zero⟩

theorem natRecRel_cases {zero y : AczelV.{u}} {step : Nat → AczelV.{u} → AczelV.{u} → Prop}
    {n : Nat} (h : NatRecRel zero step n y) :
    match n with
    | 0 => y ≈v zero
    | k + 1 => ∃ x, NatRecRel zero step k x ∧ step k x y := by
  cases h with
  | zero he => exact he
  | succ hx hs => exact ⟨_, hx, hs⟩

theorem natRecRel_succ_iff {zero y : AczelV.{u}} {step : Nat → AczelV.{u} → AczelV.{u} → Prop}
    {n : Nat} : NatRecRel zero step (n + 1) y ↔ ∃ x, NatRecRel zero step n x ∧ step n x y :=
  ⟨natRecRel_cases,
    fun ⟨_, hx, hs⟩ => NatRecRel.succ hx hs⟩

theorem natRecRel_exists {zero : AczelV.{u}} {step : Nat → AczelV.{u} → AczelV.{u} → Prop}
    (C : Nat → AczelV.{u}) (hz : zero ∈v C 0)
    (hs : ∀ n x, x ∈v C n → ∃ y, y ∈v C (n + 1) ∧ step n x y)
    (n : Nat) : ∃ y, y ∈v C n ∧ NatRecRel zero step n y := by
  induction n with
  | zero => exact ⟨zero, hz, .zero (equiv_refl _)⟩
  | succ n ih =>
    obtain ⟨x, hx, hr⟩ := ih
    obtain ⟨y, hy, hs⟩ := hs n x hx
    exact ⟨y, hy, .succ hr hs⟩

theorem natRecRel_unique {zero x y : AczelV.{u}} {step : Nat → AczelV.{u} → AczelV.{u} → Prop}
    (hs : ∀ n a b c d, a ≈v b → step n a c → step n b d → c ≈v d)
    {n : Nat} (hx : NatRecRel zero step n x) (hy : NatRecRel zero step n y) : x ≈v y := by
  induction hx generalizing y with
  | zero he => exact equiv_trans he (equiv_symm (natRecRel_zero_iff.mp hy))
  | succ hx hstep ih =>
    obtain ⟨z, hz, hsz⟩ := natRecRel_succ_iff.mp hy
    exact hs _ _ _ _ _ (ih hz) hstep hsz

/-- Totality of the semantic Nat recursor on every representative of natSet.
This is not yet the iota theorem for the object-language constant 12. -/
theorem nat_rec_sound {zero x : AczelV.{u}} {step : Nat → AczelV.{u} → AczelV.{u} → Prop}
    (C : AczelV.{u} → AczelV.{u}) (extC : FamilyExt natSet C)
    (hz : zero ∈v C empty)
    (hs : ∀ n y, y ∈v C (vonNeumann n) →
      ∃ z, z ∈v C (vonNeumann (n + 1)) ∧ step n y z)
    (hx : x ∈v natSet) : ∃ y, y ∈v C x ∧
      ∃ n, x ≈v vonNeumann n ∧ NatRecRel zero step n y := by
  obtain ⟨n, hn⟩ := mem_natSet_iff.mp hx
  obtain ⟨y, hy, hr⟩ := natRecRel_exists (fun n => C (vonNeumann n)) hz hs n
  exact ⟨y, (mem_congr_right (extC _ _ (vonNeumann_mem_natSet n) hx (equiv_symm hn))).mp hy,
    n, hn, hr⟩

end AczelV
end DaoliUCIC
