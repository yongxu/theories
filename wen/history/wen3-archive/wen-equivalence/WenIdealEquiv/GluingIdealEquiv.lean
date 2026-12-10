import Becoming.Kernel.Enriched
import WenIdealExport.GluingIdealExport

set_option autoImplicit false

namespace WenIdealEquivalence.Gluing

open DaoliKernelExport

universe u v

-- ============================================================================
-- Core Init-only structural bridges (0-axiom, zero extensionality)
-- ============================================================================

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => DFalse.rec (fun _ => False) h, fun h => False.elim h⟩

theorem dor_iff_or {P Q : Prop} : DOr P Q ↔ P ∨ Q :=
  ⟨fun h => @DOr.rec P Q (fun _ => P ∨ Q) Or.inl Or.inr h,
   fun h => match h with | Or.inl p => DOr.inl p | Or.inr q => DOr.inr q⟩

-- ============================================================================
-- Witness & Bidirectional Equivalence Theorems (WenIdeal ↔ Becoming Prop specs)
-- ============================================================================

theorem total_refutes_crossed_relations_wen_witness {D : Type u} {C : Type v}
    (ok : C → D → Prop) (le : D → D → Prop)
    (ht : TotalPreorder.{u} D le) (c1 c2 : C) (x y : D)
    (hs1 : SafeOrder.{u} D (ok c1) le) (hs2 : SafeOrder.{u} D (ok c2) le)
    (h1x : ok c1 x) (h1y : ok c1 y → DFalse)
    (h2y : ok c2 y) (h2x : ok c2 x → DFalse) : DFalse :=
  DaoliKernelExport.total_refutes_crossed_relations.{u, v} D C ok le ht c1 c2 x y hs1 hs2 h1x h1y h2y h2x

theorem total_refutes_crossed_relations_becoming_witness {D : Type u} {C : Type v}
    (ok : C → D → Prop) (le : D → D → Prop)
    (ht : ∀ a b : D, le a b ∨ le b a) (c1 c2 : C) (x y : D)
    (hs1 : ∀ a b : D, ok c1 b → le a b → ok c1 a)
    (hs2 : ∀ a b : D, ok c2 b → le a b → ok c2 a)
    (h1x : ok c1 x) (h1y : ¬ ok c1 y)
    (h2y : ok c2 y) (h2x : ¬ ok c2 x) : False :=
  match ht x y with
  | Or.inl h => h2x (hs2 x y h2y h)
  | Or.inr h => h1y (hs1 y x h1x h)

theorem total_refutes_crossed_relations_equiv {D : Type u} {C : Type v}
    (ok : C → D → Prop) (le : D → D → Prop) (c1 c2 : C) (x y : D) :
    (TotalPreorder.{u} D le → SafeOrder.{u} D (ok c1) le → SafeOrder.{u} D (ok c2) le →
      ok c1 x → (ok c1 y → DFalse) → ok c2 y → (ok c2 x → DFalse) → DFalse) ↔
    ((∀ a b : D, le a b ∨ le b a) →
      (∀ a b : D, ok c1 b → le a b → ok c1 a) →
      (∀ a b : D, ok c2 b → le a b → ok c2 a) →
      ok c1 x → ¬ ok c1 y → ok c2 y → ¬ ok c2 x → False) := by
  constructor
  · intro hw ht hs1 hs2 h1x h1y h2y h2x
    have ht' : TotalPreorder.{u} D le := fun a b => dor_iff_or.mpr (ht a b)
    exact dfalse_iff_false.mp (hw ht' hs1 hs2 h1x (fun h => False.elim (h1y h)) h2y (fun h => False.elim (h2x h)))
  · intro hb ht hs1 hs2 h1x h1y h2y h2x
    have ht' : ∀ a b : D, le a b ∨ le b a := fun a b => dor_iff_or.mp (ht a b)
    exact dfalse_iff_false.mpr (hb ht' hs1 hs2 h1x (fun h => dfalse_iff_false.mp (h1y h)) h2y (fun h => dfalse_iff_false.mp (h2x h)))

theorem total_safe_nested_forward_wen_witness {D : Type u} {C : Type v}
    (ok : C → D → Prop) (le : D → D → Prop)
    (ht : TotalPreorder.{u} D le)
    (hs : ∀ c : C, SafeOrder.{u} D (ok c) le) :
    NestedProfiles.{u, v} D C ok :=
  DaoliKernelExport.total_safe_nested_forward.{u, v} D C ok le ht hs

theorem total_safe_nested_forward_becoming_witness {D : Type u} {C : Type v}
    (ok : C → D → Prop) (le : D → D → Prop)
    (ht : ∀ a b : D, le a b ∨ le b a)
    (hs : ∀ (c : C) (a b : D), ok c b → le a b → ok c a) :
    ∀ x y : D, (∀ c : C, ok c y → ok c x) ∨ (∀ c : C, ok c x → ok c y) :=
  fun x y => match ht x y with
    | Or.inl h => Or.inl (fun c hy => hs c x y hy h)
    | Or.inr h => Or.inr (fun c hx => hs c y x hx h)

theorem total_safe_nested_forward_equiv {D : Type u} {C : Type v}
    (ok : C → D → Prop) (le : D → D → Prop) :
    (TotalPreorder.{u} D le → (∀ c : C, SafeOrder.{u} D (ok c) le) → NestedProfiles.{u, v} D C ok) ↔
    ((∀ a b : D, le a b ∨ le b a) →
      (∀ (c : C) (a b : D), ok c b → le a b → ok c a) →
      ∀ x y : D, (∀ c : C, ok c y → ok c x) ∨ (∀ c : C, ok c x → ok c y)) := by
  constructor
  · intro hw ht hs x y
    exact dor_iff_or.mp (hw (fun a b => dor_iff_or.mpr (ht a b)) hs x y)
  · intro hb ht hs x y
    exact dor_iff_or.mpr (hb (fun a b => dor_iff_or.mp (ht a b)) hs x y)

theorem upwardClosed_antitone_collapse_wen_witness {D : Type u}
    (le : D → D → Prop) (U : D → Prop)
    (hu : UpwardClosed.{u} D U le) (x y : D) (hx : U x) (hle : le x y) : U y :=
  DaoliKernelExport.upwardClosed_antitone_collapse.{u} D le U hu x y hx hle

theorem upwardClosed_antitone_collapse_becoming_witness {D : Type u}
    (le : D → D → Prop) (U : D → Prop)
    (hu : ∀ a b : D, U a → le a b → U b) (x y : D) (hx : U x) (hle : le x y) : U y :=
  hu x y hx hle

theorem upwardClosed_antitone_collapse_equiv {D : Type u}
    (le : D → D → Prop) (U : D → Prop) (x y : D) :
    (UpwardClosed.{u} D U le → U x → le x y → U y) ↔
    ((∀ a b : D, U a → le a b → U b) → U x → le x y → U y) :=
  Iff.rfl

#print axioms total_refutes_crossed_relations_wen_witness
#print axioms total_refutes_crossed_relations_equiv
#print axioms total_safe_nested_forward_wen_witness
#print axioms total_safe_nested_forward_equiv
#print axioms upwardClosed_antitone_collapse_wen_witness
#print axioms upwardClosed_antitone_collapse_equiv
#print axioms Gluing_ideal_all

end WenIdealEquivalence.Gluing
