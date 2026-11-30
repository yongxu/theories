import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched

/-!
# Fit check: the same join for any proposition (scratch; expected to cost `propext`)
-/

namespace Becoming.FitCheck.KeptAnyProp

open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u

/-- Propositions as a scale: zero is `True`, adding is "both", and `a ≤ b` when `b` gives `a`. -/
def propScale : OrderedScale Prop where
  zero := True
  add := fun a b => a ∧ b
  le := fun a b => b → a
  le_refl := fun _ h => h
  le_trans := fun hab hbc h => hab (hbc h)
  zero_add := fun _ => propext ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  add_zero := fun _ => propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  add_le_add := fun hab hcd h => ⟨hab h.1, hcd h.2⟩

/-- A reflexive transitive relation is a distance at the scale of propositions. -/
def relDist {S : Type u} (R : S → S → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z) : QuasiDist propScale S where
  d := R
  refl := fun x => propext ⟨fun _ => trivial, fun _ => hrefl x⟩
  tri := fun x y z e => htrans x y z e.1 e.2

/-- Implication as the distance on propositions. -/
def truthDist : QuasiDist propScale Prop where
  d := fun a b => a → b
  refl := fun _ => propext ⟨fun _ => trivial, fun _ h => h⟩
  tri := fun _ _ _ e h => e.2 (e.1 h)

/-- Kept under `R` exactly when `P` does not expand distance, for any `P` and `R`. -/
theorem kept_iff_dpi {S : Type u} (R : S → S → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z) (P : S → Prop) :
    Closed R P ↔ IsScaleDPI (relDist R hrefl htrans) truthDist ⟨P⟩ :=
  ⟨fun h x y hr hx => h x hx y hr, fun h x hx y hr => h x y hr hx⟩

end Becoming.FitCheck.KeptAnyProp
