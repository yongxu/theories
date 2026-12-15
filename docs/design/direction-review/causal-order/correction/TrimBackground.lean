import FinitePart
import OutputBus
import PreserveInputs
import SignalEquations

/-!
# TrimBackground: Restricting a Causal Background to the Past of Its Three Anchors

Restricts any finite causal background `B : Background T` to the downward-closed subtype
`Kept B` consisting of `B.p`, `B.d`, `B.u` and their strict causal predecessors:
- `CorePart B` and `core_closed` define this downward-closed core.
- `Background.trimmed` constructs the induced `Background (Kept B)`.
- `Background.trim_anchored` proves that `B.trimmed` is `Anchored`.
- `Background.trim_preserves` uses `PastMap.same` and `Background.wires` to show that trimming `B`
  and then growing it via `B.trimmed.grow` preserves the causal-input signals at all four added
  endpoints (`first`, `second`, `report`, `review`), without claiming equivalence of other global
  effects.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.Formation Intrinsic.System EndPoint

universe u

variable {T M : Type u}

/-- The three anchor events `p`, `d`, `u` together with all of their strict causal predecessors. -/
def CorePart (B : Background T) (i : T) : Prop :=
  i = B.p ∨ i = B.d ∨ i = B.u ∨ B.net.prec i B.p ∨ B.net.prec i B.d ∨ B.net.prec i B.u

/-- Background events retained after trimming to the causal past of `p`, `d`, and `u`. -/
abbrev Kept (B : Background T) := { i // CorePart B i }

/-- `CorePart B` is downward-closed in `B.net`. -/
theorem core_closed (B : Background T) : Down B.net (CorePart B) := by
  intro _ _ hab hb
  rcases hb with rfl | rfl | rfl | hbp | hbd | hbu
  · exact Or.inr (Or.inr (Or.inr (Or.inl hab)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hab))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hab))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (B.net.precTrans hab hbp))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (B.net.precTrans hab hbd)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (B.net.precTrans hab hbu)))))

/-- Restriction of a background `B` to `Kept B`. -/
def Background.trimmed (B : Background T) : Background (Kept B) where
  net :=
    { prec := fun a b => B.net.prec a.val b.val
      precIrrefl := fun a => B.net.precIrrefl a.val
      precTrans := by
        intro _ _ _ hab hbc
        exact B.net.precTrans hab hbc }
  finite := covered_subtype (B.finite.subset (fun _ _ => True.intro)) (⟨B.p, Or.inl rfl⟩ : Kept B)
  p := ⟨B.p, Or.inl rfl⟩
  d := ⟨B.d, Or.inr (Or.inl rfl)⟩
  u := ⟨B.u, Or.inr (Or.inr (Or.inl rfl))⟩
  maxP := fun v => B.maxP v.val
  maxD := fun v => B.maxD v.val
  maxU := fun v => B.maxU v.val
  source := fun v => B.source v.val
  hasD :=
    let ⟨v, hv⟩ := B.hasD
    ⟨⟨v, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))⟩, hv⟩
  shortD := fun v w hvw => B.shortD v.val w.val hvw
  hasU :=
    let ⟨v, w, hvw, hwu⟩ := B.hasU
    ⟨⟨v, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (B.net.precTrans hvw hwu)))))⟩,
     ⟨w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hwu))))⟩, hvw, hwu⟩

/-- The trimmed background is anchored: its only maximal elements are `p`, `d`, and `u`. -/
theorem Background.trim_anchored (B : Background T) : Anchored B.trimmed := by
  intro i hmax
  rcases i with ⟨_, hx⟩
  rcases hx with rfl | rfl | rfl | hxp | hxd | hxu
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact False.elim (hmax B.trimmed.p hxp)
  · exact False.elim (hmax B.trimmed.d hxd)
  · exact False.elim (hmax B.trimmed.u hxu)

/-- Trimming `B` to `Kept B` and adjoining `repair` and `nextTask` via `grow` preserves the
causal-input signal at every added endpoint `t : EndPoint`. -/
theorem Background.trim_preserves (B : Background T) {up : (M → Prop) → M}
    {v : Node T → M} {w : Node (Plus (Kept B)) → M}
    (hv : Signals (immediate B.model) up v)
    (hw : Signals (immediate B.trimmed.grow.model) up w) (t : EndPoint) :
    v (.inr t) = w (.inr t) := by
  have ha : PastMap B.trimmed.net.prec B.model (fun i : Kept B => Sum.inl i.val) :=
    { reflects := fun _ _ => Iff.rfl
      full := by
        intro j e he
        cases e with
        | inl x =>
          have hx : CorePart B x := by
            apply core_closed B
            · exact he
            · exact j.property
          exact ⟨⟨x, hx⟩, rfl⟩
        | inr _ => exact False.elim he }
  have hb : PastMap B.trimmed.net.prec B.trimmed.grow.model
      (fun i : Kept B => Sum.inl (Sum.inl i)) :=
    { reflects := fun _ _ => Iff.rfl
      full := by
        intro _ e he
        cases e with
        | inl x =>
          cases x with
          | inl i => exact ⟨i, rfl⟩
          | inr a => cases a <;> exact False.elim he
        | inr _ => exact False.elim he }
  have hu : v (.inl B.u) = w (.inl B.trimmed.grow.u) :=
    ha.same hb hv hw B.trimmed.u
  rcases B.wires hv with ⟨hv1, hv2, hv3, hv4⟩
  rcases B.trimmed.grow.wires hw with ⟨hw1, hw2, hw3, hw4⟩
  cases t with
  | first => exact hv1.trans hw1.symm
  | second => exact hv2.trans hw2.symm
  | report => rw [hv3, hw3, hu]
  | review => rw [hv4, hw4, hu]

end Intrinsic.Repair.Expansion
