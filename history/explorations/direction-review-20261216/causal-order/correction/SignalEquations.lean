import ExpansionSignals

/-!
# SignalEquations: Recursive Message Equations over Immediate-Cover Causal Graphs

Establishes general equations for any uniform anonymous signal assignment `v` satisfying
`Signals (immediate H) up v` without assuming uniform out-degree or exposing event names to `up`:
- `bottom`, `nextMsg`, `pair`, and `triple` express the values produced by `up` on empty,
  singleton, two-element, and three-element incoming message sets built from `bottom up` and
  `nextMsg up`.
- `at_zero` and `at_one` determine `v e` at causal heights `0` and `1` in any presentation `H`.
- `Background.wires` computes the four endpoint signals `first`, `second`, `report`, and `review`
  in any expanded history `B.model` directly from `up` and `w (.inl B.u)`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

/-- Signal value produced by `up` on the empty incoming message set. -/
def bottom {M : Type u} (up : (M → Prop) → M) : M :=
  up (fun _ => False)

/-- Signal value produced by `up` on the singleton message set `{bottom up}`. -/
def nextMsg {M : Type u} (up : (M → Prop) → M) : M :=
  up (fun z => bottom up = z)

/-- Signal value produced by `up` on `{bottom up, m}`. -/
def pair {M : Type u} (up : (M → Prop) → M) (m : M) : M :=
  up (fun z => bottom up = z ∨ m = z)

/-- Signal value produced by `up` on `{bottom up, nextMsg up, m}`. -/
def triple {M : Type u} (up : (M → Prop) → M) (m : M) : M :=
  up (fun z => bottom up = z ∨ nextMsg up = z ∨ m = z)

/-- Every event of causal height `0` receives the empty inbox and therefore emits `bottom up`. -/
theorem at_zero {S E M : Type u} {D : System S} {H : Presentation D E}
    {up : (M → Prop) → M} {v : E → M}
    (hv : Signals (immediate H) up v) {e : E} (h : height H e = 0) :
    v e = bottom up := by
  rw [hv e]
  unfold bottom
  apply congrArg up
  funext z
  apply propext
  constructor
  · rintro ⟨d, hde, _⟩
    have hlt : height H d < height H e := height_lt ((immediate H).earlier hde)
    rw [h] at hlt
    exact Nat.not_lt_zero (height H d) hlt
  · intro hf
    exact False.elim hf

/-- Every event of causal height `1` receives exactly `{bottom up}` and therefore emits `nextMsg up`. -/
theorem at_one {S E M : Type u} {D : System S} {H : Presentation D E}
    {up : (M → Prop) → M} {v : E → M}
    (hv : Signals (immediate H) up v) {e : E} (h : height H e = 1) :
    v e = nextMsg up := by
  rw [hv e]
  unfold nextMsg
  apply congrArg up
  funext z
  apply propext
  constructor
  · rintro ⟨d, hde, rfl⟩
    have hlt : height H d < height H e := height_lt ((immediate H).earlier hde)
    rw [h] at hlt
    have hd0 : height H d = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.zero_le _)
    exact (at_zero hv hd0).symm
  · intro hz
    rcases height_cases H e with h0 | ⟨d, hde, hhd⟩
    · rw [h] at h0
      cases h0
    · have hd0 : height H d = 0 := Nat.succ.inj (hhd.trans h)
      have himm : (immediate H).input d e := ⟨hde, height_cover hde hhd⟩
      exact ⟨d, himm, (at_zero hv hd0).trans hz⟩

private theorem inbox_endpoint {T M : Type u} (B : Background T)
    {up : (M → Prop) → M} {w : Node T → M}
    (hw : Signals (immediate B.model) up w) (t : EndPoint) (z : M) :
    inbox (immediate B.model) w (.inr t) z ↔
      bottom up = z ∨
        ((t = second ∨ t = report) ∧ nextMsg up = z) ∨
        ((t = report ∨ t = review) ∧ w (.inl B.u) = z) := by
  rcases B.levels with ⟨hp, hd, _⟩
  have hwp : w (.inl B.p) = bottom up := at_zero hw hp
  have hwd : w (.inl B.d) = nextMsg up := at_one hw hd
  constructor
  · rintro ⟨a, hat, rfl⟩
    cases a with
    | inr s => exact False.elim (B.no_output s (.inr t) hat)
    | inl i =>
      rcases (B.parent_iff i t).mp hat with rfl | ⟨ht, rfl⟩ | ⟨ht, rfl⟩
      · exact Or.inl hwp.symm
      · exact Or.inr (Or.inl ⟨ht, hwd.symm⟩)
      · exact Or.inr (Or.inr ⟨ht, rfl⟩)
  · rintro (hz | ⟨ht, hz⟩ | ⟨ht, hz⟩)
    · exact ⟨.inl B.p, (B.parent_iff B.p t).mpr (Or.inl rfl), hwp.trans hz⟩
    · exact ⟨.inl B.d, (B.parent_iff B.d t).mpr (Or.inr (Or.inl ⟨ht, rfl⟩)), hwd.trans hz⟩
    · exact ⟨.inl B.u, (B.parent_iff B.u t).mpr (Or.inr (Or.inr ⟨ht, rfl⟩)), hz⟩

/-- Exact signal equations for the four added endpoints in any expanded history `B.model`. -/
theorem Background.wires {T M : Type u} (B : Background T)
    {up : (M → Prop) → M} {w : Node T → M}
    (hw : Signals (immediate B.model) up w) :
    w (.inr first) = nextMsg up ∧
    w (.inr second) = pair up (nextMsg up) ∧
    w (.inr report) = triple up (w (.inl B.u)) ∧
    w (.inr review) = pair up (w (.inl B.u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw (.inr first)]
    unfold nextMsg
    apply congrArg up
    funext z
    apply propext
    rw [inbox_endpoint B hw first z]
    simp
  · rw [hw (.inr second)]
    unfold pair
    apply congrArg up
    funext z
    apply propext
    rw [inbox_endpoint B hw second z]
    simp
  · rw [hw (.inr report)]
    unfold triple
    apply congrArg up
    funext z
    apply propext
    rw [inbox_endpoint B hw report z]
    simp
  · rw [hw (.inr review)]
    unfold pair
    apply congrArg up
    funext z
    apply propext
    rw [inbox_endpoint B hw review z]
    simp

end Intrinsic.Repair.Expansion
