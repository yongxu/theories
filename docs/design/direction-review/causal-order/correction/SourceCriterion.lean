import LiveSources
import AlignReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S}

/-- Existence of a repeat-tolerant routed live executor selecting between the two given sources
`supply false` and `supply true` to realize `goal` on all physically available events. Existence
only; no computability or creation of new sources is claimed. -/
def Selectable (H : Presentation D E) (goal : S → E → Prop) (supply : Bool → S → E → Prop)
    (route : E → Option M) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (init : V) (useSource : V → Bool),
    Executes H goal supply route step init useSource

open Classical in
/-- Exact pairwise criterion for two-source selectability: a routed live executor exists iff every
pair of states (including `x = y`) sharing a first-receipt list admits a common matching source.
No source is presupposed to work; the pairwise condition suffices specifically because there are
exactly two sources (`Bool`), so any fiber where `false` fails at some state must be served
uniformly by `true`. -/
theorem selectable_iff {H : Presentation D E} {goal : S → E → Prop}
    {supply : Bool → S → E → Prop} {route : E → Option M} :
    Selectable H goal supply route ↔
      ∀ x y ls, Firsts H goal route x ls → Firsts H goal route y ls →
        ∃ b, Matches H goal supply x b ∧ Matches H goal supply y b := by
  constructor
  · rintro ⟨V, step, init, useSource, hexec⟩ x y ls hx hy
    rcases executes_iff.mp hexec with ⟨fits, _, ho, hrep, hmatch⟩
    rcases Firsts.align hx hy ho hrep with ⟨v, hxv, hyv⟩
    exact ⟨useSource v, hmatch x v hxv, hmatch y v hyv⟩
  · intro hpair
    rcases learned H goal route with ⟨ho, hrep⟩
    let useSource : List M → Bool := fun ls =>
      if ∃ y, Firsts H goal route y ls ∧ ¬Matches H goal supply y false then true else false
    refine ⟨List M, learn, [], useSource, ?_⟩
    refine executes_iff.mpr ⟨Firsts H goal route, Firsts.start, ho, hrep, ?_⟩
    intro x ls hxls
    by_cases hex : ∃ y, Firsts H goal route y ls ∧ ¬Matches H goal supply y false
    · have hu : useSource ls = true := if_pos hex
      rw [hu]
      rcases hex with ⟨y, hyls, hnotfalse⟩
      rcases hpair x y ls hxls hyls with ⟨b, hxb, hyb⟩
      cases b with
      | false => exact False.elim (hnotfalse hyb)
      | true => exact hxb
    · have hu : useSource ls = false := if_neg hex
      rw [hu]
      by_cases hxf : Matches H goal supply x false
      · exact hxf
      · exact False.elim (hex ⟨x, hxls, hxf⟩)

/-- Under `Executes`, any gated step between states with disjoint matching sources must route to a
fresh message not previously seen at `x`; otherwise `Firsts.quiet` would place both states in the
same first-receipt fiber. -/
theorem Executes.fresh {B : Type} {V : Type u} {H : Presentation D E} {goal : S → E → Prop}
    {supply : B → S → E → Prop} {route : E → Option M} {step : M → V → V}
    {init : V} {useSource : V → B}
    (ok : Executes H goal supply route step init useSource) {x : S} {d : E} {y : S}
    (hx : (gated H goal).Reach D.root x) (a : AddsOne H d x y) (g : goal x d)
    (disjoint : ∀ b, Matches H goal supply x b → ¬Matches H goal supply y b) :
    ∃ m, route d = some m ∧ ∀ e, H.seen x e → route e ≠ some m := by
  rcases (learned H goal route).1.at_reach hx with ⟨ls, hxls⟩
  rcases executes_iff.mp ok with ⟨fits, _, ho, hrep, hmatch⟩
  have hpair : ∀ x y ls, Firsts H goal route x ls → Firsts H goal route y ls →
      ∃ b, Matches H goal supply x b ∧ Matches H goal supply y b := by
    intro x' y' ls' hx' hy'
    rcases Firsts.align hx' hy' ho hrep with ⟨v, hxv, hyv⟩
    exact ⟨useSource v, hmatch x' v hxv, hmatch y' v hyv⟩
  cases hrd : route d with
  | none =>
    have hold : Old ls (route d) := by
      intro m hm
      rw [hrd] at hm
      cases hm
    have hyls : Firsts H goal route y ls := Firsts.quiet hxls a g hold
    rcases hpair x y ls hxls hyls with ⟨b, hxb, hyb⟩
    exact False.elim (disjoint b hxb hyb)
  | some m =>
    refine ⟨m, rfl, ?_⟩
    intro e hxe hre
    have hm : m ∈ ls := (hxls.mem m).mpr ⟨e, hxe, hre⟩
    have hold : Old ls (route d) := by
      intro m' hm'
      rw [hrd] at hm'
      cases hm'
      exact hm
    have hyls : Firsts H goal route y ls := Firsts.quiet hxls a g hold
    rcases hpair x y ls hxls hyls with ⟨b, hxb, hyb⟩
    exact disjoint b hxb hyb

/-- Under `Selectable`, any gated step between states with disjoint matching sources must route to
a fresh message not previously seen at `x`; corollary of `Executes.fresh`. -/
theorem Selectable.change {H : Presentation D E} {goal : S → E → Prop}
    {supply : Bool → S → E → Prop} {route : E → Option M}
    (sel : Selectable H goal supply route) {x : S} {d : E} {y : S}
    (hx : (gated H goal).Reach D.root x) (a : AddsOne H d x y) (g : goal x d)
    (disjoint : ∀ b, Matches H goal supply x b → ¬Matches H goal supply y b) :
    ∃ m, route d = some m ∧ ∀ e, H.seen x e → route e ≠ some m := by
  rcases sel with ⟨_, _, _, _, ok⟩
  exact ok.fresh hx a g disjoint

/-- Along any live execution of `driven`, a goal-allowed step across disjoint matching sources is
permitted by the old source and forces every actual executor to switch to a different source
after updating memory. This concerns selection among given sources, without creating one. -/
theorem Executes.changed {B : Type} {V : Type u} {H : Presentation D E} {goal : S → E → Prop}
    {supply : B → S → E → Prop} {route : E → Option M} {step : M → V → V}
    {init : V} {useSource : V → B}
    (ok : Executes H goal supply route step init useSource) {x : S} {v : V} {d : E} {y : S}
    (hx : (driven H supply route step init useSource).Reach (D.root, init) (x, v))
    (a : AddsOne H d x y) (g : goal x d)
    (disjoint : ∀ b, Matches H goal supply x b → ¬Matches H goal supply y b) :
    useSource v ≠ useSource (pushAt route step d v) := by
  have hmx : Matches H goal supply x (useSource v) := ok (x, v) hx
  have hsup : supply (useSource v) x d := (hmx d ⟨y, a⟩).mpr g
  have hy : (driven H supply route step init useSource).Reach (D.root, init)
      (y, pushAt route step d v) :=
    Reach.tail hx (Or.inl ⟨d, a, hsup, rfl⟩)
  have hmy : Matches H goal supply y (useSource (pushAt route step d v)) := ok _ hy
  intro heq
  rw [← heq] at hmy
  exact disjoint (useSource v) hmx hmy

end Intrinsic.Repair.Receipt
