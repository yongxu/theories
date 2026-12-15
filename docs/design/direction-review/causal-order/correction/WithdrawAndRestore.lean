import PairedActions
import EvidenceOrder
import HeightAndMessages

/-!
# WithdrawAndRestore: Withdrawing and Restoring Pending Permission

When two mutually exclusive candidate actions `a` and `b` remain uncommitted across an unordered
evidence pair `(q, s)`, a correct rule tracking `disputed H q s` (`q` seen without `s`) must
revise its pending authorization before either commitment is taken:
- `Turn` witnesses the diamond `x →(q) y →(s) z` and `x →(s) v →(q) z` from a reachable pre-choice
  state `x` where all four evidence steps are admitted: along `q` then `s`, permission for `a` is
  granted, withdrawn in favor of `b`, and restored once `s` arrives, whereas along `s` then `q`
  permission for `a` is never withdrawn.
- `Follows.turn` shows that every correct controller produces such a `Turn`.
- `Turn.needs` extracts the four `Fresh` visibility obligations required for the withdrawal and
  restoration flips under local anonymous feedback.
- `Turn.distinct` proves that `q` and `s` must carry distinct anonymous feed views (`I.view q ≠ I.view s`).
- `merged_impossible` concludes that under `allEarlier H`, equal causal height (`height H q = height H s`)
  rules out any local-feedback controller for `disputed H q s`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Evidence condition holding when `q` has occurred and `s` has not yet occurred. -/
def disputed (H : Presentation D E) (q s : E) (x : S) : Prop := H.seen x q ∧ ¬H.seen x s

/-- Witness that pending permission for uncommitted mutually exclusive actions `a` and `b` is
granted, withdrawn, and restored along `q` then `s`, while remaining unchanged along `s` then `q`. -/
structure Turn (H : Presentation D E) (gate : S → E → Prop) (a b q s : E) (x y v z : S) : Prop where
  forward : Interval H a b q s x y z
  backward : Interval H a b s q x v z
  initial : (gated H gate).Reach D.root x
  path : gate x q ∧ gate y s ∧ gate x s ∧ gate v q
  original : gate x a ∧ ¬gate x b
  changed : ¬gate y a ∧ gate y b
  restored : gate z a ∧ ¬gate z b
  other : gate v a ∧ ¬gate v b

variable {H : Presentation D E} {a b q s : E} {I : Feed H}
  {C : E → E → Prop} {gate : S → E → Prop} {x y v z : S}

/-- Every controller following `disputed H q s` on an `OpenPair` realizes a full `Turn`:
authorizing `a`, withdrawing that pending permission for `b`, and restoring it after `s`,
while never withdrawing permission for `a` when `s` precedes `q`. -/
theorem Follows.turn (run : Follows I C a b (disputed H q s) gate)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s) :
    ∃ x y v z, Turn H gate a b q s x y v z := by
  rcases o.intervals with ⟨x, y, v, z, hfwd, hbwd⟩
  have hox : Offer H (EitherAct a b) x a := ⟨Or.inl rfl, hfwd.start.1⟩
  have hoz : Offer H (EitherAct a b) z a := ⟨Or.inl rfl, hfwd.finish.1⟩
  have hnq : ¬EitherAct a b q := Offer.empty ex hoz q hbwd.second.2.2
  have hns : ¬EitherAct a b s := Offer.empty ex hoz s hfwd.second.2.2
  have hnx : ¬disputed H q s x := fun h => hfwd.first.2.1 h.1
  have hy : disputed H q s y := ⟨hfwd.first.2.2, hfwd.second.2.1⟩
  have hnz : ¬disputed H q s z := fun h => h.2 hfwd.second.2.2
  have hnv : ¬disputed H q s v := fun h => h.2 hbwd.first.2.2
  exact ⟨x, y, v, z,
    { forward := hfwd
      backward := hbwd
      initial := Offer.reachable ex hox run.free
      path := ⟨run.free x q hnq, run.free y s hns, run.free x s hns, run.free v q hnq⟩
      original := ⟨(run.first ex ne hfwd.start.1).mpr hnx,
        fun h => hnx ((run.second ex ne hfwd.start.2).mp h)⟩
      changed := ⟨fun h => (run.first ex ne hfwd.middle.1).mp h hy,
        (run.second ex ne hfwd.middle.2).mpr hy⟩
      restored := ⟨(run.first ex ne hfwd.finish.1).mpr hnz,
        fun h => hnz ((run.second ex ne hfwd.finish.2).mp h)⟩
      other := ⟨(run.first ex ne hbwd.middle.1).mpr hnv,
        fun h => hnv ((run.second ex ne hbwd.middle.2).mp h)⟩ }⟩

/-- Under local anonymous feedback, a `Turn` requires `q` to be `Fresh` for `a` and `b` at `x`
and `s` to be `Fresh` for `a` and `b` at `y`. -/
theorem Turn.needs (turn : Turn H gate a b q s x y v z)
    {free : E → Prop} (hb : Feedback I C free gate) :
    Fresh I C x a q ∧ Fresh I C x b q ∧ Fresh I C y a s ∧ Fresh I C y b s :=
  ⟨switch_requires hb turn.forward.first fun h => turn.changed.1 (h.mp turn.original.1),
   switch_requires hb turn.forward.first fun h => turn.original.2 (h.mpr turn.changed.2),
   switch_requires hb turn.forward.second fun h => turn.changed.1 (h.mpr turn.restored.1),
   switch_requires hb turn.forward.second fun h => turn.restored.2 (h.mp turn.changed.2)⟩

/-- Any local anonymous feedback controller realizing a `Turn` must assign distinct canonical views
to `q` and `s`. -/
theorem Turn.distinct (turn : Turn H gate a b q s x y v z)
    {free : E → Prop} (hb : Feedback I C free gate) : I.view q ≠ I.view s := by
  intro heq
  rcases turn.needs hb with ⟨hqa, _, hsa, _⟩
  exact hsa.2 ⟨q, hqa.1, turn.forward.first.2.2, heq⟩

/-- Under `allEarlier H`, if `q` and `s` have the same causal height then no local-feedback
controller can follow `disputed H q s` across an `OpenPair`. -/
theorem merged_impossible (eq : height H q = height H s)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (C : E → E → Prop) : ¬∃ gate, Follows (allEarlier H) C a b (disputed H q s) gate := by
  rintro ⟨gate, run⟩
  rcases run.turn ex ne o with ⟨_, _, _, _, turn⟩
  exact turn.distinct run.1 ((allEarlier_view_iff H q s).mpr eq)

end Intrinsic.Repair
