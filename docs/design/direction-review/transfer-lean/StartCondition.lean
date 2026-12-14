import ReleaseWindow
import EventualTest

/-!
# Exactly when enough sites can return at the earliest possible time
-/
set_option autoImplicit false
namespace StartCondition

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale TestHorizon ReleaseWindow RemainingTests SpareFlight

variable {d : Nat}

/-- Initially d sites short of the cut. At most one net site can
return per waiting round. If there are at most 2d old holds, the
same test also decides whether any longer wait could help. -/
theorem earliest (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (closed : ¬ spare R o life)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (wide : ¬ Narrow w (gap x y s.book)) (above : 0 < level x y w s.book)
    (ok : capped s.busy) (room : (read x y s.book).r < free N lag s.busy)
    (need : (free N lag s.busy : Int) + d = cut x y w s.book)
    (scope : j ≤ d+1 ∨ load lag s.busy ≤ 2*d) :
    within R N lag o life w s j ↔ fullEnd lag s.busy d ∧ d+1 ≤ j := by
  rw [RemainingTests.exact hi lo both a b c pos lead,strategy]
  constructor
  · rintro ⟨i,_,finishAt⟩
    have l : low x y w s.book = cut x y w s.book := by rw [low,if_neg (by omega)]
    change (1 ≤ j-i ∧ easy x y w s.book (free N lag (after s i).busy)) ∨
      (2 ≤ j-i ∧ (spare R o life ∨ low x y w s.book ≤ (free N lag (after s i).busy : Int)))
      at finishAt
    simp only [easy,wide,closed,l,false_or] at finishAt
    have gain : free N lag s.busy + d ≤ free N lag (after s i).busy := by omega
    have speed := required ok gain (by omega)
    exact ⟨speed.1,by omega⟩
  · rintro ⟨last,enough⟩
    have inc : ∀ i, i ≤ d → free N lag (after s i).busy = free N lag s.busy + i :=
      fun _ h => fast ok (by omega) last h
    refine ⟨d,fun i h => ?_,.inl ⟨by omega,.inr (.inl ?_)⟩⟩
    · rw [inc i (Nat.le_of_lt h)]
      omega
    · change (free N lag (after s d).busy : Int) = cut x y w s.book
      rw [inc d (Nat.le_refl _)]
      omega

theorem eventual (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (closed : ¬ spare R o life)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (wide : ¬ Narrow w (gap x y s.book)) (above : 0 < level x y w s.book)
    (ok : capped s.busy) (room : (read x y s.book).r < free N lag s.busy)
    (need : (free N lag s.busy : Int) + d = cut x y w s.book)
    (total : load lag s.busy ≤ 2*d) :
    EventualTest.eventually R N lag o life w s ↔ fullEnd lag s.busy d := by
  rw [EventualTest.uniform hi lo both a b c pos,
    earliest hi lo both a b c closed pos lead wide above ok room need (.inr total)]
  exact ⟨And.left,fun z => ⟨z,by have := z.1; omega⟩⟩

#print axioms earliest
#print axioms eventual

end StartCondition
