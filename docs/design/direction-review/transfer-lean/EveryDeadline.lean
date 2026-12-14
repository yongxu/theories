import ReleaseOrder

/-!
# Every integer in the general range is realized by reordering one batch
-/
set_option autoImplicit false
namespace EveryDeadline

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ArrivalOrder TestHorizon ShortScript SpareFlight WindowTime ReleaseWindow AssayMarks RemainingTests

variable {d h k : Nat} {p : Menu R} {a u : Round edge x y}

theorem timelyEnd (ne : x ≠ y) (m : Valid o life p) (closed : ¬ spare R o life)
    (le : k ≤ h) (pos : 0 < d) (j : Nat) :
    within R (2*d+h+4) (3*d+h+8) o life 3 (endState x d h k) j ↔ d+k+1 ≤ j := by
  have z := ReleaseOrder.regime ne le d
  have cutAt : cut x y 3 (endState x d h k).book = (d : Int) + 4 := by
    have b := z.need
    rw [free,(ReleaseOrder.stock x le d).1] at b
    omega
  have freeNow := ReleaseOrder.freeAt (d := d) x le
  rw [RemainingTests.exact m.hi m.lo m.both p.i.property p.l.property p.c.property z.pos z.lead,
    strategy]
  constructor
  · rintro ⟨i,_,done⟩
    by_cases past : d+k ≤ i
    · rcases done with ⟨_,_⟩|⟨_,_⟩ <;> omega
    have few := freeNow i (by omega)
    rcases done with ⟨_,e⟩|⟨_,e⟩
    · change easy x y 3 (endState x d h k).book _ at e
      rw [easy,cutAt,few] at e
      exact (e.elim z.wide (by intro t; omega)).elim
    · have b := e.resolve_left closed
      change low x y 3 (endState x d h k).book ≤ _ at b
      rw [low,if_neg (Int.ne_of_gt z.above),cutAt,few] at b
      omega
  · intro yes
    refine ⟨d+k,fun i lt => ?_,.inl ⟨by omega,.inr (.inl ?_)⟩⟩
    · have none : (read x y (endState x d h k).book).r = 0 := by
        simp [endState,ArrivalOrder.initial,Concern.Reaction.Window.amount ne]
      rw [freeNow _ (Nat.le_of_lt lt),none]
      omega
    · change _ = cut x y 3 (endState x d h k).book
      rw [freeNow _ (by omega),cutAt]
      omega

theorem tooSoon (ne : x ≠ y) (m : Valid o life p) (closed : ¬ spare R o life)
    (pos : 0 < d) (h : Nat) :
    ¬ EventualTest.eventually R (2*d+h+4) (3*d+h+8) o life 3
      (MovePause.insertOld (ArrivalOrder.initial x d h 0)) := by
  let z := ReleaseOrder.regime ne (Nat.zero_le h) d
  let s := MovePause.insertOld (ArrivalOrder.initial x d h 0)
  have cutAt : cut x y 3 s.book = (d : Int) + 4 := by
    have b := z.need
    rw [free,(ReleaseOrder.stock x (Nat.zero_le h) d).1] at b
    change cut x y 3 (endState x d h 0).book = _
    omega
  have n : (3 : Int) ≤ gap x y s.book := z.lead
  rw [EventualTest.uniform m.hi m.lo m.both p.i.property p.l.property p.c.property z.pos,
    RemainingTests.exact m.hi m.lo m.both p.i.property p.l.property p.c.property z.pos n,strategy]
  rintro ⟨i,_,done⟩
  have few : free (2*d+h+4) (3*d+h+8) (after s i).busy < d+4 :=
    ReleaseOrder.shortage x pos h i
  rcases done with ⟨_,e⟩|⟨_,e⟩
  · change easy x y 3 s.book (free (2*d+h+4) (3*d+h+8) (after s i).busy) at e
    rw [easy,cutAt] at e
    exact e.elim z.wide (by intro t; omega)
  · have b := e.resolve_left closed
    change low x y 3 s.book ≤ (free (2*d+h+4) (3*d+h+8) (after s i).busy : Int) at b
    have l : 0 < level x y 3 s.book := z.above
    rw [low,if_neg (Int.ne_of_gt l),cutAt] at b
    omega

#print axioms timelyEnd
#print axioms tooSoon

end EveryDeadline
