import MarkDecision

/-!
# A query with no timely contact can supply a first sign without consuming the book
-/
set_option autoImplicit false
namespace SpareFlight

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayMarks AssayScale MarkDecision

def spare (R : Round edge x y → Prop) (o : S) (life : Nat) :=
  ∃ q, R q ∧ ¬ touch o life q

omit [DecidableEq S] in
theorem freeChoice (hi : FirstOnly o life r) (lo : SecondOnly o life t) :
    spare (fun _ : Round edge x y => True) o life := by
  refine ⟨⟨t.first,r.second⟩,trivial,?_⟩
  rintro (a|b)
  · exact lo.2 a.1
  · exact hi.2 b.1

def more (a b : MovingAssay.Query R) (ans : Reply S) :=
  if ans.1 = .lt then b else a

theorem useSpare (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (a : R r) (b : R t) (ok : spare R o life)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book) :
    within R N lag o life w s (j+2) := by
  obtain ⟨q,m,no⟩ := ok
  let u : MovingAssay.Query R := ⟨⟨r,a⟩,.invert⟩
  let v : MovingAssay.Query R := ⟨⟨t,b⟩,.invert⟩
  refine ⟨.ask ⟨⟨q,m⟩,.invert⟩ (fun e => MovingAssay.one (more u v e)),?_⟩
  intro f g e
  let z := shot N lag o life w s f q .invert
  have keep : z.2.book = s.book :=
    (noWrite N lag o life w s q (pulses f o w s.book q .invert)).mpr
      ⟨fun p => (no (.inl p)).elim,fun p => (no (.inr p)).elim⟩
  have second := readBack (first (tail e))
  change Same (wire f quiet z.2.book (supply w o (more u v z).1.val) (more u v z).2)
    (wire g quiet z.2.book (supply w o (more u v z).1.val) (more u v z).2) at second
  rw [keep] at second
  have early := readBack (first e)
  change Same (wire f quiet s.book (supply w o q) .invert)
    (wire g quiet s.book (supply w o q) .invert) at early
  simp only [sameIff,score,Signs] at early
  have bound := live_bound w o q
  have left : z.1 = .lt ↔ 2 * amt f s.book - gap x y s.book - diff (supply w o q) < 0 := by
    rw [← (signs _).2.1,beq_iff_eq]
    unfold z
    rw [MovingAssay.polarity]
    rfl
  rw [AgreesOn,(sides hi lo lead pos f).1,(sides hi lo lead pos g).1,
    (sides hi lo lead pos f).2,(sides hi lo lead pos g).2]
  by_cases l : z.1 = .lt
  · rw [more,if_pos l] at second
    have k := left.mp l
    exact ⟨by simp only [amt,level,gap] at k ⊢; omega,compareLo lo second⟩
  · rw [more,if_neg l] at second
    have k := mt left.mpr l
    exact ⟨compareHi hi second,by simp only [amt,level,gap] at k ⊢; omega⟩

theorem two (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (a : R r) (b : R t) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (ability : spare R o life ∨ low x y w s.book ≤ (free N lag s.busy : Int)) :
    within R N lag o life w s (j+2) := by
  rcases ability with yes|room
  · exact useSpare hi lo a b yes pos lead
  by_cases z : level x y w s.book = 0
  · exact justEnough hi lo a b pos lead z (by simp only [low,z,if_true,cut] at room; omega)
  · exact roomEnough hi lo a b pos lead (by simpa only [low,z,if_false] using room)

def easy (x y : S) (w : Nat) (h : Memory S) (sites : Nat) :=
  Narrow w (gap x y h) ∨ (sites : Int) = cut x y w h ∨
    (sites : Int) = cut x y w h + w

theorem once (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (c : R q) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (yes : easy x y w s.book (free N lag s.busy)) :
    within R N lag o life w s (j+1) := by
  rcases yes with e|e|e
  · exact center hi lo both c e
  · exact soloCut hi lo a pos lead e
  · exact doubleCut hi lo both c pos lead e

#print axioms freeChoice
#print axioms useSpare
#print axioms two
#print axioms once

end SpareFlight
