import AssayScale

/-!
# Testing during use, with the current number of free sites
-/
set_option autoImplicit false
namespace MarkDecision

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayMarks AssayScale

theorem single (a : MovingAssay.Query R)
    (ok : ∀ f g, shot N lag o life w s f a.1.val a.2 = shot N lag o life w s g a.1.val a.2 →
      AgreesOn edge o w s.book f g) :
    within R N lag o life w s (j+1) :=
  ⟨MovingAssay.one a,fun f g e => ok f g (first e)⟩

theorem center (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second) (allow : R q)
    (small : Narrow w (gap x y s.book)) :
    within R N lag o life w s (j+1) := by
  apply single ⟨⟨q,allow⟩,.invert⟩
  exact fun f g e => neutral hi lo both small f g (readBack e)

theorem soloCut (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (allow : R r) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (room : (free N lag s.busy : Int) = cut x y w s.book) :
    within R N lag o life w s (j+1) := by
  apply single ⟨⟨r,allow⟩,.invert⟩
  intro f g eq
  have sign := measured eq
  have written := holdSame eq
  have same := solo hi N lag w s (pulses f o w s.book r .invert)
  rw [written,solo hi] at same
  have e := high hi f w s.book
  have d := high hi g w s.book
  rw [AgreesOn,(sides hi lo lead pos f).1,(sides hi lo lead pos g).1,
    (sides hi lo lead pos f).2,(sides hi lo lead pos g).2]
  simp only [Signs,cut,level,gap,diff] at sign same room lead ⊢
  omega

theorem doubleCut (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second) (allow : R q)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (room : (free N lag s.busy : Int) = cut x y w s.book + w) :
    within R N lag o life w s (j+1) := by
  apply single ⟨⟨q,allow⟩,.invert⟩
  intro f g eq
  have sign := measured eq
  have written := holdSame eq
  have same := together both N lag w s (pulses f o w s.book q .invert)
  rw [written,together both] at same
  have e := joint both f w s.book
  have d := joint both g w s.book
  rw [AgreesOn,(sides hi lo lead pos f).1,(sides hi lo lead pos g).1,
    (sides hi lo lead pos f).2,(sides hi lo lead pos g).2]
  simp only [Signs,cut,level,gap,diff,demand] at sign same room lead ⊢
  omega

/-- A fixed second test is needed only on the branch where
the first observation leaves the book intact. Occupancy can change. -/
theorem follow (a b : MovingAssay.Query R)
    (ok : ∀ f g, shot N lag o life w s f a.1.val a.2 = shot N lag o life w s g a.1.val a.2 →
      ((shot N lag o life w s f a.1.val a.2).2.book = s.book →
        Same (wire f quiet s.book (supply w o b.1.val) b.2)
          (wire g quiet s.book (supply w o b.1.val) b.2)) →
      AgreesOn edge o w s.book f g) :
    within R N lag o life w s (j+2) := by
  refine ⟨.ask a (fun _ => MovingAssay.one b),fun f g e => ok f g (first e) ?_⟩
  intro safe
  have next := first (tail e)
  have mark := readBack next
  rw [safe] at mark
  exact mark

theorem compareLo (lo : SecondOnly o life t)
    (eq : Same (wire f quiet h (supply w o t) .invert)
      (wire g quiet h (supply w o t) .invert)) :
    (amt f h ≤ level x y w h ↔ amt g h ≤ level x y w h) := by
  have e : diff (supply w o t) = -(w : Int) := by simp [supply,lo.1.1,lo.2,diff]; omega
  simp only [sameIff,Signs,score,e] at eq
  unfold amt level gap
  omega

theorem compareHi (hi : FirstOnly o life r)
    (eq : Same (wire f quiet h (supply w o r) .invert)
      (wire g quiet h (supply w o r) .invert)) :
    (gap x y h - level x y w h ≤ amt f h ↔ gap x y h - level x y w h ≤ amt g h) := by
  have e : diff (supply w o r) = w := by simp [supply,hi.1.1,hi.2,diff]
  simp only [sameIff,Signs,score,e] at eq
  unfold amt level gap
  omega

theorem roomEnough (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (a : R r) (b : R t) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (room : cut x y w s.book ≤ (free N lag s.busy : Int)) :
    within R N lag o life w s (j+2) := by
  apply follow ⟨⟨r,a⟩,.invert⟩ ⟨⟨t,b⟩,.invert⟩
  intro f g eq next
  rw [AgreesOn,(sides hi lo lead pos f).1,(sides hi lo lead pos g).1,
    (sides hi lo lead pos f).2,(sides hi lo lead pos g).2]
  refine ⟨compareHi hi (readBack eq),?_⟩
  by_cases flat : (receive N lag o life w s r (pulses f o w s.book r .invert)).book = s.book
  · exact compareLo lo (next flat)
  have other := flat
  rw [holdSame eq] at other
  rw [solo hi] at flat other
  have u := high hi f w s.book
  have v := high hi g w s.book
  simp only [cut,level,gap,diff] at flat other room lead ⊢
  omega

/-- At the first two levels above onset, the off gate can distinguish
the lower region without writing on the branch still in doubt. -/
theorem justEnough (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (a : R r) (b : R t) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (lowLevel : level x y w s.book = 0)
    (room : (read x y s.book).r < free N lag s.busy) :
    within R N lag o life w s (j+2) := by
  apply follow ⟨⟨t,b⟩,.off⟩ ⟨⟨r,a⟩,.invert⟩
  intro f g eq next
  have e := readBack eq
  change Same (wire f quiet s.book (supply w o t) .off)
    (wire g quiet s.book (supply w o t) .off) at e
  simp only [sameIff,score,Signs] at e
  rw [AgreesOn,(sides hi lo lead pos f).1,(sides hi lo lead pos g).1,
    (sides hi lo lead pos f).2,(sides hi lo lead pos g).2]
  by_cases p : 0 < amt f s.book
  · have safe : (receive N lag o life w s t (pulses f o w s.book t .off)).book = s.book := by
      rw [opposite lo]
      have bound := congrArg Pulses.r (f.accounts s.book)
      simp only [pulses,wire,quiet,assay,pass,zero,mix,route,if_true,diff,amt] at bound p ⊢
      omega
    exact ⟨compareHi hi (next safe),by unfold amt; omega⟩
  · unfold amt at p ⊢
    omega

#print axioms single
#print axioms center
#print axioms soloCut
#print axioms doubleCut
#print axioms follow
#print axioms compareLo
#print axioms compareHi
#print axioms roomEnough
#print axioms justEnough

end MarkDecision
