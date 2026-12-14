import EarlierRead

/-!
# The deadline for the extra bit does not depend on the naming of the sides
-/
set_option autoImplicit false
namespace TurnTiming

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply LastRead EarlierRead ShortScript FlipRecord TurnScript

variable {p : Menu R}

omit [DecidableEq S] in
theorem onTime {T : Trial (rev R) j b} (h : early T) : early (turn T) := by
  induction T with
  | done => trivial
  | see a next ih => exact fun z => ih _ (h _)
  | count a k next ih => exact ⟨h.1,fun z v => ih _ _ (h.2 _ _)⟩

theorem exchange {f g : Split y x} (T : Test R j)
    (eq : through j (log N lag o life w f (mirror s.book T) s)
      (log N lag o life w g (mirror s.book T) s)) :
    through j (log N lag o life w (pin s.book f) T s)
      (log N lag o life w (pin s.book g) T s) := by
  induction T generalizing s with
  | stop => exact ⟨rfl,rfl⟩
  | @ask j a k ih =>
    simp only [mirror,log] at eq
    have p := response s a.1.val a.2 N lag o life w f
    have d := response s a.1.val a.2 N lag o life w g
    cases j with
    | zero =>
      have same := (List.cons.inj eq.2).1
      have none (z : Split x y) (t : Test R 0) (u : State S) :
          log N lag o life w z t u = [] := by cases t; rfl
      refine ⟨rfl,?_⟩
      simp only [log,none,List.map_cons,List.cons.injEq,and_true]
      exact (congrArg Prod.fst p.1).symm.trans
        ((congrArg Ordering.swap same).trans (congrArg Prod.fst d.1))
    | succ j =>
      obtain ⟨h,cont⟩ := cons eq
      rw [← h] at cont
      have matchOld := p.1.symm.trans ((congrArg (undo x y s.book) h).trans d.1)
      simp only [log,← matchOld]
      apply common
      let e := shot N lag o life w s (pin s.book f) a.1.val a.2
      by_cases size : s.book.length < e.2.book.length
      · have same := past (N := N) (lag := lag) (o := o) (life := life) (w := w)
          (f := f) (g := g) (T := k e) (s := e.2) size
        exact ⟨congrArg _ same,congrArg _ same⟩
      · obtain ⟨same,step⟩ := p.2 (Nat.le_of_not_gt size)
        have ret := ih e (s := e.2)
        change e.2.book = s.book at same
        rw [same] at ret
        apply ret
        change e.2 = _ at step
        rw [step]
        unfold e
        rw [← p.1]
        exact cont

def testable (R : Round edge x y → Prop) (N lag : Nat) (o : S)
    (life w : Nat) (s : State S) (j : Nat) :=
  if (gap x y s.book).natAbs < w then True
  else if 0 ≤ gap x y s.book then readyBefore R N lag o life w j s
  else readyBefore (rev R) N lag o life w j s

theorem necessary (m : Valid o life p) (pos : 0 < w)
    (yes : possible R N lag o life w s j) : testable R N lag o life w s j := by
  unfold testable
  split
  · trivial
  split
  · exact LastRead.necessary m.hi m.lo pos (by omega) yes
  · have n : (w : Int) ≤ gap y x s.book := by
      rw [gap,flip_read]
      unfold gap at *
      omega
    have z := TurnScript.valid m
    apply LastRead.necessary z.hi z.lo pos n
    obtain ⟨T,ok⟩ := yes
    exact ⟨mirror s.book T,fun _ _ h => reverseAgrees m.hi m.lo (ok _ _ (exchange T h))⟩

theorem enough (m : Valid o life p) (pos : 0 < w)
    (yes : testable R N lag o life w s j) :
    let T := FeedbackBudget.reader p N lag o w j s
    early T ∧ solvesWith N lag o life w s T := by
  apply And.intro _ (FeedbackBudget.adequate m pos _)
  · simp only [FeedbackBudget.reader,testable] at *
    split at yes
    · rename_i small
      rw [if_pos small]; trivial
    · rename_i large
      rw [if_neg large]
      split at yes
      · rename_i ge
        rw [if_pos ge]
        exact built m yes
      · rename_i lt
        rw [if_neg lt]
        exact onTime (built (TurnScript.valid m) yes)
  · unfold testable at yes
    split at yes
    · rename_i small
      exact ⟨.stop,fun f g _ => (noQuery m.hi m.lo pos s.book).mpr small f g⟩
    split at yes
    · exact RemainingTests.achievable m.hi m.lo m.both p.i.property p.l.property p.c.property
        pos (by omega) (ordinary yes)
    · have n : (w : Int) ≤ gap y x s.book := by
        rw [gap,flip_read]
        unfold gap at *
        omega
      have v := TurnScript.valid m
      rw [symmetry m.hi m.lo]
      exact RemainingTests.achievable v.hi v.lo v.both (reverseMenu p).i.property (reverseMenu p).l.property
        (reverseMenu p).c.property pos n (ordinary yes)

theorem exact (m : Valid o life p) (pos : 0 < w) :
    possible R N lag o life w s j ↔ testable R N lag o life w s j :=
  ⟨necessary m pos,fun h => covers (enough m pos h).1 (enough m pos h).2⟩

#print axioms onTime
#print axioms exchange
#print axioms necessary
#print axioms enough
#print axioms exact

end TurnTiming
