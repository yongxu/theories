import Dao.Core.Observation

/-! Four distinct outcomes at four unknown addresses. A and B are
    two different requests. A claim requires a receipt at that address.
    With two readings, three possible messages suffice for either request,
    even without distinguishing C from D. Two messages never suffice,
    even if C and D are completely distinguishable. -/
set_option autoImplicit false
namespace Participation.TwoReadings

abbrev Port := Fin 4
inductive Item | A | B | C | D deriving DecidableEq
open Item

structure World where
  a : Port
  b : Port
  c : Port

def Fits (w : World) := w.a ≠ w.b ∧ w.a ≠ w.c ∧ w.b ≠ w.c

def read (w : World) (j : Port) : Item :=
  if j = w.a then A else if j = w.b then B else if j = w.c then C else D

/-- A second address can depend on the first observation. If the
    first receipt is enough the second need not be opened. -/
structure Search where
  start : Port
  next : Item → Port

def finds (p : Search) (w : World) (j : Port) :=
  p.start = j ∨ p.next (read w p.start) = j

private def spare (i j k : Port) : Port :=
  if 0 ≠ i ∧ 0 ≠ j ∧ 0 ≠ k then 0 else
  if 1 ≠ i ∧ 1 ≠ j ∧ 1 ≠ k then 1 else
  if 2 ≠ i ∧ 2 ≠ j ∧ 2 ≠ k then 2 else 3

private theorem fresh (i j k : Port) :
    spare i j k ≠ i ∧ spare i j k ≠ j ∧ spare i j k ≠ k :=
  (show ∀ x y z : Port, spare x y z ≠ x ∧ spare x y z ≠ y ∧ spare x y z ≠ z by decide) i j k

/-- For an arbitrary first-word plan to find A, and second-word plan
    to find B, one ordering defeats both. This order defeats the sender
    regardless of which of these two words it uses. -/
theorem doubleMiss (p q : Search) :
    ∃ w, Fits w ∧ ¬ finds p w w.a ∧ ¬ finds q w w.b := by
  by_cases eq : p.start = q.start
  · let a := spare p.start (p.next C) p.start
    have ha := fresh p.start (p.next C) p.start
    let b := spare p.start (q.next C) a
    have hb := fresh p.start (q.next C) a
    let w : World := ⟨a,b,p.start⟩
    have ra : read w p.start = C := by
      simp [read,w,Ne.symm ha.1,Ne.symm hb.1,a,b]
    refine ⟨w,⟨Ne.symm hb.2.2,ha.1,hb.1⟩,?_,?_⟩
    · rw [finds,ra]
      exact fun h => h.elim (Ne.symm ha.1) (Ne.symm ha.2.1)
    · rw [finds,← eq,ra]
      exact fun h => h.elim (Ne.symm hb.1) (Ne.symm hb.2.1)
  by_cases hit : p.next C = q.start
  · let b := spare p.start q.start (q.next D)
    have hb := fresh p.start q.start (q.next D)
    let a := spare p.start q.start b
    have ha := fresh p.start q.start b
    let w : World := ⟨a,b,p.start⟩
    have ra : read w p.start = C := by
      simp [read,w,Ne.symm ha.1,Ne.symm hb.1,a,b]
    have rb : read w q.start = D := by
      simp [read,w,Ne.symm ha.2.1,Ne.symm hb.2.1,Ne.symm eq,a,b]
    refine ⟨w,⟨ha.2.2,ha.1,hb.1⟩,?_,?_⟩
    · rw [finds,ra,hit]
      exact fun h => h.elim (Ne.symm ha.1) (Ne.symm ha.2.1)
    · rw [finds,rb]
      exact fun h => h.elim (Ne.symm hb.2.1) (Ne.symm hb.2.2)
  · let b := spare p.start q.start (q.next A)
    have hb := fresh p.start q.start (q.next A)
    let w : World := ⟨q.start,b,p.start⟩
    have ra : read w p.start = C := by simp [read,w,eq,Ne.symm hb.1,b]
    have rb : read w q.start = A := by simp [read,w]
    refine ⟨w,⟨Ne.symm hb.2.1,Ne.symm eq,hb.1⟩,?_,?_⟩
    · rw [finds,ra]
      exact fun h => h.elim eq hit
    · rw [finds,rb]
      exact fun h => h.elim (Ne.symm hb.2.1) (Ne.symm hb.2.2)

def works {M : Type} (give : World → M) (first second : M → Search) :=
  ∀ w, Fits w → finds (first (give w)) w w.a ∧ finds (second (give w)) w w.b

theorem twoFail (give : World → Bool) (first second : Bool → Search) :
    ¬ works give first second := by
  obtain ⟨w,ok,miss,other⟩ := doubleMiss (first false) (second true)
  intro yes
  have h := yes w ok
  cases g : give w
  · rw [g] at h
    exact miss h.1
  · rw [g] at h
    exact other h.2

def left (m : Fin 3) : Port := ⟨m.val,by omega⟩
def rightEnd (m : Fin 3) : Port := left (m+1)

def permits (a b : Port) (m : Fin 3) :=
  (a = left m ∧ (b = rightEnd m ∨ b = 3)) ∨
  (b = rightEnd m ∧ a = 3) ∨ (a = rightEnd m ∧ b = left m)

def issue (a b : Port) : Fin 3 :=
  if (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (b = 1 ∧ a = 3) ∨ (a = 1 ∧ b = 0) then 0
  else if (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ (b = 2 ∧ a = 3) ∨ (a = 2 ∧ b = 1) then 1
  else 2

def forA (m : Fin 3) : Search := ⟨left m,fun x => if x = B then rightEnd m else 3⟩
def forB (m : Fin 3) : Search := ⟨rightEnd m,fun x => if x = A then left m else 3⟩

theorem threeWork : works (fun w => issue w.a w.b) forA forB := by
  intro w valid
  have fits : permits w.a w.b (issue w.a w.b) := by
    exact (show ∀ a b, a ≠ b → permits a b (issue a b) by unfold permits; decide) _ _ valid.1
  let m := issue w.a w.b
  change finds (forA m) w w.a ∧ finds (forB m) w w.b
  change permits w.a w.b m at fits
  have l : left m ≠ 3 := (show ∀ x, left x ≠ 3 by decide) m
  have r : rightEnd m ≠ 3 := (show ∀ x, rightEnd x ≠ 3 by decide) m
  have d : left m ≠ rightEnd m := (show ∀ x, left x ≠ rightEnd x by decide) m
  rcases fits with ⟨a,b|b⟩|⟨b,a⟩|⟨a,b⟩ <;>
    simp [finds,forA,forB,read,a,b,d,Ne.symm d,l,r] <;> split <;> simp

end Participation.TwoReadings
