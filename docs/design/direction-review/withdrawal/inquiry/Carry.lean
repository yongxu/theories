import Terms

/-!
Negative evidence needs only bills up to the first unpaid operation.
Extra fees cannot help when the two recorded prefixes already need
incompatible outstanding debts. Do not invent later learning outcomes.
-/
namespace Carry

open SharedLearning SharedLearning.Terms PaidConcepts PaidConcepts.Settlement

theorem beforeSecond (cap p : Nat) (a b : Segment)
    (h : blocked cap p a b = true) (x y : Nat) (atLeast : 2*p ≤ x+y) :
    ¬(makes cap a x ∧ makes cap b y) := by
  rintro ⟨ha,hb⟩
  exact noDivision cap p a b h (min x (2*p)) (2*p - min x (2*p)) (by omega)
    ⟨lower cap a (by omega) ha,lower cap b (by omega) hb⟩

private theorem prefixOf {cap : Nat} (seen later : List Bill) (r : Int)
    (h : survives cap 0 (seen ++ later) r) : survives cap 0 seen r := by
  induction seen generalizing r with
  | nil => trivial
  | cons b bs ih =>
    rw [List.cons_append,survives] at h
    rw [survives]
    exact ⟨h.1,ih _ h.2⟩

theorem seenRequired {cap : Nat} (seen later : List Bill) (r m : Int)
    (eq : required cap 0 seen = some m) (h : funded cap (seen ++ later) r) : m ≤ r := by
  obtain ⟨n,e,le⟩ := (PaidConcepts.exact cap 0 seen r h.1).mp (prefixOf seen later r h.2)
  rw [eq] at e
  exact Option.some.inj e ▸ le

/-- At the second transfer the same outstanding amount must satisfy
both sides' limits, even when the unobserved continuations are arbitrary. -/
theorem debt (cap p : Nat) (a b : Segment) (sa sb : List Bill)
    (ma mb na nb ga gb : Int)
    (A : band cap a.bills ma (a.opening-p) ga)
    (B : band cap b.bills mb b.opening gb)
    (L : required cap 0 sa = some na) (R : required cap 0 sb = some nb)
    (x y d k : Nat) (moreA moreB : List Bill)
    (ok : settles cap p (shift a (-(x:Int))) (shift b (-(y:Int)))
          (sa ++ moreA) (sb ++ moreB) d k) :
    ((d-k : Nat) : Int) + x ≤ a.opening - 2*p + ga - na ∧
    nb - b.opening + 2*p - gb + y ≤ ((d-k : Nat) : Int) := by
  dsimp only [settles,next,shift,lasts,makes] at ok
  obtain ⟨hd,hk,_,ha,hb,_,⟨la,lb⟩,_⟩ := ok
  have u := (permit A _).mp ha
  have v := (permit B _).mp hb
  have one := seenRequired sa moreA _ _ L la
  have two := seenRequired sb moreB _ _ R lb
  rw [outcome A u (by omega)] at one
  rw [outcome B v (by omega)] at two
  omega

#print axioms beforeSecond
#print axioms seenRequired
#print axioms debt

end Carry
