import WithTheFourth

/-! One reversal, no extra time. Both recipients hold x. The two
remaining sites can meet in each case, yet only one pair can still
make a later transmission depend on this particular x. -/
set_option autoImplicit false
namespace JointDecision.Field.Four
open Division Raw.Four Dao.Core.Continuation

def before := Raw.stock split pre
def otherPlan : Plan J := [(last,fromA)]
def other := leftOver split pre otherPlan
def otherNow (x : ℤ) (w : H → ℤ) := here split fromA pre otherPlan x w

theorem permitted : Active before (fun _ => True) otherPlan :=
  ⟨⟨trivial,trivial,legal.2.1.2.2.rev⟩,trivial⟩

theorem again : Meets other last middle := by
  refine ⟨by decide,?_⟩
  simp [other,leftOver,Raw.stock,pre,otherPlan,retain,effect,
    gain,split,family,Fintype.sum_option,fromA,last,Raw.Four.first,middle,
    Demo.a,Demo.b,Demo.m]

theorem gone : other fromA = 0 := by
  funext k
  rcases k with _|(_|(_|k))
  · rfl
  · rfl
  · simp [other,leftOver,Raw.stock,pre,otherPlan,retain,effect,
      gain,split,family,Fintype.sum_option,fromA,last,Raw.Four.first,Demo.a,Demo.b]
  · nomatch k

theorem sameResult (x : ℤ) (w : H → ℤ) : now x w last = x ∧ otherNow x w fromA = x := by
  refine ⟨(readings x w).2.2.1,?_⟩
  simp [otherNow,here,play,pre,otherPlan,Raw.stock,effect,adjust,spike,retain,
    datum,gain,split,family,Fintype.sum_option,fromA,last,Raw.Four.first,Demo.a,Demo.b]

theorem noSecondUse (x y : ℤ) (w : H → ℤ) :
    Same step transfers (other,otherNow x w) (other,otherNow y w) := by
  apply (later ..).mpr
  intro i alive
  have off : i ≠ fromA := by
    rintro rfl
    obtain ⟨j,h⟩ := alive
    exact no_meeting gone j h
  simp [otherNow,here,otherPlan,play,adjust,spike,effect,off]

theorem bothCases {x y : ℤ} (ne : x ≠ y) (w : H → ℤ) :
    now x w last = otherNow x w fromA ∧
    (∃ i j, Meets after i j) ∧ (∃ i j, Meets other i j) ∧
    (∀ u, ¬Same step transfers (after,now x w) (after,now y u)) ∧
    Same step transfers (other,otherNow x w) (other,otherNow y w) :=
  ⟨(sameResult x w).1.trans (sameResult x w).2.symm,⟨_,_,on⟩,⟨_,_,again⟩,
    jointly ne w,noSecondUse x y w⟩

end JointDecision.Field.Four
