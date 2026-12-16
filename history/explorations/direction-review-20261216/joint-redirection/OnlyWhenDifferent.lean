import SameSmallMark
import LocalReplies

/-! A local self test can replace a preassigned role. The probe
uses a difference computed from the site's own readings. When it
would vanish the two possible decisions already agree. The test
is private and does not alter the common field. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open Division Division.Return.Replies Division.Return.CommonField
open SharedDecision AtTheReceiver JointDecision.Raw.Four
open Composite JointDecision.Attempts
noncomputable section
open scoped Classical
variable {G : Type*} [Group G] {d : Two G} {p q : Past} {n : ℕ}

def feel {K : Type} [Fintype K] (d : Two G) (p q : Past) (row : K → ℤ) (info : View n) :=
  if strong row (atStep info 1 - atStep info 2) then compareAt d p q 1 info
  else compareAt d p q 2 info

theorem sameTest (way : Bool) (u : Shares) (i : Places) (info : View n) :
    feel d p q ((family (lastStock way) middle u).rows i) info =
      byReadings false d p q n i info := by
  have h := shape (goneAtD way) u
  unfold feel byReadings
  by_cases zero : atStep info 1 = atStep info 2
  · have agree : compareAt d p q 1 info = compareAt d p q 2 info := by simp [compareAt,zero]
    simp only [agree,ite_self,firstFor,Bool.false_eq_true,if_false,firstRead]
    split <;> simp [agree]
  have nonzero := sub_ne_zero.mpr zero
  rw [whereStrong h i nonzero]
  simp only [firstFor,Bool.false_eq_true,if_false,firstRead,middleHere]
  split <;> rfl

end
end InTime.LastCrossing
