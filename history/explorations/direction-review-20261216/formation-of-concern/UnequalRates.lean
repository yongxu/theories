import UnchosenExit

/- The ceiling in retains_iff cannot simply be deleted. A rival
   route may reduce damage but face a much higher rate in its own
   mode. Even that mode's best response can then be worth too little. -/
set_option autoImplicit false
namespace Concern.Account.Unequal

inductive End | x | y | z deriving DecidableEq
open End

def cash : End → Int | x => 20 | y => 19 | z => 14
def harm : End → Nat | x => 2 | y => 1 | z => 0
def rate : End → Nat | x => 2 | _ => 20
def reply : Bool → End | false => x | true => z
def can : Bool → End → Prop | false,w => w = x | true,w => w ≠ x
def options := [x,y,z]

theorem original : dated cash (priced harm rate) can reply false := by
  refine ⟨?_,?_,?_⟩
  · intro j; cases j <;> simp [can,reply]
  · intro j w hw
    cases j <;> cases w <;> first | decide | exact (hw rfl).elim | contradiction
  · intro j; cases j <;> decide

theorem noCeiling :
    commonRate rate can ∧
    (∀ w ∈ options, pooled can w) ∧
    rate (reply false) < rate y ∧
    avoidable cash (atRate harm (rate (reply false))) (· ∈ options) (reply false) ∧
    retains cash harm rate reply (· ∈ options) false := by
  refine ⟨?_,?_,by decide,⟨y,by decide,by decide,by decide⟩,?_⟩
  · intro i a b ha hb
    cases i <;> cases a <;> cases b <;> simp [can,rate] at *
  · intro w _
    cases w
    · exact ⟨false,rfl⟩
    · exact ⟨true,by simp [can]⟩
    · exact ⟨true,by simp [can]⟩
  · intro j
    rw [← Episode.onList_eq,← Episode.onList_eq]
    cases j <;> decide

#print axioms original
#print axioms noCeiling
end Concern.Account.Unequal
