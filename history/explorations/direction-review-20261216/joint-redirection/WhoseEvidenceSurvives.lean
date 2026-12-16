import TheTwoActualRespondents

/-! An actual participant can retain the result, even when neither earlier volunteer can read it from their own tag. The laws agree on the two stocks returned. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

def checkWithA := tryTwo a f a (a*f) (returnIfNeeded h a)

theorem possible :
    Contrast bothPresent a f a (a*f) ∧ Remove bothPresent (a*f) h a := by
  constructor <;> constructor <;> decide

theorem action :
    safe old bothPresent 4 checkWithA ∧ safe involutiveLeft bothPresent 4 checkWithA ∧
    leaves old bothPresent 4 checkWithA = bothPresent ∧
    leaves involutiveLeft bothPresent 4 checkWithA = bothPresent ∧
    route old bothPresent 4 checkWithA = trial a f a ∧
    route involutiveLeft bothPresent 4 checkWithA = trial a f a ++ [(h,a)] := by
  obtain ⟨os,_,ol,op⟩ := oldThree possible.1 (returnIfNeeded h a) 1
  obtain ⟨ns,_,nl,np⟩ := newFour possible.1 possible.2
  exact ⟨os,ns,ol,nl,op,np⟩

def atA (t : Place M) (law : Rule M) (reset : Bool) :=
  tags law reset bothPresent t.marks (route law bothPresent 4 checkWithA)

def report (t : Place M) (r : M) (law : Rule M) (reset flag : Bool) :=
  let μ := atA t law reset
  μ a = ⟨true,if flag then 1 else 0⟩ ∧ μ r = ⟨true,2⟩ ∧
    sentBy bothPresent (fun x => live (μ x)) = {r}

set_option maxHeartbeats 1800000 in
theorem readout (reset : Bool) :
    let s := Standing.early b (key 4)
    let t := Standing.late b (key 4)
    report s (key 4) old reset false ∧ report s (key 4) involutiveLeft reset true ∧
    report t g old reset false ∧ report t g involutiveLeft reset true := by
  simp only [report,atA,action.2.2.2.2.1,action.2.2.2.2.2]
  cases reset <;> decide

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
