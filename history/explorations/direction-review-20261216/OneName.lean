import KeepUses

/-!
# The same noiseless words and the same two scores need not transfer

Both plans give exactly 11,10,01,00 on R,D,H,P. They have the same
optimal identification, agreement and mutual information. They use
only contact tests of the running lamp. Ask whether the mechanism is
R, or whether it is D, using the very same uniform prior.
-/

namespace OneName

open GapProbe WornPaths Restart ProbeReport LampOrder ProbeMenu NoisyTrials
open BranchChoices LampRecords Method TrialInformation TwoQuestions
open Dao.Analysis.ActionValue
noncomputable section

def alternate := plan (A,V,otherU)

theorem available {u : Device} (h : Ready u false) :
    ThreeRecords.reach u thin ∧ ThreeRecords.reach u alternate := by
  rw [physical h,physical h]
  refine ⟨⟨by decide,fun i => ?_⟩,⟨by decide,fun i => ?_⟩⟩
  all_goals cases i <;> decide

theorem noiseless :
    raw thin = raw late ∧ raw alternate = raw late ∧ full thin ∧ full alternate := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i; cases i <;> rfl
  · funext i; cases i <;> rfl
  · intro i j; cases i <;> cases j <;> decide
  · intro i j; cases i <;> cases j <;> decide

variable {q : ℝ}

theorem tie (h : Rate q) :
    accuracy q thin usingFixed = (1-q)^2 ∧ accuracy q alternate usingFixed = (1-q)^2 ∧
    best q thin .agree = best q alternate .agree ∧ information h thin = information h alternate := by
  have f := noiseless.2.2.1
  have g := noiseless.2.2.2
  have x : indirect thin := by
    refine ⟨by unfold BranchChoices.direct thin; decide,fun i => ?_⟩
    cases i <;> unfold BranchChoices.direct thin <;> decide
  have y : indirect alternate := by
    refine ⟨by unfold BranchChoices.direct alternate plan; decide,fun i => ?_⟩
    cases i <;> unfold BranchChoices.direct alternate plan <;> decide
  have k : specialized thin = specialized alternate := rfl
  refine ⟨?_,?_,?_,?_⟩
  · have t := thinScores h 1
    simpa [StrategyFrontier.scoreAt,StrategyFrontier.joint] using t
  · simp [accuracy,Fintype.sum_prod_type,mass,bit,alternate,plan,usingFixed,
      AdaptiveTrials.get,A,otherU,V]
    ring
  · rw [FocusPrice.accuracyExact h f x,FocusPrice.accuracyExact h g y,k]
  · have l := FocusPrice.informationExact h f x
    rw [k,← FocusPrice.informationExact h g y] at l
    exact sub_right_inj.mp l

theorem incomparable (lo : 0 < q) (hi : q < 1/2) :
    ¬ Simulates q thin alternate ∧ ¬ Simulates q alternate thin := by
  have f := noiseless.2.2.1
  have g := noiseless.2.2.2
  rw [LampRecords.compare f g lo hi,LampRecords.compare g f lo hi]
  decide

def isOne (p : Plan) (q : ℝ) (a b c d : Method) : ℝ :=
  value (fun w => mass q p b w + mass q p c w + mass q p d w) (mass q p a) / 4

def isR (p : Plan) (q : ℝ) := isOne p q reverse delay hold pass
def isD (p : Plan) (q : ℝ) := isOne p q delay reverse hold pass

theorem opposite :
    isR thin (1/4) = 13/16 ∧ isD thin (1/4) = 3/4 ∧
    isR alternate (1/4) = 3/4 ∧ isD alternate (1/4) = 13/16 := by
  norm_num [isR,isD,isOne,value,mass,bit,Fintype.sum_prod_type,Fintype.sum_bool,
    thin,alternate,plan,AdaptiveTrials.get,A,V,Z,otherU,max_def]

#print axioms available
#print axioms noiseless
#print axioms tie
#print axioms incomparable
#print axioms opposite

end
end OneName
