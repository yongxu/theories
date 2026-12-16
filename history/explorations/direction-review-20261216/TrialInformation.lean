import TwoQuestions

/-!
# More Shannon information about the mechanism can coexist with a
strictly worse prediction of one of its real responses

The prior on mechanisms is uniform. We use entropy of the received
word minus entropy conditional on the mechanism, in nats. A feedback
choice changes the marginal law. Conditional entropy remains the same.
The gap to the best two-bit experiment is itself a KL divergence.
-/

namespace TrialInformation

open Dao.Analysis.Probability GapProbe NoisyTrials TwoQuestions
noncomputable section

variable {q : ℝ}

def entropy (p : FinDist Word) := -∑ w, p.w w * Real.log (p.w w)
def uniform : FinDist Word where
  w _ := 1/4
  nonneg _ := by norm_num
  sumEqOne := by norm_num [Word]

def mixture (h : Rate q) (p : Plan) : FinDist Word where
  w w := ((report h p .reverse).w w + (report h p .delay).w w +
           (report h p .hold).w w + (report h p .pass).w w) / 4
  nonneg w := by
    have l (m : Method) := (report h p m).nonneg w
    linarith [l .reverse,l .delay,l .hold,l .pass]
  sumEqOne := by
    rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib,FinDist.sumEqOne]
    norm_num

def information (h : Rate q) (p : Plan) := entropy (mixture h p) -
  (entropy (report h p .reverse) + entropy (report h p .delay) +
   entropy (report h p .hold) + entropy (report h p .pass)) / 4

private theorem noise (h : Rate q) (p : Plan) (m : Method) :
    entropy (report h p m) = entropy (report h late .reverse) := by
  simp only [entropy,report,mass,Fintype.sum_prod_type,Fintype.sum_bool]
  generalize AdaptiveTrials.get p.first m = x
  generalize AdaptiveTrials.get (p.second true) m = a
  generalize AdaptiveTrials.get (p.second false) m = b
  cases x <;> cases a <;> cases b <;>
    simp [late,AdaptiveTrials.get,bit] <;> ring

theorem balanced (h : Rate q) : mixture h late = uniform := by
  apply FinDist.ext
  rintro ⟨x,y⟩
  cases x <;> cases y <;> simp [mixture,report,mass,bit,late,AdaptiveTrials.get,uniform] <;> ring

theorem skew (h : Rate q) :
    (mixture h responsive).w (true,true) = (1-q*(1-2*q))/4 := by
  simp [mixture,report,mass,bit,responsive,AdaptiveTrials.get]
  ring

private theorem entropyGap (p : FinDist Word) :
    entropy uniform - entropy p = klDiv p uniform := by
  have constant (d : FinDist Word) :
      ∑ w, d.w w * Real.log (uniform.w w) = Real.log (1/4) := by
    change ∑ w, d.w w * Real.log (1/4) = Real.log (1/4)
    rw [← Finset.sum_mul,d.sumEqOne,one_mul]
  unfold entropy klDiv klDivFinset
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [constant,constant]
  ring

theorem exact (h : Rate q) (p : Plan) :
    information h late - information h p = klDiv (mixture h p) uniform := by
  unfold information
  rw [balanced h,← entropyGap]
  rw [noise h late .delay,noise h late .hold,noise h late .pass,
    noise h p .reverse,noise h p .delay,noise h p .hold,noise h p .pass]
  ring

private theorem ac (p : FinDist Word) : AbsCont p uniform := by
  intro w e
  norm_num [uniform] at e

theorem maximum (h : Rate q) (p : Plan) :
    information h p ≤ information h late ∧
    (information h late = information h p ↔ mixture h p = uniform) := by
  constructor
  · rw [← sub_nonneg,exact]
    exact klDivNonneg _ _ (ac _)
  · rw [← sub_eq_zero,exact]
    exact klDivEqZeroIff _ _ (ac _)

theorem opposite (lo : 0 < q) (hi : q < 1/2) (h : Rate q) :
    information h responsive < information h late ∧
    best q late .agree < best q responsive .agree ∧
    accuracy q late usingFixed = accuracy q responsive usingFeedback := by
  have diff : mixture h responsive ≠ uniform := by
    intro e
    have w := skew h
    rw [e] at w
    change (1:ℝ)/4 = (1-q*(1-2*q))/4 at w
    linarith [mul_pos lo (show 0 < 1-2*q by linarith)]
  have a := maximum h responsive
  have b := attains q
  exact ⟨lt_of_le_of_ne a.1 (fun e => diff (a.2.mp e.symm)),
    (crossed lo hi).2.1,b.2.1.trans b.1.symm⟩

#print axioms balanced
#print axioms skew
#print axioms exact
#print axioms maximum
#print axioms opposite

end
end TrialInformation
