import LearnedWords
import LateRead

/-! The first experiment emits a classical record. A later, independently
    prepared copy from the same source will be measured after a question is
    chosen. No cloning or access to the preparation label by the speaker. -/
namespace EchoPrediction
open ContactEcho LateRead Dao.Analysis.Probability InformationGap LearnedWords
noncomputable section

structure Retention where
  k : ℝ
  low : 0 ≤ k
  high : k ≤ 1

variable {I R Y : Type} [Fintype I] [Fintype R] [Fintype Y]
  (μ : FinDist I) (prep : I → Phase) (K : FinKernel I R) (s : Retention)

/-- Exact law of the two-contact experiment, including replacement of
    the environment. Each effect is positive and they sum to identity. -/
def readout (M : Fixed Y) : FinKernel I Y := fun i =>
  ⟨fun y => prob s.k (M.E y) (prep i),
    fun y => LateRead.nonneg _ (M.psd y) _ s.low s.high, totalProb M _ _⟩

def predict (M : Fixed Y) : FinKernel R Y :=
  posterior μ (readout prep s M) K

def axis (b : Bool) : Phase := if b then vertical else horizontal

def tests (b : Bool) : FinKernel R Bool := predict μ prep K s (project (axis b))

def mean (f : Phase → ℝ) (r : R) :=
  s.k * ∑ i, (sources μ K r).w i * f (prep i)

/-- All later finite POVMs on this family factor through the same two
    posterior coordinates. The preparation alphabet may be any finite set. -/
theorem linear (M : Fixed Y) (r : R) (y : Y) :
    (predict μ prep K s M r).w y = LateRead.a (M.E y) +
      LateRead.x (M.E y) * mean μ prep K s Phase.x r +
      LateRead.y (M.E y) * mean μ prep K s Phase.y r := by
  simp only [predict,posterior,pushKernel,readout,probForm,dot,mean]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,FinDist.sumEqOne,one_mul]
  simp only [Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem answer (b : Bool) (r : R) :
    (tests μ prep K s b r).w true =
      (1 + mean μ prep K s (if b then Phase.y else Phase.x) r) / 2 := by
  simp only [tests,predict,posterior,pushKernel,readout,axisProb,if_true,mean]
  cases b <;> simp only [axis,Bool.false_eq_true,if_false,if_true,vertical,horizontal,
    one_mul,zero_mul,add_zero,zero_add,mul_div_assoc',mul_add,mul_one,
    ← Finset.sum_div,Finset.sum_add_distrib,FinDist.sumEqOne]
  all_goals
    simp only [Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- On the equator these two questions determine the laws of every
    finite-outcome measurement. No commutativity assumption on the effects. -/
theorem sufficient (r t : R)
    (same : ∀ b, tests μ prep K s b r = tests μ prep K s b t) (M : Fixed Y) :
    predict μ prep K s M r = predict μ prep K s M t := by
  have eq (b : Bool) := congrArg (fun p : FinDist Bool => p.w true) (same b)
  simp only [answer] at eq
  have hx : mean μ prep K s Phase.x r = mean μ prep K s Phase.x t := by
    have := eq false
    simp only [Bool.false_eq_true,if_false] at this
    linarith
  have hy : mean μ prep K s Phase.y r = mean μ prep K s Phase.y t := by
    have := eq true
    simp only [if_true] at this
    linarith
  exact FinDist.ext fun y => by rw [linear,linear,hx,hy]

/-- Training on the two questions suffices for later decisions on any
    finite POVM. The word is a function only of the classical record r. -/
theorem allQuestions (v : Vocabulary R) :
    Adequate (pushKernel K μ) (tests μ prep K s) v ↔
    ∀ (Y : Type) [Fintype Y] (M : Fixed Y),
      gap (pushKernel K μ) (predict μ prep K s M) (speak v) = 0 := by
  constructor
  · intro ok Y _ M
    exact (zeroIff _ (fun _ : Unit => predict μ prep K s M) v).mpr
      (fun r t hr ht same _ => sufficient μ prep K s r t (ok r t hr ht same) M) ()
  · intro h
    exact (zeroIff _ _ _).mp fun b => h Bool (project (axis b))

theorem laterAction (v : Vocabulary R) (ok : Adequate (pushKernel K μ) (tests μ prep K s) v)
    (M : Fixed Y) {A : Type} [Fintype A] [Nonempty A] (reward : FinDist Y → A → ℝ) :
    ∃ d : v.Word → A, ∀ r, 0 < (pushKernel K μ).w r → ∀ a,
      reward (predict μ prep K s M r) a ≤ reward (predict μ prep K s M r) (d (v.say r)) := by
  obtain ⟨d,best⟩ := DecisionSufficiency.menu _ _ _ reward
    ((allQuestions μ prep K s v).mp ok Y M)
  exact ⟨d,fun r hr => best _ _ hr (by simp [speak,diracDist])⟩

/-- The very same physical preparations 2 and 3 can never be
    distinguished with certainty by one finite POVM, even at k = 1. -/
theorem overlap (M : Fixed Y) :
    ∃ y, 0 < prob s.k (M.E y) (port 2) ∧ 0 < prob s.k (M.E y) (port 3) := by
  by_contra! disjoint
  have localBound (o : Y) :
      prob s.k (M.E o) (port 2) + prob s.k (M.E o) (port 3) ≤
        8/5 * a (M.E o) := by
    have h := support _ (M.psd o) vertical
    have size : |prob s.k (M.E o) (port 2) - prob s.k (M.E o) (port 3)| ≤
        8/5 * a (M.E o) := by
      have diff : dot (M.E o) (port 2) - dot (M.E o) (port 3) =
          8/5 * dot (M.E o) vertical := by
        norm_num [port,ContactRepair.mark,AfterLoss.alone,dot,vertical]
        ring
      rw [probForm,probForm,add_sub_add_left_eq_sub,← mul_sub,diff,abs_mul,
        abs_of_nonneg s.low,abs_mul,abs_of_pos (show (0:ℝ) < 8/5 by norm_num)]
      exact (mul_le_of_le_one_left (by positivity) s.high).trans
        (mul_le_mul_of_nonneg_left h (by norm_num))
    rcases lt_or_ge 0 (prob s.k (M.E o) (port 2)) with pos|neg
    · linarith [(abs_le.mp size).2,disjoint o pos]
    · linarith [(abs_le.mp size).1]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun y _ => localBound y)
  rw [Finset.sum_add_distrib,totalProb,totalProb,← Finset.mul_sum] at total
  unfold a at total
  rw [totalMass] at total
  norm_num at total

theorem physicalLoss (pos : 0 < s.k) (M : Fixed Y) {i j : I}
    (hi : 0 < μ.w i) (hj : 0 < μ.w j) (a : prep i = port 2) (b : prep j = port 3) :
    0 < gap μ (readout prep s (project vertical)) (readout prep s M) := by
  refine lt_of_le_of_ne (gapNonneg _ _ _) ?_
  intro zero
  obtain ⟨o,li,lj⟩ := overlap s M
  have e := (gapZeroIff _ _ _).mp zero.symm o i j hi
    (by simpa only [readout,a] using li) hj (by simpa only [readout,b] using lj)
  have h := congrArg (fun p : FinDist Bool => p.w true) e
  norm_num [readout,a,b,axisProb,port,ContactRepair.mark,AfterLoss.alone,vertical] at h
  linarith

#print axioms linear
#print axioms answer
#print axioms sufficient
#print axioms allQuestions
#print axioms laterAction
#print axioms overlap
#print axioms physicalLoss
end
end EchoPrediction
