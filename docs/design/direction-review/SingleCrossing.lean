import QuestionThreshold

/-!
# The complete change of order

For 0 < w < lastWeight there is exactly one interior crossover as
the measurement noise increases. At and above lastWeight the classical
feedback protocol wins throughout the interior, unless w=1. Both noise
endpoints tie. lastWeight is a limit, not a strict ordering at q=1/2.
-/

namespace SingleCrossing

open NoisyTrials CarrierFrame MeterAngle QuestionThreshold
open StoredFrontier

noncomputable section

def noise (x : ℝ) := (1 - (1-3*x)/radius x)/2
def lastWeight := crossing (1/2) (1/3)
def tie (w q : ℝ) := 0 < q ∧ q < 1/2 ∧ StrategyFrontier.joint q w = bestFixed q w

variable {q v x w : ℝ}

theorem noiseParam (a : x ∈ Set.Icc (0:ℝ) (1/3)) :
    Rate (noise x) ∧ param (noise x) x := by
  have m := rad a.1
  have s : 1+x ≤ radius x := by
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (pow_nonneg a.1 3)))
  have u : (1-3*x)/radius x ≤ 1 := (div_le_iff₀ m).mpr (by linarith only [s,a.1])
  have l : 0 ≤ (1-3*x)/radius x := div_nonneg (by linarith only [a.2]) m.le
  refine ⟨?_,a,?_⟩
  · unfold Rate noise
    constructor <;> linarith only [u,l]
  · unfold t noise
    field_simp
    ring

theorem limitParam : param (1/2) (1/3) := by
  unfold param t
  norm_num

theorem limit : 1/2 < lastWeight ∧ lastWeight < 1 := by
  have h : Rate (2/5) := by norm_num [Rate]
  obtain ⟨z,p⟩ := existsParam h
  have l := (order (by norm_num) (by norm_num) p (by norm_num : (1:ℝ)/2 < 1)).1.mp secondWins
  have hi : Rate (1/2) := by norm_num [Rate]
  exact ⟨l.trans (rising h hi p limitParam (by norm_num)),(inside hi (by norm_num) limitParam).2⟩

theorem ends (p : w ∈ Set.Icc (0:ℝ) 1) :
    StrategyFrontier.joint 0 w = bestFixed 0 w ∧
    StrategyFrontier.joint (1/2) w = bestFixed (1/2) w := by
  constructor
  · have h : Rate 0 := by norm_num [Rate]
    have b : param 0 0 := by norm_num [param,t,radius]
    have n : ComparisonOptimum.bestName (s 0) (d 0) = 3/4 := by
      rw [MeterAngle.exact h b]
      norm_num [value,t,peak,radius]
    have a := comparisonPrice h
    norm_num [extra,t,TwoQuestions.middle,TwoQuestions.parity,TwoQuestions.direct] at a
    unfold bestFixed full partialValue StrategyFrontier.joint
    rw [n,sub_eq_zero.mp a]
    norm_num [TwoQuestions.middle,TwoQuestions.direct,TwoQuestions.parity]
    linarith [p.1]
  · apply sub_eq_zero.mp
    rw [scoreGap (by norm_num [Rate]) (by norm_num) limitParam]
    norm_num [t]

theorem nameOnly (h : Rate q) :
    StrategyFrontier.joint q 1 = bestFixed q 1 := by
  rcases h.1.eq_or_lt with eq|l
  · subst q
    exact (ends ⟨zero_le_one,le_rfl⟩).1
  obtain ⟨x,p⟩ := existsParam h
  have b := (inside h l p).2
  have i := extraPos h l
  have j := lossPos p.1
  have k : 0 ≤ t q := by unfold t; linarith [h.2]
  apply sub_eq_zero.mp
  rw [scoreGap h l p]
  have m : 0 < 1-crossing q x := sub_pos.mpr b
  rw [sub_self,zero_mul,zero_mul,zero_div,min_eq_left (by positivity)]

theorem compareOnly (l : 0 < q) (r : q < 1/2) :
    StrategyFrontier.joint q 0 < bestFixed q 0 := by
  obtain ⟨x,p⟩ := existsParam ⟨l.le,r.le⟩
  exact (order l r p zero_lt_one).1.mpr (inside ⟨l.le,r.le⟩ l p).1

theorem always (l : 0 < q) (r : q < 1/2) (b : lastWeight ≤ w) (k : w < 1) :
    bestFixed q w < StrategyFrontier.joint q w := by
  obtain ⟨x,p⟩ := existsParam ⟨l.le,r.le⟩
  have upper := rising ⟨l.le,r.le⟩ (by norm_num [Rate]) p limitParam r
  exact (order l r p k).2.2.mpr (upper.trans_le b)

private def curve (x : ℝ) := crossing (noise x) x

private theorem path : ContinuousOn curve (Set.Icc (0:ℝ) (1/3)) := by
  intro x h
  obtain ⟨r,p⟩ := noiseParam h
  have m := rad h.1
  have j : 0 < 1+x := by linarith [h.1]
  have d := lossPos h
  have k : 0 ≤ extra (noise x) := by
    rcases r.1.eq_or_lt with eq|lt
    · rw [← eq]; norm_num [extra,t]
    · exact (extraPos r lt).le
  have nz : extra (noise x)+2*loss x ≠ 0 := by positivity
  have u : bottom x ≠ 0 := by linarith [base h.1]
  have f : ContinuousAt noise x := by
    unfold noise radius
    unfold radius at m
    fun_prop (disch := positivity)
  have a : ContinuousAt (fun v => extra (noise v)) x := by
    unfold extra t
    fun_prop
  have b : ContinuousAt bottom x := by
    unfold bottom radius
    fun_prop (disch := positivity)
  have l : ContinuousAt loss x := by
    unfold loss top
    fun_prop (disch := first | exact u | positivity)
  apply ContinuousAt.continuousWithinAt
  exact a.div (a.add (continuousAt_const.mul l)) nz

private theorem zero : curve 0 = 0 := by norm_num [curve,crossing,noise,radius,extra,t]
private theorem last : curve (1/3) = lastWeight := by
  have eq : noise (1/3) = 1/2 := by norm_num [noise]
  rw [curve,eq]
  rfl

theorem existsTie (a : 0 < w) (b : w < lastWeight) : ∃ q, tie w q := by
  have k : w ∈ Set.Icc (curve 0) (curve (1/3)) := by rw [zero,last]; exact ⟨a.le,b.le⟩
  obtain ⟨x,v,h⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/3) path k
  obtain ⟨r,p⟩ := noiseParam v
  have lo : 0 < noise x := by
    rcases r.1.eq_or_lt with eq|lt
    · rw [curve,← eq] at h
      norm_num [crossing,extra,t] at h
      linarith
    · exact lt
  have hi : noise x < 1/2 := by
    rcases r.2.eq_or_lt with eq|lt
    · have out := p.2
      rw [eq] at out
      norm_num [t] at out
      have xeq : x=1/3 := by linarith
      rw [xeq,last] at h
      linarith
    · exact lt
  exact ⟨noise x,lo,hi,(order lo hi p (b.trans limit.2)).2.1.mpr h.symm⟩

theorem sides (a : tie w q) (b : w < 1) (l : 0 < v) (r : v < 1/2) :
    (v < q ↔ bestFixed v w < StrategyFrontier.joint v w) ∧
    (q < v ↔ StrategyFrontier.joint v w < bestFixed v w) := by
  have h : Rate q := ⟨a.1.le,a.2.1.le⟩
  have i : Rate v := ⟨l.le,r.le⟩
  obtain ⟨x,p⟩ := existsParam h
  have k := (order a.1 a.2.1 p b).2.1.mp a.2.2
  obtain ⟨y,e⟩ := existsParam i
  rw [(order l r e b).2.2,(order l r e b).1,k]
  rcases lt_trichotomy v q with lt|eq|gt
  · have f := rising i h e p lt
    simp [lt,lt.not_gt,f,f.not_gt]
  · subst v
    have g := (order l r e b).2.1.mp a.2.2
    rw [← g,← k]
    simp
  · have f := rising h i p e gt
    simp [gt,gt.not_gt,f,f.not_gt]

theorem exact (a : 0 < w) (b : w < lastWeight) : ∃! q, tie w q := by
  obtain ⟨q,h⟩ := existsTie a b
  refine ⟨q,h,fun v e => ?_⟩
  obtain ⟨l,r⟩ := sides h (b.trans limit.2) e.1 e.2.1
  exact le_antisymm (not_lt.mp (fun k => e.2.2.not_lt (r.mp k)))
    (not_lt.mp (fun k => e.2.2.not_gt (l.mp k)))

theorem equalWeights : ∃! q, tie (1/2) q := exact (by norm_num) limit.1

#print axioms limit
#print axioms ends
#print axioms nameOnly
#print axioms compareOnly
#print axioms always
#print axioms sides
#print axioms exact
#print axioms equalWeights

end
end SingleCrossing
