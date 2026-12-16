import CornerStrategies
import LateMeasurement

/-!
# Exact envelope for two preselected preparations

The next reader chooses the measurement after learning which of two
questions to answer. Each carrier is prepared independently from its
true lamp value. The benchmark is the optimum with two classical
readings and a change of preparation after the first reading.
-/

namespace StoredFrontier

open WornPaths Restart ProbeReport AdaptiveTrials GapProbe NoisyTrials
open FixedPair StoredMeasurement CarrierFrame CornerReadout ComparisonOptimum
open CornerStrategies AgreementLimit
open scoped ComplexOrder
noncomputable section

variable {q w : ℝ} {Y : Type} [Fintype Y]

theorem squareBounds (h : Rate q) {a b : Four} (x : near a) (y : near b)
    (sep : Separate a b) (M : POVM Y) (g : Y → Method) (B : POVM Bool) :
    names q a b M g ≤ (1-q)^2 ∧ answers q a b B ≤ TwoQuestions.parity q := by
  constructor
  · simp only [names,CornerStrategies.physical h]
    exact QubitReport.guess h (protocol h M) (AdaptiveTrials.get a)
      (fun _ => AdaptiveTrials.get b) g
  · have calibrated : JointReadout.PhysicalRange (event (B.effect true)) := by
      intro i j
      have t := (protocol h B).total true true i j
      rw [Fintype.sum_bool] at t
      exact ⟨(protocol h B).safe true true i j true, (le_add_of_nonneg_right
        ((protocol h B).safe true true i j false)).trans_eq t⟩
    simp only [answers,CornerStrategies.physical h]
    exact FixedPair.bound x y sep q calibrated

def pin (w i : Word) : ℝ := if w = i then 1 else 0

def basis : POVM Word where
  effect i := project (pin i)
  positive _ := projectPos _
  total := by
    ext i j
    rw [Matrix.sum_apply,Finset.sum_eq_single i]
    · by_cases e : i = j <;> simp [projectEntry,pin,Matrix.one_apply,e]
    · exact fun k _ ne => by simp [projectEntry,pin,ne]
    · simp

def equalPins : POVM Bool where
  effect b := if b then basis.effect (true,true) + basis.effect (false,false)
    else basis.effect (true,false) + basis.effect (false,true)
  positive i := by
    cases i <;> exact (basis.positive _).add (basis.positive _)
  total := by
    rw [Fintype.sum_bool]
    apply Eq.trans _ basis.total
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,if_true,if_false,Bool.false_eq_true]
    abel

private theorem baseRead (h : Rate q) (i j : Word) :
    prob q (basis.effect i) j = bit q j.1 i.1 * bit q j.2 i.2 := by
  have z (u k) : (light q u k)^2 = bit q u k := by
    have p : 0 ≤ bit q u k := by unfold bit; split <;> linarith [h.1,h.2]
    simp [light,vector,QubitReport.ket,Real.sq_sqrt p]
  change bil (project (pin i)) (state q j) (state q j) = _
  rw [projectValue,identity]
  simp [pin,state,tensor,mul_pow,z]

theorem squareOptima (h : Rate q) :
    names q late.first (late.second false) basis usingFixed = (1-q)^2 ∧
    answers q late.first (late.second false) equalPins = TwoQuestions.parity q := by
  have on (j : Word) :
      prob q (equalPins.effect true) j =
      prob q (basis.effect (true,true)) j + prob q (basis.effect (false,false)) j :=
    CarrierFrame.add _ _ _ _
  constructor
  · simp [names,Fintype.sum_prod_type,usingFixed,baseRead h,code,late,AdaptiveTrials.get,bit]
    ring
  · simp [answers,on,baseRead h,code,late,AdaptiveTrials.get,bit,TwoQuestions.parity]
    ring

def full (q w : ℝ) := w*(1-q)^2 + (1-w)*TwoQuestions.parity q
def partialValue (q w : ℝ) := w*bestName (s q) (d q) + (1-w)*height (d q)
def bestFixed (q w : ℝ) := max (full q w) (partialValue q w)

structure Experiment where
  x : Probe
  y : Probe
  first : 0 < x.1
  second : 0 < y.1
  outcomes : Type
  finite : Fintype outcomes
  record : @POVM outcomes finite
  read : outcomes → Method
  compare : POVM Bool

def score (u : Device) (q w : ℝ) (E : Experiment) :=
  let a := column u E.x.1 E.x.2
  let b := column u E.y.1 E.y.2
  w * @names E.outcomes E.finite q a b E.record E.read +
    (1-w) * answers q a b E.compare

variable {u : Device}

theorem upper (start : Ready u false) (h : Rate q) (p : w ∈ Set.Icc (0:ℝ) 1)
    (E : Experiment) : score u q w E ≤ bestFixed q w := by
  letI := E.finite
  have x := SingleGap.neverThird start E.first E.x.2
  have y := SingleGap.neverThird start E.second E.y.2
  by_cases sep : Separate (column u E.x.1 E.x.2) (column u E.y.1 E.y.2)
  · obtain ⟨a,b⟩ := squareBounds h x y sep E.record E.read E.compare
    exact (add_le_add (mul_le_mul_of_nonneg_left a p.1)
      (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr p.2))).trans (le_max_left _ _)
  · have a := nameLimit sep h E.record E.read
    have b := answerLimit x y sep h E.compare
    exact (add_le_add (mul_le_mul_of_nonneg_left a p.1)
      (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr p.2))).trans (le_max_right _ _)

theorem reaches (start : Ready u false) (h : Rate q) (w : ℝ) :
    ∃ E, score u q w E = bestFixed q w := by
  obtain ⟨a,b,c,k⟩ := probes start
  unfold bestFixed
  rcases le_total (partialValue q w) (full q w) with le|le
  · rw [max_eq_left le]
    refine ⟨⟨(2,5),(5,9),by decide,by decide,Word,inferInstance,basis,usingFixed,equalPins⟩,?_⟩
    change w*names q (column u 2 5) (column u 5 9) basis usingFixed +
      (1-w)*answers q (column u 2 5) (column u 5 9) equalPins = _
    rw [a,k]
    exact congrArg₂ (fun m v => w*m+(1-w)*v) (squareOptima h).1 (squareOptima h).2
  · rw [max_eq_right le]
    have special : column u 6 9 = dedicated.first :=
      col start (by decide : 0 < 6) (by decide : 9 ≤ 9)
    obtain ⟨M,B,l,r⟩ := dedicatedOptima h
    refine ⟨⟨(6,9),(3,5),by decide,by decide,Option Bool,inferInstance,M,choose,B⟩,?_⟩
    change w*names q (column u 6 9) (column u 3 5) M choose +
      (1-w)*answers q (column u 6 9) (column u 3 5) B = _
    rw [special,b]
    exact congrArg₂ (fun m v => w*m+(1-w)*v) l r

theorem exact (start : Ready u false) (h : Rate q) (p : w ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (score u q w)) (bestFixed q w) :=
  ⟨reaches start h w,fun _ ⟨E,e⟩ => e ▸ upper start h p E⟩

theorem mixture (start : Ready u false) (h : Rate q) (p : w ∈ Set.Icc (0:ℝ) 1)
    {I : Type} [Fintype I] (coins : Dao.Analysis.Probability.FinDist I) (E : I → Experiment) :
    ∑ i, coins.w i * score u q w (E i) ≤ bestFixed q w := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (upper start h p (E i)) (coins.nonneg i))
  rwa [← Finset.sum_mul,coins.sumEqOne,one_mul] at b

private theorem mean (u : Device) (E : Experiment) :
    score u (1/4) (1/2) E =
      @LateMeasurement.mean E.outcomes E.finite u E.x E.y E.record E.read E.compare := by
  letI := E.finite
  let B := E.compare
  have other (x : Word) : LateMeasurement.kernel (B.effect false) x x =
      1 - prob (1/4) (B.effect true) x := by
    have s := CarrierFrame.add (B.effect true) (B.effect false)
      (state (1/4) x) (state (1/4) x)
    rw [binary B,ComparisonOptimum.norm LateMeasurement.good] at s
    exact eq_sub_of_add_eq' s.symm
  let a := column u E.x.1 E.x.2
  let b := column u E.y.1 E.y.2
  change (1/2)*names (1/4) a b E.record E.read + (1-1/2)*answers (1/4) a b B =
    (names (1/4) a b E.record E.read + LateMeasurement.agreement a b B)/2
  have eq : answers (1/4) a b B = LateMeasurement.agreement a b B := by
    simp only [answers,LateMeasurement.agreement,other]
    rfl
  rw [eq]
  ring

theorem firstWins (start : Ready u false) :
    bestFixed (1/4) (1/2) + 9/2368 ≤ StrategyFrontier.joint (1/4) (1/2) := by
  obtain ⟨E,v⟩ := reaches start LateMeasurement.good (1/2)
  letI := E.finite
  rw [← v,mean,← (StrategyFrontier.endpoints LateMeasurement.good (1/2)).2]
  exact LateMeasurement.result start E.first E.second E.record E.read E.compare

/-- At a higher crossover rate the SAME pair of tasks reverses the
ordering. A feasible angle suffices. The maximum is at least as good. -/
theorem secondWins :
    StrategyFrontier.joint (2/5) (1/2) < bestFixed (2/5) (1/2) := by
  have h : Rate (2/5) := by norm_num [Rate]
  obtain ⟨a,b,e⟩ := params h
  have dd : (d (2/5))^2 = 1/50 := by unfold d t; rw [mul_pow,half]; norm_num
  have ss : (s (2/5))^2 = 24/25 := by linarith only [e,dd]
  have prod : 69/500 < s (2/5)*d (2/5) := by
    have eq : (s (2/5)*d (2/5))^2 = 12/625 := by rw [mul_pow,ss,dd]; norm_num
    nlinarith only [eq,mul_nonneg a b]
  have g : 151/1000 < gain (d (2/5)) := by
    have v := relation (d (2/5))
    rw [dd] at v
    by_contra! bad
    linarith only [v,mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ gain (d (2/5))+131/1000 by linarith only [b,floor (d (2/5))])]
  have y : CornerBound.y (4/5) = 3/5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  have name := nameBound (s (2/5)) (d (2/5)) (show 4/5 ∈ Set.Icc (0:ℝ) 1 by
    constructor <;> norm_num)
  unfold CornerBound.name CornerBound.radial at name
  rw [y] at name
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold StrategyFrontier.joint partialValue height TwoQuestions.middle
    TwoQuestions.direct TwoQuestions.parity
  linarith only [ss,dd,prod,g,name]

#print axioms squareBounds
#print axioms squareOptima
#print axioms exact
#print axioms mixture
#print axioms firstWins
#print axioms secondWins

end
end StoredFrontier
