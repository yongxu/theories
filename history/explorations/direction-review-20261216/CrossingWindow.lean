import SingleCrossing

/-!
# A rational enclosure of the equal-weight crossover

Use two explicit witnesses for the unknown angle. Every numerical
comparison reduces to arithmetic on rationals with signs checked
before squaring. No floating point maximization or sampling.
-/

namespace CrossingWindow

open NoisyTrials CarrierFrame MeterAngle QuestionThreshold SingleCrossing
open StoredFrontier
noncomputable section

private def test (q x : ℝ) := (t q)^2*((1+x)^2+2*x^3) - (1-3*x)^2
private def side (q x : ℝ) :=
  6 + t q - 2*t q*(1+6*x+3*x^2)/((1+x)*(1-3*x))

variable {x y q : ℝ}

private theorem testLe (a : 0 ≤ x) (b : y < 1/3) (k : x ≤ y) :
    test q x ≤ test q y := by
  have g := pow_le_pow_left₀ a k 3
  have h := pow_le_pow_left₀ (show 0 ≤ 1+x by linarith) (show 1+x ≤ 1+y by linarith) 2
  have i := pow_le_pow_left₀ (show 0 ≤ 1-3*y by linarith)
    (show 1-3*y ≤ 1-3*x by linarith) 2
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith only [g,h]) (sq_nonneg _)) i

private theorem falls (a : 0 ≤ x) (b : y < 1/3) (k : x ≤ y) (h : q < 1/2) :
    side q y ≤ side q x := by
  have g := pow_le_pow_left₀ a k 2
  have n : 0 < t q := by unfold t; linarith
  have l : 0 < 1-3*y := by linarith
  have r : 0 ≤ y := a.trans k
  unfold side
  apply sub_le_sub_left
  apply div_le_div₀
  · positivity
  · exact mul_le_mul_of_nonneg_left (by linarith only [k,g]) (by positivity)
  · positivity
  · linarith only [k,g]

private theorem point (p : param q x) (r : q < 1/2) :
    x < 1/3 ∧ test q x = 0 ∧ 2*loss x - extra q = side q x - Real.sqrt (8+(t q)^2) := by
  have k := rad p.1.1
  have n : 0 < t q := by unfold t; linarith
  have l : 0 < 1-3*x := p.2 ▸ mul_pos n k
  have c : 0 < 1+x := by linarith [p.1.1]
  refine ⟨by linarith,?_,?_⟩
  · unfold test
    rw [← radiusSq p.1.1,← mul_pow,p.2,sub_self]
  · unfold loss top bottom extra side
    rw [← p.2]
    field_simp
    ring

private theorem first (l : 0 < q) (r : q < 1/2) (a : 0 ≤ y) (b : y < 1/3)
    (e : 0 < test q y) (k : 0 < side q y) (f : 8+(t q)^2 < (side q y)^2) :
    bestFixed q (1/2) < StrategyFrontier.joint q (1/2) := by
  have h : Rate q := ⟨l.le,r.le⟩
  obtain ⟨x,p⟩ := existsParam h
  obtain ⟨v,j,m⟩ := point p r
  have yx : x ≤ y := by
    by_contra! w
    exact e.not_ge ((testLe a v w.le).trans_eq j)
  have gt := (Real.sqrt_lt (by positivity) k.le).mpr f
  apply (order l r p (by norm_num : (1:ℝ)/2 < 1)).2.2.mpr
  have u := extraPos h l
  have s := lossPos p.1
  unfold crossing
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [gt,falls p.1.1 b yx r,m]

private theorem second (l : 0 < q) (r : q < 1/2) (a : 0 ≤ y) (b : y < 1/3)
    (e : test q y < 0) (k : 0 < side q y) (f : (side q y)^2 < 8+(t q)^2) :
    StrategyFrontier.joint q (1/2) < bestFixed q (1/2) := by
  have h : Rate q := ⟨l.le,r.le⟩
  obtain ⟨x,p⟩ := existsParam h
  obtain ⟨v,j,m⟩ := point p r
  have yx : y ≤ x := by
    by_contra! w
    exact e.not_ge (j.symm.trans_le (testLe p.1.1 b w.le))
  have gt := (Real.lt_sqrt k.le).mpr f
  apply (order l r p (by norm_num : (1:ℝ)/2 < 1)).1.mpr
  have u := extraPos h l
  have s := lossPos p.1
  unfold crossing
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [gt,falls a v yx r,m]

def lower : ℝ := 39188731454 / 100000000000
def upper : ℝ := 39188731455 / 100000000000

theorem window (h : tie (1/2) q) : lower < q ∧ q < upper := by
  have a := (sides h (by norm_num) (by norm_num [lower] : 0 < lower)
    (by norm_num [lower])).1
  have b := (sides h (by norm_num) (by norm_num [upper] : 0 < upper)
    (by norm_num [upper])).2
  constructor
  · apply a.mpr
    apply first (y := 2429221183365/10000000000000) <;> norm_num [lower,test,side,t]
  · apply b.mpr
    apply second (y := 242922118344/1000000000000) <;> norm_num [upper,test,side,t]

theorem unique : ∃! q, tie (1/2) q ∧ lower < q ∧ q < upper := by
  obtain ⟨v,p,h⟩ := equalWeights
  exact ⟨v,⟨p,window p⟩,fun x e => h x e.1⟩

#print axioms window
#print axioms unique

end
end CrossingWindow
