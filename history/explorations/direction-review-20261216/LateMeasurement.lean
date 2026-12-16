import StoredMeasurement

/-!
# A reader who can postpone the choice of physical measurement

The identification measurement has any finite outcome set, with
arbitrary decoding. For the yes/no question group the outcomes by
the actual answer. Both POVMs are on the same two stored qubits.
The independent coin picks just one of the two questions.
-/

namespace LateMeasurement

open WornPaths Restart AdaptiveTrials GapProbe ProbeReport
open NoisyTrials FixedPair MissingCorner DelayedChoice StoredMeasurement
open scoped ComplexOrder

noncomputable section

private def mix (x y z : Vec) (a b c : ℝ) : Vec := fun i => a*x i+b*y i+c*z i

private theorem expand (A : Operator) (x y z u : Vec) (a b c : ℝ) :
    bil A (mix x y z a b c) u = a*bil A x u + b*bil A y u + c*bil A z u := by
  simp only [bil,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  unfold mix
  ring

def kernel (A : Operator) (x y : Word) := bil A (amplitude x) (amplitude y)

private theorem quadratic {A : Operator} (h : A.PosSemidef) (x y z : Word) (a b c : ℝ) :
    let u := mix (amplitude x) (amplitude y) (amplitude z) a b c
    form (kernel A) x y z a b c = bil A u u := by
  intro u
  unfold u
  rw [expand,symmetric h (amplitude x),symmetric h (amplitude y),symmetric h (amplitude z),
    expand,expand,expand]
  unfold form kernel
  rw [symmetric h (amplitude y) (amplitude x),symmetric h (amplitude z) (amplitude x),
    symmetric h (amplitude z) (amplitude y)]
  ring

private theorem kernelId : kernel 1 = gram := by
  funext x y
  unfold kernel
  rw [identity,DelayedChoice.product]

theorem good : Rate (1/4) := by unfold Rate; norm_num

theorem expected (A : Operator) (w : Word) :
    valueAt (1/4) (event A) w = kernel A w w := by
  have e (i : Bool) : QubitReport.rho (1/4) i = outer (vector (1/4) false i) :=
    realInput good false i
  unfold valueAt
  rw [e,e,productRule]
  rfl

private theorem binary (N : POVM Bool) (x : Vec) :
    bil (N.effect true) x x + bil (N.effect false) x x = bil 1 x x := by
  simpa only [Fintype.sum_bool] using total N x x

theorem calibration (N : POVM Bool) : JointReadout.PhysicalRange (event (N.effect true)) := by
  intro x y
  let p := protocol good N
  have eq := p.total true true x y
  rw [Fintype.sum_bool] at eq
  exact ⟨p.safe true true x y true,
    (le_add_of_nonneg_right (p.safe true true x y false)).trans_eq eq⟩

def fromComparison (N : POVM Bool) : Test (event (N.effect true)) where
  K := kernel (N.effect false)
  diag x := by
    rw [expected]
    have t := binary N (amplitude x)
    change kernel (N.effect true) x x + kernel (N.effect false) x x = kernel 1 x x at t
    rw [kernelId] at t
    have a : gram x x = 1 := by simp [gram,DelayedChoice.overlap]
    linarith only [a,t]
  positive x y z a b c := by
    rw [quadratic (N.positive false)]
    exact positive (N.positive false) _
  below x y z a b c := by
    rw [← kernelId,quadratic (N.positive false),quadratic Matrix.PosSemidef.one]
    exact (le_add_of_nonneg_left (positive (N.positive true) _)).trans_eq (binary N _)

variable {Y : Type} [Fintype Y]

def name (a b : Four) (M : POVM Y) (d : Y → Method) :=
  (∑ i, kernel (M.effect i) (code a b (d i)) (code a b (d i)))/4

def agreement (a b : Four) (N : POVM Bool) :=
  let v := fun m => code a b m
  let p := fun ans m => kernel (N.effect ans) (v m) (v m)
  (p true .reverse + p true .pass + p false .delay + p false .hold)/4

theorem result {u : Device} (start : Ready u false) {x y : Probe}
    (a : 0 < x.1) (b : 0 < y.1) (M : POVM Y) (d : Y → Method) (N : POVM Bool) :
    let l := column u x.1 x.2
    let r := column u y.1 y.2
    (name l r M d + agreement l r N)/2 + 9/2368 ≤
      StrategyFrontier.scoreAt (1/4) (1/2) responsive usingFeedback := by
  have iden (l r : Four) : name l r M d = identify (1/4) (protocol good M) l r d := by
    unfold name identify
    exact congrArg (· / 4) (Finset.sum_congr rfl (fun i _ =>
      (expected (M.effect i) (code l r (d i))).symm))
  have ans (l r : Four) : agreement l r N = rate (1/4) (event (N.effect true)) l r := by
    simp only [agreement,rate,expected]
    have pair (w : Word) : kernel (N.effect false) w w = 1-kernel (N.effect true) w w := by
      rw [← expected (N.effect true)]
      exact (fromComparison N).diag w
    rw [pair,pair]
  dsimp only
  rw [iden,ans]
  exact DelayedChoice.physical start a b (protocol good M) (more good M) d
    (calibration N) (fromComparison N)

def mean (u : Device) (x y : Probe) (M : POVM Y) (d : Y → Method) (N : POVM Bool) :=
  let l := column u x.1 x.2
  let r := column u y.1 y.2
  (name l r M d + agreement l r N)/2

/-- Even when the reader keeps the index of an independent draw and
may choose both measurements as a function of that index. -/
theorem mixture {u : Device} (start : Ready u false) {I : Type} [Fintype I]
    (coins : Dao.Analysis.Probability.FinDist I) (x y : I → Probe)
    (a : ∀ i, 0 < (x i).1) (b : ∀ i, 0 < (y i).1)
    (M : I → POVM Y) (d : I → Y → Method) (N : I → POVM Bool) :
    (∑ i, coins.w i * mean u (x i) (y i) (M i) (d i) (N i)) + 9/2368 ≤
      StrategyFrontier.scoreAt (1/4) (1/2) responsive usingFeedback := by
  let score := StrategyFrontier.scoreAt (1/4) (1/2) responsive usingFeedback
  have per (i : I) : coins.w i * mean u (x i) (y i) (M i) (d i) (N i) ≤
      coins.w i * (score - 9/2368) := by
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr
      (result start (a i) (b i) (M i) (d i) (N i))) (coins.nonneg i)
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
  rw [← Finset.sum_mul,coins.sumEqOne,one_mul] at s
  exact le_sub_iff_add_le.mp s

#print axioms mixture
#print axioms expected
#print axioms calibration
#print axioms fromComparison
#print axioms result

end
end LateMeasurement
