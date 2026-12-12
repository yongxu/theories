import FixedPair

/-!
# When the chosen pair of lamp readings merges two origins

A fixed pair then misses at least one basis word. Any physical
measurement of the two stored qubits has a strict deficit in guessing
the full mechanism, compared with the two-query bound. We require
nonnegativity on two more families of rank-one product inputs.
All quantities are for independent pure carriers with the same q.
-/

namespace MissingCorner

open GapProbe AdaptiveTrials NoisyTrials ProbeReport QubitReport FixedPair

noncomputable section

def tilt (q : ℝ) (x : Bool) : Op :=
  (2:ℝ) • rho q x + (2*q) • basis (!x) - (1-q) • basis x

def amp (q : ℝ) (x i : Bool) : ℂ :=
  if i = x then (Real.sqrt (1-q) : ℂ) else 2 * (Real.sqrt q : ℂ)

variable {q : ℝ}

theorem rankOne (h : Rate q) (x : Bool) :
    tilt q x = Matrix.vecMulVec (amp q x) (star (amp q x)) := by
  have l : 0 ≤ 1-q := by linarith [h.2]
  have a : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = q := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt h.1]
  have b : (Real.sqrt (1-q) : ℂ) * (Real.sqrt (1-q) : ℂ) = 1-q := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt l]
    simp
  have two : starRingEnd ℂ (2:ℂ) = 2 := by
    rw [show (2:ℂ) = 1+1 by ring,map_add,map_one]
  ext i j
  cases x <;> cases i <;> cases j <;>
    norm_num [tilt,amp,rho,bit,basis,Matrix.vecMulVec,Real.sqrt_mul l,two] <;>
    first | ring1 | (linear_combination -4*a) | (linear_combination -b)

/-- A genuine effect is nonnegative on these products, including
unnormalized vectors by homogeneity. -/
def extra (q : ℝ) (e : Event) := ∀ x y,
  0 ≤ e (tilt q x) (basis y) ∧ 0 ≤ e (basis x) (tilt q y)

private theorem charge {a b c : ℝ} (h : Rate q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ 2*a + 2*q*b - (1-q)*c) :
    (1-2*q)^2/2 * c ≤ (1-2*q)*a + (1-2*q)^2*b := by
  have l : 0 ≤ 1-2*q := by linarith [h.2]
  apply le_of_mul_le_mul_left _ (show 0 < 1-q by linarith [h.2])
  linarith only [mul_nonneg (sq_nonneg (1-2*q)) hc,
    mul_nonneg (mul_nonneg h.1 l) ha,
    mul_nonneg (mul_nonneg (sq_nonneg (1-2*q)) l) hb]

variable {Y : Type} [Fintype Y]

private theorem one (h : Rate q) (z : Protocol q Y) (i : Y) (more : extra q (z.event i))
    (x y j k : Bool) (ne : (x,y) ≠ (j,k)) :
    z.event i (rho q x) (rho q y) + (1-2*q)^2/2 * z.event i (basis j) (basis k) ≤
      z.event i (cover q) (cover q) := by
  have l : 0 ≤ 1-2*q := by linarith [h.2]
  have m : 0 ≤ z.event i (rho q x) (basis (!y)) := z.safe false true _ _ i
  have n : 0 ≤ z.event i (basis (!x)) (rho q y) := z.safe true false _ _ i
  have b : 0 ≤ z.event i (basis (!x)) (basis (!y)) := z.safe true true _ _ i
  have t := (more x (!y)).1
  have s := (more (!x) y).2
  simp only [tilt,map_add,map_sub,map_smul,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul] at t s
  have a := charge h m b t
  have c := charge h n b s
  rw [decompose _ _ x y]
  have either (x j : Bool) : j = x ∨ j = !x := by cases x <;> cases j <;> decide
  rcases either x j with rfl|rfl <;> rcases either y k with rfl|rfl
  · exact False.elim (ne rfl)
  · linarith only [a,mul_nonneg l n]
  · linarith only [c,mul_nonneg l m]
  · linarith only [mul_nonneg l n,mul_nonneg l m,mul_nonneg (sq_nonneg (1-2*q)) b]

def identify (q : ℝ) (z : Protocol q Y) (a b : Four) (d : Y → Method) :=
  (∑ i, z.event i (rho q (get a (d i))) (rho q (get b (d i))))/4

theorem deficit (h : Rate q) (z : Protocol q Y) (more : ∀ i, extra q (z.event i))
    {a b : Four} (miss : ¬ Separate a b) (d : Y → Method) :
    identify q z a b d ≤ (1-q)^2-(1-2*q)^2/8 := by
  obtain ⟨⟨j,k⟩,bad⟩ := missing miss
  have step := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    one h z i (more i) _ _ _ _ (bad (d i)))
  have calibrate : ∑ i, z.event i (basis j) (basis k) = 1 := z.total true true j k
  rw [Finset.sum_add_distrib,← Finset.mul_sum,calibrate,coverTotal] at step
  unfold identify
  linarith only [step]

theorem tradeoff (lo : 0 < q) (hi : q < 1/2) (z : Protocol q Y) (more : ∀ i, extra q (z.event i))
    {a b : Four} (x : AgreementLimit.near a) (y : AgreementLimit.near b)
    (d : Y → Method) {e : Event} (ok : JointReadout.PhysicalRange e) :
    identify q z a b d < (1-q)^2 ∨ rate q e a b ≤ TwoQuestions.parity q := by
  by_cases sep : Separate a b
  · exact Or.inr (FixedPair.bound x y sep q ok)
  · exact Or.inl ((deficit ⟨lo.le,hi.le⟩ z more sep d).trans_lt
      (sub_lt_self _ (by have : 0 < 1-2*q := by linarith
                         positivity)))

#print axioms rankOne
#print axioms deficit
#print axioms tradeoff

end
end MissingCorner
