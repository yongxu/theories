import ContactRepair

/-!
The same two-contact output as ContactRepair, read once by a fixed
finite POVM. Only its classical outcome survives until the pair is known.
The decoder may randomize separately for every outcome and pair.
-/
namespace LateRead

open AfterLoss RepairVisit ContactEcho ContactRepair QuantumOperatorLayer
open scoped Matrix
noncomputable section

abbrev Effect := Matrix (Fin 2) (Fin 2) ℂ
structure Fixed (Y : Type) [Fintype Y] where
  E : Y → Effect
  psd : ∀ y, IsPosSemidef (E y)
  total : ∑ y, E y = 1

variable {Y : Type} [Fintype Y]

def mass (E : Effect) (s : BitState) := (E * s.mat).trace.re

def prob (k : ℝ) (E : Effect) (v : Phase) :=
  k * mass E (second (ContactEcho.first v)) +
  (1-k) * mass E (second (replaceBath (ContactEcho.first v)))

def a (E : Effect) := mass E bath
def x (E : Effect) := ((E 0 1).re + (E 1 0).re) / 2
def y (E : Effect) := ((E 1 0).im - (E 0 1).im) / 2
def dot (E : Effect) (v : Phase) := x E * v.x + y E * v.y

theorem bornForm (E : Effect) (v : Phase) :
    mass E (source v) = a E + dot E v := by
  unfold a mass dot x y
  rw [sourceMat]
  norm_num [bath, DensityState.maxMixed, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.one_apply, Fin.sum_univ_two, z, div_eq_mul_inv]
  ring

theorem probForm (k : ℝ) (E : Effect) (v : Phase) :
    prob k E v = a E + k * dot E v := by
  rw [prob, recovered, ContactEcho.erased, bornForm]
  unfold a
  ring

theorem totalMass (M : Fixed Y) (s : BitState) : ∑ o, mass (M.E o) s = 1 := by
  unfold mass
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, M.total, one_mul, s.trace_one]
  rfl

theorem totalProb (M : Fixed Y) (k : ℝ) (v : Phase) :
    ∑ o, prob k (M.E o) v = 1 := by
  simp only [prob, Finset.sum_add_distrib, ← Finset.mul_sum, totalMass]
  ring

theorem nonneg (E : Effect) (pos : IsPosSemidef E) (v : Phase)
    {k : ℝ} (hk : 0 ≤ k) (top : k ≤ 1) : 0 ≤ prob k E v :=
  add_nonneg (mul_nonneg hk (pos.trace_mul_nonneg (second (ContactEcho.first v)).psd))
    (mul_nonneg (sub_nonneg.mpr top)
      (pos.trace_mul_nonneg (second (replaceBath (ContactEcho.first v))).psd))

/-- Support in every equatorial direction, including the zero effect case. -/
theorem support (E : Effect) (pos : IsPosSemidef E) (v : Phase) :
    |dot E v| ≤ a E := by
  have h := pos.trace_mul_nonneg (source v).psd
  have g := pos.trace_mul_nonneg (source (opp v)).psd
  change 0 ≤ mass E (source v) at h
  change 0 ≤ mass E (source (opp v)) at g
  rw [bornForm] at h g
  have opposite : dot E (opp v) = -dot E v := by unfold dot opp; dsimp; ring
  rw [opposite] at g
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def t := Real.sqrt 5 / 5
theorem tsq : t*t = 1/5 := by
  unfold t
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
theorem tpos : 0 ≤ t := by unfold t; positivity
theorem tsmall : t < 1/2 := by nlinarith [tsq]

def far : Phase := ⟨2*t, -t, by nlinarith [tsq]⟩
def other : Phase := ⟨2*t, t, by nlinarith [tsq]⟩
def vertical : Phase := ⟨0, 1, by norm_num⟩
def horizontal : Phase := ⟨1, 0, by norm_num⟩

def port (i : Nat) := mark (alone i)

private theorem diameter (E : Effect) (pos : IsPosSemidef E) :
    |dot E (port 0) - dot E (port 2)| ≤ 4*t*a E ∧
    |dot E (port 0) - dot E (port 3)| ≤ 4*t*a E ∧
    |dot E (port 2) - dot E (port 3)| ≤ 4*t*a E := by
  have circle (u : ℝ) : 4*t * (t*u) = 4/5*u := by
    calc
      _ = 4*(t*t)*u := by ring
      _ = _ := by rw [tsq]; ring
  have h (v : Phase) : |4*t * dot E v| ≤ 4*t*a E := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) tpos)]
    exact mul_le_mul_of_nonneg_left (support E pos v) (mul_nonneg (by norm_num) tpos)
  have u : dot E (port 0) - dot E (port 2) = 4*t * dot E far := by
    norm_num [port, mark, alone, dot, far]
    linarith only [circle (x E), circle (y E)]
  have v : dot E (port 0) - dot E (port 3) = 4*t * dot E other := by
    norm_num [port, mark, alone, dot, other]
    linarith only [circle (x E), circle (y E)]
  have w : dot E (port 2) - dot E (port 3) = 8/5 * dot E vertical := by
    norm_num [port, mark, alone, dot, vertical]
    ring
  rw [u, v, w]
  refine ⟨h _, h _, ?_⟩
  have ht : 8/5 ≤ 4*t := by nlinarith [tsq, tpos]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8/5)]
  exact mul_le_mul ht (support E pos vertical) (abs_nonneg _) (mul_nonneg (by norm_num) tpos)

private theorem threeRange (u v w d : ℝ)
    (uv : |u-v| ≤ d) (uw : |u-w| ≤ d) (vw : |v-w| ≤ d) :
    |u-v| + |u-w| + |v-w| ≤ 2*d := by
  rw [abs_le] at uv uw vw
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem spread (E : Effect) (pos : IsPosSemidef E) {k : ℝ} (hk : 0 ≤ k) :
    |prob k E (port 0) - prob k E (port 2)| +
    |prob k E (port 0) - prob k E (port 3)| +
    |prob k E (port 2) - prob k E (port 3)| ≤ 8*k*t*a E := by
  obtain ⟨u,v,w⟩ := diameter E pos
  have gap (i j : Nat) : |prob k E (port i) - prob k E (port j)| =
      k * |dot E (port i) - dot E (port j)| := by
    rw [probForm, probForm, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hk]
  rw [gap, gap, gap]
  linarith only [mul_le_mul_of_nonneg_left (threeRange _ _ _ _ u v w) hk]

theorem radial (E : Effect) (pos : IsPosSemidef E) :
    Real.sqrt (x E ^ 2 + y E ^ 2) ≤ a E := by
  let r := Real.sqrt (x E ^ 2 + y E ^ 2)
  have sq : r^2 = x E ^ 2 + y E ^ 2 := Real.sq_sqrt (by positivity)
  change r ≤ _
  by_cases h : r = 0
  · rw [h]
    exact pos.trace_mul_nonneg bath.psd
  let v : Phase := ⟨x E/r, y E/r, by
    rw [← pow_two, ← pow_two, div_pow, div_pow, ← add_div, ← sq, div_self (pow_ne_zero 2 h)]⟩
  have e : dot E v = r := by
    change x E * (x E/r) + y E * (y E/r) = r
    field_simp
    nlinarith only [sq]
  exact e ▸ (le_abs_self (dot E v)).trans (support E pos v)

#print axioms radial
#print axioms bornForm
#print axioms probForm
#print axioms support
#print axioms spread
end
end LateRead
