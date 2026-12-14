import ResponsePolynomial

/-! Two initial arrays differing only by a row scaling. The two trajectories
recompute their own responses. No further rows are edited. -/
namespace Pulse
open Polynomial Matrix Finset Return
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def factor (k : I) (s : ℝ) (i : I) := if i = k then s else 1

def scale (B : Matrix I J ℝ) (k : I) (s : ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => factor k s i * B i j

omit [Fintype I] in
theorem scaled (B : Matrix I J ℝ) (k : I) (s : ℝ) (i l : I) :
    response (scale B k s) i l = factor k s i * factor k s l * response B i l := by
  rw [entry,entry,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [scale,of_apply]
  ring

variable {B : Matrix I J ℝ} {i k l : I} {m : ℕ}

theorem back (off : Beyond B (m+1) i k) (e : response B i l ≠ 0) :
    Beyond B m l k := by
  intro q h r
  by_cases eq : i = l
  · subst l
    exact off q (by omega) r
  have edge : Route B 1 i l := ⟨i,rfl,(acts_iff B eq).mpr e⟩
  exact off (1+q) (by omega) (cut_route.mpr ⟨l,edge,r⟩)

theorem power_zero (off : Beyond B (m+1) i k) : (response B ^ m) i k = 0 := by
  induction m generalizing i with
  | zero =>
    have ne : i ≠ k := off 0 (by decide)
    simp [ne]
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply sum_eq_zero
    intro l _
    by_cases e : response B i l = 0
    · exact mul_eq_zero_of_left e _
    · exact mul_eq_zero_of_right _ (ih (back off e))

/-- The extra factor at the receiving row makes the zero-step case exact.
At positive distance the factor is one. -/
theorem power_edge (off : Beyond B m i k) (s : ℝ) (j : J) :
    (response B ^ m * B) i j - factor k s i *
      (response (scale B k s) ^ m * scale B k s) i j =
    (1 - s^2) * (response B ^ m) i k * B k j := by
  induction m generalizing i with
  | zero =>
    by_cases eq : i = k
    · subst i
      simp [factor,scale]
      ring
    · simp [scale,factor,eq]
  | succ m ih =>
    have ne : i ≠ k := off 0 (by omega)
    have h : factor k s i = 1 := if_neg ne
    rw [h,one_mul,pow_succ',pow_succ',Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib,
      Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro l _
    rw [scaled,h,one_mul]
    by_cases e : response B i l = 0
    · simp [e]
    · have u := ih (back off e)
      rw [mul_comm (factor k s l),mul_assoc (response B i l),← mul_sub,u]
      ring

/-- The complete leading term, with no sign hypothesis. The same formula
gives zero if even a shortest route of this length is missing. -/
theorem edge (p : ℝ[X]) (ne : i ≠ k) (off : Beyond B p.natDegree i k)
    (s : ℝ) (j : J) :
    run p B i j - run p (scale B k s) i j =
    (1 - s^2) * p.leadingCoeff * (response B ^ p.natDegree) i k * B k j := by
  have h : factor k s i = 1 := if_neg ne
  simp only [run, aeval_eq_sum_range,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← sum_sub_distrib,sum_range_succ]
  have low (m : ℕ) (hm : m ∈ range p.natDegree) :
      p.coeff m * (response B ^ m * B) i j -
      p.coeff m * (response (scale B k s) ^ m * scale B k s) i j = 0 := by
    have g := mem_range.mp hm
    have u := power_edge (B := B) (m := m) (i := i) (k := k)
      (fun q lt => off q (by omega)) s j
    rw [h,one_mul,power_zero (B := B) (m := m) (i := i) (k := k)
      (fun q lt => off q (by omega)),mul_zero,zero_mul] at u
    rw [← mul_sub,u,mul_zero]
  have top := power_edge off s j
  rw [h,one_mul] at top
  rw [sum_eq_zero low,zero_add,← mul_sub,top,coeff_natDegree]
  ring

theorem outer_eq (p : ℝ[X]) (off : Beyond B (p.natDegree+1) i k)
    (s : ℝ) (j : J) : run p B i j = run p (scale B k s) i j := by
  have ne : i ≠ k := off 0 (by omega)
  apply sub_eq_zero.mp
  rw [edge p ne (fun q lt => off q (by omega)),power_zero off,mul_zero,zero_mul]

theorem powers_front (pos : ∀ a b, 0 ≤ response B a b) (n : ℕ) :
    Front B n (response B ^ n) := by
  induction n with
  | zero =>
    intro i k _
    by_cases eq : i = k <;> simp [Route,eq]
  | succ n ih =>
    rw [pow_succ]
    exact ih.product (initial_front pos)

theorem edge_ne (p : ℝ[X]) (hp : p ≠ 0)
    (pos : ∀ a b, 0 ≤ response B a b) (ne : i ≠ k)
    (off : Beyond B p.natDegree i k) (way : Route B p.natDegree i k)
    {s : ℝ} (hs : s^2 ≠ 1) :
    ∃ j, run p B i j ≠ run p (scale B k s) i j := by
  have path := ((powers_front pos _ i k off).2.mpr way)
  have nz : ∃ j, B k j ≠ 0 := by
    by_contra! zero
    have d : 0 < p.natDegree := Nat.pos_of_ne_zero (by
      intro e; rw [e] at way; exact ne way)
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
    rw [hm,pow_succ,Matrix.mul_apply] at path
    apply path
    exact sum_eq_zero fun l _ => by simp [entry,zero]
  obtain ⟨j,nj⟩ := nz
  refine ⟨j, sub_ne_zero.mp ?_⟩
  rw [edge p ne off]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs.symm)
    (leadingCoeff_ne_zero.mpr hp)) path) nj

end
end Pulse
