import NineRays

/-! Explicit worst-case propagation of absolute errors for the nine
chosen probes. No error bound on the unseen clock component is needed. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : Form (ℝ × V)} {ε : ℝ}

def BoundedAxis (Q : Form (ℝ × V)) (x : V) (ε : ℝ) :=
  |Q (0,x) (0,x)| + 2*|Q (1,0) (0,x)| ≤ ε

theorem axis_error (sym : ∀ z w, Q z w = Q w z) (t : Q (1,0) (1,0) = 0) (x : V)
    (f : |Q (1,x) (1,x)| ≤ ε) (r : |Q (1,-x) (1,-x)| ≤ ε) :
    BoundedAxis Q x ε := by
  rw [show ((1,x):ℝ × V) = (1,0)+(0,x) by simp] at f
  rw [show ((1,-x):ℝ × V) = (1,0)-(0,x) by simp] at r
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
    sym (0,x) (1,0),t,abs_le] at f r
  unfold BoundedAxis
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem cross_error (sym : ∀ z w, Q z w = Q w z) (t : Q (1,0) (1,0) = 0)
    {x y : V} (u : BoundedAxis Q x ε) (v : BoundedAxis Q y ε)
    (s : |Q (1,mix x y) (1,mix x y)| ≤ ε) : |Q (0,x) (0,y)| ≤ 5/2*ε := by
  have id : ((1,mix x y) : ℝ × V) = (1,0) + (3/5:ℝ) • ((0,x) : ℝ × V) +
      (4/5:ℝ) • ((0,y) : ℝ × V) := by ext <;> simp [mix]
  rw [id] at s
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    sym (0,x) (1,0),sym (0,y) (1,0),sym (0,y) (0,x),t,abs_le] at s
  have bound (z : V) (p : BoundedAxis Q z ε) (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) :
      |r*Q (0,z) (0,z) + 2*Q (1,0) (0,z)| ≤ ε := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg lo,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hi) _).trans p
  have a := abs_le.mp (bound x u (3/5) (by norm_num) (by norm_num))
  have b := abs_le.mp (bound y v (4/5) (by norm_num) (by norm_num))
  rw [abs_le]
  constructor <;> linarith

theorem BoundedAxis.scale {x : V} (u : BoundedAxis Q x ε) {r : ℝ} (h : |r| ≤ 1) :
    |r^2 * Q (0,x) (0,x) + 2*r * Q (1,0) (0,x)| ≤ |r| * ε := by
  rw [show r^2 * Q (0,x) (0,x) + 2*r * Q (1,0) (0,x) =
    r * (r * Q (0,x) (0,x) + 2*Q (1,0) (0,x)) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) h) _).trans u

theorem combine_errors {r s t x y z xy xz yz : ℝ} (p : 0 ≤ ε)
    (unit : r^2+s^2+t^2=1)
    (hx : |x| ≤ |r| * ε) (hy : |y| ≤ |s| * ε) (hz : |z| ≤ |t| * ε)
    (a : |xy| ≤ 5/2*ε) (b : |xz| ≤ 5/2*ε) (c : |yz| ≤ 5/2*ε) :
    |x+y+z+2*r*s*xy+2*r*t*xz+2*s*t*yz| ≤ (5+Real.sqrt 3)*ε := by
  have h (u v w : ℝ) (d : |w| ≤ 5/2*ε) : |2*u*v*w| ≤ 5*|u| * |v| * ε := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have q := mul_le_mul_of_nonneg_left d (show 0 ≤ 2*|u| * |v| by positivity)
    linarith
  have q := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hx hy) hz)
    (h r s xy a)) (h r t xz b)) (h s t yz c))
  have joint : |r| * |s| + |r| * |t| + |s| * |t| ≤ 1 := by
    nlinarith [sq_abs r,sq_abs s,sq_abs t,sq_nonneg (|r|-|s|),sq_nonneg (|r|-|t|),
      sq_nonneg (|s|-|t|)]
  have l : |r|+|s|+|t| ≤ Real.sqrt 3 := by
    nlinarith [sq_abs r,sq_abs s,sq_abs t,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sqrt_nonneg 3]
  have triangle (u v : ℝ) : |u+v| ≤ |u|+|v| := abs_add_le _ _
  have sum : |x+y+z+2*r*s*xy+2*r*t*xz+2*s*t*yz| ≤
      |x|+|y|+|z|+|2*r*s*xy|+|2*r*t*xz|+|2*s*t*yz| := by
    linarith [triangle x y,triangle (x+y) z,triangle (x+y+z) (2*r*s*xy),
      triangle (x+y+z+2*r*s*xy) (2*r*t*xz),triangle (x+y+z+2*r*s*xy+2*r*t*xz) (2*s*t*yz)]
  apply sum.trans
  apply q.trans
  linarith [mul_le_mul_of_nonneg_right joint p,mul_le_mul_of_nonneg_right l p]

end
end Radar.Metric
