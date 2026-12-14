import RayErrors

/-! From a calibrated nine-ray error allowance to every normalized
future null vector. The scalar ambiguity drops out exactly. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b : V} {ε : ℝ} (Q : Form (ℝ × V))

theorem unit_bounds {r s t : ℝ} (h : r^2+s^2+t^2=1) :
    |r| ≤ 1 ∧ |s| ≤ 1 ∧ |t| ≤ 1 := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_abs r,sq_abs s,sq_abs t,sq_nonneg r,
    sq_nonneg s,sq_nonneg t]

theorem Basis3.unit_components (p : g.Basis3 e a b) (x : V) (xx : g.dot x x = 1) :
    (g.dot e x)^2 + (g.dot a x)^2 + (g.dot b x)^2 = 1 := by
  have h := congrArg (fun y => g.dot y x) (p.covers x)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,xx] at h
  linarith

theorem Basis3.stable_zero (p : g.Basis3 e a b) (sym : ∀ u v, Q u v = Q v u)
    (clock : Q (1,0) (1,0) = 0) (pos : 0 ≤ ε)
    (samples : ∀ i, |Q (rays e a b i) (rays e a b i)| ≤ ε)
    (x : V) (xx : g.dot x x = 1) : |Q (1,x) (1,x)| ≤ (5 + Real.sqrt 3) * ε := by
  have u := axis_error sym clock e (samples 0) (samples 1)
  have v := axis_error sym clock a (samples 2) (samples 3)
  have w := axis_error sym clock b (samples 4) (samples 5)
  have len := p.unit_components x xx
  obtain ⟨hr,hs,ht⟩ := unit_bounds len
  have est := combine_errors pos len (u.scale hr) (v.scale hs) (w.scale ht)
    (cross_error sym clock u v (samples 6)) (cross_error sym clock u w (samples 7))
    (cross_error sym clock v w (samples 8))
  apply le_trans _ est
  apply le_of_eq
  congr 1
  have expansion : ((1,x) : ℝ × V) = (1,0) + g.dot e x • ((0,e) : ℝ × V) +
      g.dot a x • ((0,a) : ℝ × V) + g.dot b x • ((0,b) : ℝ × V) := by
    simpa only [one_smul] using p.expand_four (1,x)
  conv_lhs => rw [expansion]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    sym (0,e) (1,0),sym (0,a) (1,0),sym (0,b) (1,0),
    sym (0,a) (0,e),sym (0,b) (0,e),sym (0,b) (0,a),clock]
  ring

theorem Basis3.stable (p : g.Basis3 e a b) (sym : ∀ u v, Q u v = Q v u)
    (pos : 0 ≤ ε) (samples : ∀ i, |Q (rays e a b i) (rays e a b i)| ≤ ε)
    (x : V) (xx : g.dot x x = 1) : |Q (1,x) (1,x)| ≤ (5 + Real.sqrt 3) * ε := by
  let A := Q - Q (1,0) (1,0) • g.tensor
  have h : ∀ u v, A u v = A v u := by
    intro u v
    simp only [A,LinearMap.sub_apply,LinearMap.smul_apply,sym u v,g.tensor_symm u v]
  have t : A (1,0) (1,0) = 0 := by simp [A,g.clock_unit]
  have obs (i) : |A (rays e a b i) (rays e a b i)| ≤ ε := by
    simpa [A,(p.lightlike i).2] using samples i
  simpa [A,tensor_apply,xx] using p.stable_zero A h t pos obs x xx

end
end Radar.Metric
