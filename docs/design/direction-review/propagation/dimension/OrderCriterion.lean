import SpareDirection

/-! In a transverse plane every allowed reorientation preserves the
signed residue. Even a single untracked reflection would erase it. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V}

theorem area_pair (g : Metric V) (a b x : V) (p q r t : ℝ) :
    g.area (p • a + q • b) (r • a + t • b) x = (p*t-q*r) • g.area a b x := by
  simp only [area,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  module

theorem Basis3.plane (p : g.Basis3 e a b) {n : V} (h : g.dot n e = 0) :
    n = g.dot n a • a + g.dot n b • b := by
  have eq := p.covers n
  rw [g.sym e n,h,zero_smul,zero_add,g.sym a n,g.sym b n] at eq
  exact eq

theorem Basis3.reversal (p : g.Basis3 e a b) {n : V}
    (unitN : g.dot n n = 1) (h : g.dot n e = 0) (x : V) :
    g.mirror n (g.area a b x) = - g.area a b (g.mirror n x) := by
  let α := g.dot n a
  let β := g.dot n b
  have eq : n = α • a + β • b := p.plane h
  have length : α^2+β^2 = 1 := by
    have d := congrArg (fun w => g.dot n w) eq
    simp only [map_add,map_smul,smul_eq_mul,unitN] at d
    change 1 = α * α + β * β at d
    linarith
  have u : g.mirror n a = (1-2*α^2) • a + (-(2*α*β)) • b := by
    rw [mirror_apply]
    change a - (2*α) • n = _
    rw [eq]; module
  have v : g.mirror n b = (-(2*β*α)) • a + (1-2*β^2) • b := by
    rw [mirror_apply]
    change b - (2*β) • n = _
    rw [eq]; module
  have det : (1-2*α^2)*(1-2*β^2) - (-(2*α*β))*(-(2*β*α)) = -1 := by linarith
  rw [g.mirror_area unitN,u,v,area_pair,det,neg_one_smul]

theorem Basis3.unchanged (p : g.Basis3 e a b) {R : V →ₗ[ℝ] V}
    (r : g.Turn e R) (x : V) : R (g.area a b x) = g.area a b (R x) := by
  induction r with
  | still => rfl
  | pair _ u v un vn ue ve ih =>
    simp only [LinearMap.comp_apply,ih,p.reversal un ue,map_neg,p.reversal vn ve,neg_neg]

/-- The distinction is macroscopic in units of the normalized test.
It holds for every allowed transverse reorientation, with the same
single test direction b. -/
theorem Basis3.gap (p : g.Basis3 e a b) {R : V →ₗ[ℝ] V} (r : g.Turn e R) :
    ‖R (g.record (1/2) a b b) - g.record (1/2) b a (R b)‖ = 2 := by
  have q : g.area a b b = a := by simp [area,p.bb,p.ab]
  have norm : ‖a‖ = 1 := by
    have d := p.aa
    rw [g.square] at d
    nlinarith [norm_nonneg a]
  have eq : g.record (1/2) a b = g.area a b := by
    funext x
    rw [residue,p.ab]
    norm_num
  rw [g.swap (1/2) a b,eq,← p.unchanged r,q,sub_neg_eq_add,← two_smul ℝ,
    norm_smul,r.length,norm]
  norm_num

theorem three_suffices (h : g.Three) : g.Survives := by
  obtain ⟨e,a,b,p⟩ := h
  have ne : e ≠ 0 := by intro eq; have h := p.ee; simp [eq] at h
  refine ⟨e,a,b,1/2,ne,p.ea,p.eb,by norm_num [Regular,p.aa],by norm_num [Regular,p.bb],?_⟩
  rintro ⟨R,r,t⟩
  have d := p.gap r
  rw [t,sub_self,norm_zero] at d
  norm_num at d

theorem three_iff : g.Survives ↔ g.Three := ⟨forces_three,three_suffices⟩

theorem mirror_erases {u v : V} {s : ℝ} (eu : g.dot e u = 0)
    (h : ¬g.Same e (g.record s u v) (g.record s v u)) :
    ∃ p, g.dot p p = 1 ∧ g.dot p e = 0 ∧ ∀ x,
      g.mirror p (g.record s u v x) = g.record s v u (g.mirror p x) := by
  obtain ⟨x,z⟩ := g.some_area h
  have nz : u ≠ 0 := by
    intro eq
    exact z (by simp [area,eq])
  have q := g.dot_unit nz
  refine ⟨unit u,q,g.unit_normal ((g.sym _ _).trans eu),fun w => ?_⟩
  rw [g.swap s u v,g.residue,g.residue,g.aligned u v w,g.aligned u v]
  simp only [map_smul,turn_over q (g.unit_right (g.ortho q v)),smul_neg]

end
end Radar.Metric
