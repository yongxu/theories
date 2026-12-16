import Tangent

/-! The first-order displacements span the measured directions iff
the round-trip norm comes from an inner product (converse in Boosts).
Here is the forward implication, without a finite-dimension assumption. -/
namespace Radar
noncomputable section
open Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem dual_shear (h : Mobile V) (v : V) :
    ∃ a : V →ₗ[ℝ] ℝ, ∀ x : V, ∀ f, Touches f x → a x = ‖x‖ * f v := by
  have hv : v ∈ Submodule.span ℝ (range (Motion.drift (V := V))) := by rw [h]; trivial
  induction hv using Submodule.span_induction with
  | mem v e =>
    obtain ⟨m,rfl⟩ := e
    exact ⟨m.shear,fun _ _ b => m.reciprocity b⟩
  | zero => exact ⟨0,fun _ _ _ => by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨a,u⟩ := ix
    obtain ⟨b,w⟩ := iy
    refine ⟨a+b,?_⟩
    intro z f e
    rw [LinearMap.add_apply,u z f e,w z f e,map_add,mul_add]
  | smul t x _ ih =>
    obtain ⟨a,u⟩ := ih
    refine ⟨t • a,?_⟩
    intro z f e
    rw [LinearMap.smul_apply,u z f e,map_smul,smul_eq_mul,smul_eq_mul]
    ring

/-- An exposed corner already excludes a family spanning all drifts. -/
theorem no_corner (h : Mobile V) {x : V} (ne : x ≠ 0) {a b : V →L[ℝ] ℝ}
    (p : Touches a x) (q : Touches b x) : a = b := by
  ext v
  obtain ⟨_,f⟩ := dual_shear h v
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr ne) ((f x a p).symm.trans (f x b q))

structure Metric (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  sym : ∀ x y, dot x y = dot y x
  square : ∀ x, dot x x = ‖x‖^2

theorem produces_metric (h : Mobile V) : Nonempty (Metric V) := by
  choose a ha using dual_shear h
  let b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := by
        intro x y
        ext z
        obtain ⟨f,p⟩ := supporting z
        rw [LinearMap.add_apply,ha _ _ _ p,ha _ _ _ p,ha _ _ _ p,map_add,mul_add]
      map_smul' := by
        intro c x
        ext z
        obtain ⟨f,p⟩ := supporting z
        simp only [RingHom.id_apply,LinearMap.smul_apply,ha _ _ _ p,map_smul,smul_eq_mul]
        ring }
  have diag (x : V) : b x x = ‖x‖^2 := by
    obtain ⟨f,p⟩ := supporting x
    change a x x = _
    rw [ha _ _ _ p,p.2,sq]
  refine ⟨⟨(1/2:ℝ) • (b + b.flip),?_,?_⟩⟩
  · intro x y
    simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.flip_apply,smul_eq_mul]
    ring
  · intro x
    simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.flip_apply,smul_eq_mul,diag]
    ring

namespace Metric
variable (g : Metric V)

include g in
theorem parallelogram (x y : V) : ‖x+y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2) := by
  simp only [← g.square,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  ring

theorem polar (x y : V) : 2 * g.dot x y = ‖x+y‖^2 - ‖x‖^2 - ‖y‖^2 := by
  simp only [← g.square,map_add,LinearMap.add_apply,g.sym y x]
  ring

theorem determined (k : Metric V) : g.dot = k.dot := by
  ext x y
  linarith [g.polar x y,k.polar x y]

def lorentz (a b : ℝ × V) := a.1*b.1 - g.dot a.2 b.2

theorem future_iff (z : ℝ × V) :
    Future z ↔ 0 ≤ z.1 ∧ 0 ≤ g.lorentz z z := by
  rw [Future,lorentz,g.square]
  have h := norm_nonneg z.2
  constructor
  · intro p
    exact ⟨h.trans p,by nlinarith⟩
  · rintro ⟨p,q⟩
    nlinarith

theorem spatial (x : V) (h : x ≠ 0) : g.lorentz (0,x) (0,x) < 0 := by
  simp only [lorentz,g.square,zero_mul,zero_sub,neg_lt_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

end Metric
end
end Radar
