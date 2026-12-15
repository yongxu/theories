import TwoSidedCuts

/-! Select an affine simplex by a ball with strict inequalities.
The spatial basis need not be orthogonal. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

def sites (B : Basis I ℝ V) : Option I → V
  | none => 0
  | some i => B i

theorem pair_injective : Function.Injective g.dot := by
  intro x y e
  have q : g.dot (x-y) = 0 := by rw [map_sub,e,sub_self]
  have r := g.square (x-y)
  rw [q,LinearMap.zero_apply] at r
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

variable [FiniteDimensional ℝ V] [Fintype I] (B : Basis I ℝ V)

theorem prescribe (b : I → ℝ) : ∃ y, ∀ i, g.dot y (B i) = b i := by
  let T : V →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => g.dot (B i)
  have a (x : V) (i : I) : T x i = g.dot x (B i) := g.sym (B i) x
  have t : Function.Injective T := by
    intro x y j
    apply pair_injective g
    apply B.ext
    intro i
    rw [← a,← a,j]
  have d : finrank ℝ V = finrank ℝ (I → ℝ) := by
    rw [finrank_pi,finrank_eq_card_basis B]
  obtain ⟨y,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp t b
  exact ⟨y,fun i => (a y i).symm.trans (congrFun e i)⟩

include g in
theorem margins (b : Option I → ℝ) :
    ∃ y : V, ∀ i, ‖y - sites B i‖^2 + b i = ‖y‖^2 + b none := by
  obtain ⟨y,t⟩ := prescribe g B fun i => (‖B i‖^2 + b (some i) - b none)/2
  refine ⟨y,?_⟩
  rintro (_|i)
  · simp [sites]
  simp only [sites,← g.square,map_sub,LinearMap.sub_apply,g.sym (B i) y]
  have a := t i
  rw [← g.square] at a
  linarith

end
end Radar.CausalCuts
