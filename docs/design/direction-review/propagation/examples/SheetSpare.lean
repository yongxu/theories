import SheetTides

/-! An additional unit spatial direction has zero expansion and
gives a null direction outside the image of the shared laboratory. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Axes
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {h : Metric U}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Metric Z}
  (X : Axes g) (Y : Axes h) (L : Axes f)

open Metric Module

theorem available (g : Metric V) (n : 3 ≤ finrank ℝ V) : Nonempty (Axes g) := by
  haveI : Module.Finite ℝ V := finite_of_finrank_pos (by omega : 0 < finrank ℝ V)
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let e := Metric.unit x
  obtain ⟨y,hy,ey⟩ := Metric.missing (g.dot e) (by rw [finrank_self];omega)
  let u := Metric.unit y
  obtain ⟨z,hz,t⟩ := Metric.missing ((g.dot e).prod (g.dot u))
    (by rw [finrank_prod,finrank_self];omega)
  exact ⟨e,u,Metric.unit z,g.dot_unit hx,g.dot_unit hy,g.dot_unit hz,g.unit_right ey,
    g.unit_right (congrArg Prod.fst t),g.unit_right (congrArg Prod.snd t)⟩

def Normal (d : U) := h.dot d d = 1 ∧ h.dot Y.e d = 0 ∧ h.dot Y.a d = 0 ∧ h.dot Y.b d = 0

theorem spare (n : 3 < finrank ℝ U) : ∃ d, Y.Normal d := by
  obtain ⟨d,t,p⟩ := Metric.missing (h.coords Y.e Y.a Y.b)
    (by simpa [finrank_prod] using n)
  exact ⟨Metric.unit d,h.dot_unit t,h.unit_right (congrArg Prod.fst p),
    h.unit_right (congrArg (fun a => a.2.1) p),h.unit_right (congrArg (fun a => a.2.2) p)⟩

variable {d : U}

theorem unseen (p : Y.Normal d) (v : W) :
    h.tensor (X.send Y v) (0,d) = 0 := by
  rw [X.paired Y]
  have z : Y.send X (0,d) = 0 := by
    change ((0:ℝ),Y.space X d) = (0,0)
    simp [space,p.2.1,p.2.2.1,p.2.2.2]
  rw [z,map_zero]

theorem extra (p : Y.Normal d) :
    h.tensor (1,d) (1,d) = 0 ∧ Future (1,d) ∧ (1,d) ∉ Set.range (X.send Y) := by
  have n : h.tensor (1,d) (1,d) = 0 := by simp [Metric.tensor_apply,p.1]
  refine ⟨n,(h.future_iff _).mpr ⟨zero_le_one,n.ge⟩,?_⟩
  rintro ⟨v,e⟩
  have z := X.unseen Y p v
  rw [e,Metric.tensor_apply,p.1] at z
  norm_num at z

theorem fixed (p : Y.Normal d) (m : Potential) (x : ℝ × U) :
    Y.patch.α (0,d) = 0 ∧ Y.patch.β (0,d) = 0 ∧ Y.patch.L m x (0,d) = 0 := by
  have a : Y.patch.α (0,d) = 0 := by simp [Sheet.α,patch,Sheet.two,Metric.tensor_apply,p.2.1]
  have b : Y.patch.β (0,d) = 0 := by
    simp [Sheet.β,patch,Sheet.two,opposite,Metric.tensor_apply,p.2.1]
  have r : Y.patch.P (0,d) = 0 := by
    simp [patch,Sheet.two,Sheet.plane_apply,Metric.tensor_apply,p.2.2.1,p.2.2.2]
  exact ⟨a,b,by simp [Sheet.L_apply,a,r]⟩

end Axes
end
end Radar.Optics
