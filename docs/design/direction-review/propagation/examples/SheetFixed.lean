import SheetSide

/-! When every transverse direction participates, the
stationary light component forces the whole gradient to vanish. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {e a b : V} {p : g.Basis3 e a b} {S m} {A : (S.frame m).Units}

namespace Aligned
variable (d : S.Aligned m p A)
include d

theorem zero (i : x ∈ S.zone) (full : S.Full)
    (h : ∀ᶠ y in 𝓝 x, S.α (A.grad p y) = 0) : A.grad p x = 0 := by
  have j : ∀ᶠ y in 𝓝 x, S.pol (A.grad p y) = 0 := by
    filter_upwards [S.open_zone.mem_nhds i,eventually_eventually_nhds.mpr h] with y t w
    have b := (d.transverse t w).2 S.a
    rw [S.pa] at b
    exact b
  have a : g.tensor S.l (A.grad p x) = 0 := d.longitudinal i h j
  have b : g.tensor S.k (A.grad p x) = 0 := h.self_of_nhds
  apply g.nondegenerate
  intro v
  rw [g.tensor_symm,map_zero,LinearMap.zero_apply,← full v,S.visible_read]
  simp only [α,β,a,b,mul_zero,zero_add,S.h_apply,(d.transverse i h).2]

theorem no_shift (i : x ∈ S.zone) (full : S.Full)
    (h : ∀ᶠ y in 𝓝 x, S.bb m y ≠ S.cross m y) :
    A.grad p x = 0 ∧ ∀ v, A.hess p x v = 0 := by
  have a : ∀ᶠ y in 𝓝 x, S.α (A.grad p y) = 0 := by
    filter_upwards [S.open_zone.mem_nhds i,h] with y r t
    exact (mul_eq_zero.mp (d.obstruction r)).resolve_left (sub_ne_zero.mpr t)
  refine ⟨d.zero i full a,A.stationary p x ?_⟩
  filter_upwards [S.open_zone.mem_nhds i,eventually_eventually_nhds.mpr a] with y r t
  exact d.zero r full t

end Aligned
end Sheet
end
end Radar.Optics
