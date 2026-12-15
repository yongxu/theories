import FiniteCounts

/-! A basis from actual stations. For a valid serial
counter we need only a resting tick and the minimum deadlines
at these stations to predict every feasible reading. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

open Module
local notation "W" => (ℝ × V)
local notation "N" => (Module.finrank ℝ V)
variable {w f : ℕ → G → ℝ}

structure Stations (a : G →+ V) where
  site : Fin N → G
  axes : Module.Basis (Fin N) ℝ V
  measured : ∀ i, axes i = a (site i)

theorem Coordinates.stations [FiniteDimensional ℝ V] (r : D.Coordinates a) :
    Nonempty (Stations a) := by
  have e : finrank ℝ (Submodule.span ℝ (range a)) = N := by
    rw [r.full,finrank_top]
  have u := Submodule.exists_fun_fin_finrank_span_eq ℝ (range a)
  rw [e,r.full] at u
  obtain ⟨v,m,s,i⟩ := u
  choose b t using m
  exact ⟨b,Module.Basis.mk i s.ge,fun j => by rw [Basis.coe_mk]; exact (t j).symm⟩

namespace Stations

def tilt (B : Stations a) (D : Travel G) (w f : ℕ → G → ℝ) : V →ₗ[ℝ] ℝ :=
  B.axes.constr ℝ fun i => f (D.ticks (B.site i)) (B.site i) -
    w (D.ticks (B.site i)) (B.site i) * f 1 0

theorem tilt_at (B : Stations a) (D : Travel G) (w f : ℕ → G → ℝ) (i) :
    B.tilt D w f (B.axes i) = f (D.ticks (B.site i)) (B.site i) -
      w (D.ticks (B.site i)) (B.site i) * f 1 0 := by
  rw [tilt,Basis.constr_basis]

end Stations

theorem Counter.predict (h : D.Counter w f) (b : D.Fair w) (r : D.Coordinates a)
    (B : Stations a) (p : D.ticks x ≤ k) :
    f k x = w k x * f 1 0 + B.tilt D w f (a x) := by
  obtain ⟨m,i,j⟩ := h.extend b r
  obtain ⟨F,t⟩ := i.linear
  have e (l y) (s : D.ticks y ≤ l) :
      f l y = w l y * f 1 0 + F (0,a y) := by
    have o := (t _ (r.label_future (x := 0) (k := 1) (by simp [D.idle]))).trans
      (j 1 0 (by simp [D.idle]))
    rw [unit_label] at o
    rw [← j l y s,← t _ (r.label_future s),label_decomp,map_add,map_smul,
      smul_eq_mul,o,b.measured s]
  have u : B.tilt D w f = F.comp (LinearMap.inr ℝ ℝ V) := by
    apply B.axes.ext
    intro i
    rw [B.tilt_at,LinearMap.comp_apply,LinearMap.inr_apply,B.measured,
      e _ (B.site i) le_rfl,add_sub_cancel_left]
  rw [u]
  exact e k x p

end
end Relay.Travel
