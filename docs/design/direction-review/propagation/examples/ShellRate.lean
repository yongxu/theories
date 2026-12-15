import CoupledShell

/-! Directional regularity. Only the derivative along the outgoing
light ray is fixed by the Maxwell equations. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

namespace Shell
open Maxwell.Cone
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable [FiniteDimensional ℝ V] {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)} {u v : ℝ × V}

def Slope (f : W → ℝ) (x u : W) (m : ℝ) :=
  HasDerivAt (fun t : ℝ => f (x+t • u)) m 0

structure Rates (A : Ruler (ℝ × V)) (g : Metric V) (F : W → (Op)) (N : W → W)
    (j : ℝ) (x u : W) (c o : ℝ) : Prop where
  amp : Slope (coeff A g F j) x u c
  rest : Slope (offset A g F N j) x u o

variable (d : A.Gradient g N) (w : Site A g F x)
include d w

theorem rate_line (u : W) : HasDerivAt (fun t : ℝ => A.rate (x+t • u)) (g.tensor (N x) u) 0 := by
  rw [← d.2 _ w.mem]
  exact at_line ((A.smooth x w.mem).differentiableAt (by simp)) u

theorem all_rates (p : g.Basis3 e a b) (j : ℝ) (u : W) :
    ∃ c o, Rates A g F N j x u c o := by
  obtain ⟨P,q,_⟩ := rules w.light.here.1 (scale_gradient d w.mem)
  have v := (inner_rate g (q u O) (q u O)).neg
  have a := ((((rate_line d w u).pow 3).const_mul j).mul v)
  have b := (at_line ((d.trace_smooth p w.mem).differentiableAt (by simp)) u).sub a
  exact ⟨_,_,a,b⟩

theorem ray_slope {c o : ℝ} (m : Rates A g F N j x (ray x) c o) :
    c = 3*j*A.rate x^2 * g.tensor (N x) (ray x) * intensity g F x
      - 2*‖x.2‖⁻¹ * coeff A g F j x := by
  have i := intensity_deriv w.off w.light (scale_gradient d w.mem)
  have a := ((((rate_line d w (ray x)).pow 3).const_mul j).mul i)
  rw [HasDerivAt.unique m.amp a]
  simp only [zero_smul,add_zero,coeff]
  norm_num
  ring

theorem persistent (p : g.Basis3 e a b) (j : ℝ) (n : coeff A g F j x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, Site A g F (x+t • O) ∧ coeff A g F j (x+t • O) ≠ 0 := by
  obtain ⟨_,_,r⟩ := all_rates d w p j O
  have h : ContinuousAt (fun t : ℝ => coeff A g F j (x+t • O)) 0 := HasDerivAt.continuousAt r.amp
  exact (on_line w.around O).and (h.eventually (eventually_ne_nhds (by simpa using n)))

end Shell
end
end Radar.Radiation
