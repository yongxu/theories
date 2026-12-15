import Sector
import FirstTurn

/-! On any open sector where the two angular gradients exist,
modulate them in opposite ways. The first perpendicular direction
will occur at retarded time one. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

def field (g : Metric V) (e p q : V) :=
  weight (wave g e p) (fun z => 1-stamp z) + weight (wave g e q) stamp

def Admissible (g : Metric V) (r : W → ℝ) :=
  ∀ x : W, x.2 ≠ 0 → ∃ b, Gradient g r x b ∧ Allowed x b

theorem static (g : Metric V) (rank : Module.finrank ℝ (W) = 4) :
    Admissible g (fun _ => 1) := fun x _ => ⟨0,flat_scale g x,.inl rank⟩

theorem fixed (g : Metric V) : Admissible g frozen :=
  fun _ i => ⟨_,frozen_scale g i,.inr rfl⟩

theorem projection (g : Metric V) (h : coord g e x ≠ 0) (p : V) :
    lengthSq g e p x ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h)
      (sq_nonneg (coord g p x))).ne'

theorem label (g : Metric V) (h : x.2 ≠ 0) (u : W) :
    HasDerivAt (fun s : ℝ => stamp (x+s • u)) (g.tensor (ray x) u) 0 := by
  have d : HasDerivAt (fun s : ℝ => x+s • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  simpa using stamp_rate g (by simpa using h) d

variable [FiniteDimensional ℝ V]
variable (tri : g.Triad e p q) (m : Admissible g r)
include tri m

theorem sample (h : coord g e x ≠ 0) :
    Lit g r (field g e p q) x (ray x) := by
  have n : x.2 ≠ 0 := fun z => h (by simp [coord,z])
  obtain ⟨b,d,a⟩ := m x n
  have y := lit (show Plane g e p from ⟨tri.ee,tri.ea,tri.aa⟩) n (projection g h p) d a
  have z := lit (show Plane g e q from ⟨tri.ee,tri.eb,tri.bb⟩) n (projection g h q) d a
  apply Lit.plus _ _ d
  · exact y.modulate (a := -1) d (fun u => by simpa using (label g n u).const_sub 1)
  exact z.modulate (a := 1) d (fun u => by simpa using label g n u)

theorem sector (h : coord g e x ≠ 0) : Outward g r (field g e p q) x := by
  have c : Continuous (coord g e) := (g.dot e).toContinuousLinearMap.continuous.comp continuous_snd
  unfold Outward
  filter_upwards [c.continuousAt.eventually (eventually_ne_nhds h)] with y i using sample tri m i

end Cone
end
end Radar.Maxwell
