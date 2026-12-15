import SectorValue
import OnePulse
import PulseTest
import StationaryAxes

/-! Modulate an angular solution with any differentiable profile.
The envelope and the region where the received signal is zero follow
from the stress of that solution. -/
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

variable {s u : ℝ} {R C₀ M D N H : ℝ → ℝ} {v : ℝ × V}

def train (g : Metric V) (e p : V) (M : ℝ → ℝ) :=
  weight (wave g e p) (fun x => M (stamp x))

def flash (g : Metric V) (e p : V) := train g e p packet

variable (d : Plane g e p)
include d

theorem envelope (M : ℝ → ℝ) (s : ℝ) (h : 0 < t) :
    Real.sqrt (intensity g (train g e p M) (event e s t)) = |M s| / t := by
  have k : intensity g (train g e p M) (event e s t) = (M s * t⁻¹)^2 := by
    rw [intensity,train,weight,LinearMap.smul_apply,electric d.pp d.pq s h,phase_value d.pp s h,smul_smul]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Metric.tensor_apply,d.qq]
    ring
  rw [k,Real.sqrt_sq_eq_abs,abs_mul,abs_inv,abs_of_pos h,div_eq_mul_inv]

theorem dark (i : s ∉ Ioo (0:ℝ) 1) (h : 0 < t) :
    flash g e p (event e s t) = 0 := by
  rw [flash,train,weight,phase_value d.pp s h,pulse_off i,zero_smul]

theorem bright (i : s ∈ Ioo (0:ℝ) 1) (h : 0 < t) :
    flash g e p (event e s t) ≠ 0 := by
  intro z
  have m := envelope d packet s h
  rw [← flash,intensity,z,LinearMap.zero_apply] at m
  exact (div_pos (abs_pos.mpr (pulse_pos i).ne') h).ne (by simpa using m)

variable [FiniteDimensional ℝ V] (m : Admissible g r)
include m

theorem train_free (u : Differentiable ℝ M) (h : coord g e x ≠ 0) :
    Lit g r (train g e p M) x (ray x) := by
  have n : x.2 ≠ 0 := fun z => h (by simp [coord,z])
  obtain ⟨b,w,a⟩ := m x n
  apply (lit d n (projection g h p) w a).modulate
    (a := deriv M (stamp x)) w
  intro v
  exact (u (stamp x)).hasDerivAt.comp_of_eq 0 (label g n v) (by simp)

theorem train_open (u : Differentiable ℝ M) (s : ℝ) (h : 0 < t) :
    OpenPath g r (train g e p M) (event e s t) := by
  have c : Continuous (coord g e) := (g.dot e).toContinuousLinearMap.continuous.comp continuous_snd
  have n := (plane_size d.pp s t).trans_ne h.ne'
  have j := (event_radius e (plane_unit d.pp) h s).trans_ne h.ne'
  obtain ⟨b,w,_⟩ := m _ (norm_ne_zero_iff.mp j)
  refine ⟨?_,b,w⟩
  unfold Outward
  filter_upwards [c.continuousAt.eventually (eventually_ne_nhds n)] with y v
  exact train_free d m u v

theorem joined (u : Differentiable ℝ M) (a : ∀ s ∈ Ioo (0:ℝ) 1, 0 < R s)
    (b : ∀ s ∈ Ioo (0:ℝ) 1, 0 < H s) :
    Between g r (train g e p M) e R H := by
  intro s i k h
  exact train_open d m u _ ((lt_min (a s i) (b s i)).trans_le h.1)

end Cone
end
end Radar.Maxwell
