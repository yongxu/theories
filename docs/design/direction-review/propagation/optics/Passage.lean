import FirstTurn

/-! A receiver may move arbitrarily along one radial line.
Parameterize the proof by the outgoing front that is received.
Recover the rate of this parameter from the tangent of the actual
worldline. The receiver does not need access to this label. -/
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

def position (e : V) (R : ℝ → ℝ) (s : ℝ) := event e s (R s)

theorem front_rate {c : ℝ} (g : Metric V) (one : ‖e‖ = 1) (i : s ∈ Ioo (0:ℝ) 1)
    (pos : ∀ z ∈ Ioo (0:ℝ) 1, 0 < R z)
    (a : HasDerivAt (position e R) ((c / r (position e R s)) • v) s) :
    (c / r (position e R s)) * g.tensor (ray (position e R s)) v = 1 := by
  let y (z : ℝ) := position e R (s+z)
  have start : y 0 = position e R s := by simp [y]
  have h : HasDerivAt y ((c / r (position e R s)) • v) 0 := by
    have m := a
    rw [← add_zero s] at m
    simpa [y,Function.comp_def] using m.scomp (h := fun u : ℝ => s+u) 0
      ((hasDerivAt_id' (0:ℝ)).const_add s)
  have n : (y 0).2 ≠ 0 := by
    rw [start]
    exact norm_ne_zero_iff.mp ((event_radius e one (pos s i) s).trans_ne (pos s i).ne')
  have d := stamp_rate g n h
  rw [start,map_smul,smul_eq_mul] at d
  have c' : ContinuousAt (fun z : ℝ => s+z) 0 := by fun_prop
  have m := c'.eventually (isOpen_Ioo.mem_nhds (show s+0 ∈ Ioo (0:ℝ) 1 by simpa using i))
  have eq : (fun z : ℝ => s+z) =ᶠ[𝓝 0] fun z => stamp (y z) := by
    filter_upwards [m] with z hz
    rw [show y z = event e (s+z) (R (s+z)) from rfl,stamp,event_radius e one (pos _ hz)]
    simp [event]
  exact (d.congr_of_eventuallyEq eq).unique ((hasDerivAt_id' (0:ℝ)).const_add s)

def energy (g : Metric V) (r : W → ℝ) (F : W → (Op)) (x v : W) :=
  stress g (raised r F x) v v

/-- The local counter grows at the square root of the measured
energy density per unit proper time. Both offsets are arbitrary. -/
structure Passage (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (R C₀ M : ℝ → ℝ) :
    Prop where
  inside : ∀ z ∈ Ioo (0:ℝ) 1, 0 < R z
  clock : ContinuousOn C₀ (Icc 0 1)
  counter : ContinuousOn M (Icc 0 1)
  measures : ∀ z ∈ Ioo (0:ℝ) 1, ∃ (c : ℝ) (v : W), 0 < c ∧ 0 < v.1 ∧ g.tensor v v = 1 ∧
    HasDerivAt (position e R) ((c / r (position e R z)) • v) z ∧
    HasDerivAt C₀ c z ∧
    HasDerivAt M (c * Real.sqrt (energy g r F (position e R z) v)) z

theorem Passage.elapsed (p : Passage g r F e R C₀ M) : C₀ 0 < C₀ 1 := by
  have h (z) (i : z ∈ Ioo (0:ℝ) 1) : 0 < deriv C₀ z := by
    obtain ⟨c,_,m,_,_,_,d,_⟩ := p.measures z i
    rw [d.deriv]
    exact m
  exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) p.clock
      (by rw [interior_Icc]; exact fun z i => h z i))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

end Cone
end
end Radar.Maxwell
