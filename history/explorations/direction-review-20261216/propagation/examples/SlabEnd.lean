import SlabUnique
import SlabSeparation

/-! No alternative trajectory can reappear after the end
of the interval. Approaching the edge forces arbitrarily late
phases, while phase cannot decrease along any causal path. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)

variable [FiniteDimensional ℝ V] {x y : ℝ × V}

include p
theorem phase_order (m : (model g K d).frame.Reaches g x y) :
    g.tensor K x ≤ g.tensor K y := by
  have t := Gradiometer.needed p (A := model g K d) m
  rw [← sub_nonneg,← map_sub,Metric.tensor_apply,one_mul]
  exact sub_nonneg.mpr ((g.cauchy_unit p.ee _).trans t)

theorem last (f : (scene p d).Probe 0 O z) (n : 0 ≤ t) (i : t ∈ f.domain) :
    t ∈ duration s := by
  have l := (at_zero d).2
  refine ⟨lt_of_lt_of_le l.1 n,?_⟩
  by_contra! w
  have h : g.tensor K (f.path t) < 1 := (f.moves.inside t i).2
  obtain ⟨r,j,e⟩ := exists_between (max_lt h zero_lt_one)
  have r₀ := lt_of_le_of_lt (le_max_right _ _) j
  have a : 0 ≤ elapsed s r := by
    have b := (grows d).monotone r₀.le
    simpa [elapsed] using b
  have b := ((grows d) e).le.trans w
  have m := (isPreconnected_iff_ordConnected.mp f.connected).out f.now i
    (show elapsed s r ∈ Icc 0 t from ⟨a,b⟩)
  have q := phase_order p d (stable p d f m i b)
  rw [match_point p d f a m ⟨by linarith,e⟩,phase p] at q
  exact (lt_of_le_of_lt (le_max_left _ _) j).not_ge q

theorem all_positions (f : (scene p d).Probe 0 O z) (n : 0 ≤ t) (i : t ∈ f.domain) :
    f.path t = point e a s z (readAt s t) ∧ elapsed s (g.tensor K (f.path t)) = t := by
  have m := last p d f n i
  have h := forced p d f n i m
  exact ⟨h,by rw [h,phase p,(runs d m).2]⟩

end
end Radar.Radiation.Signal
