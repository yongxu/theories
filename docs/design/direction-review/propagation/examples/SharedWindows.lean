import SheetHidden
import SheetRooms

/-! On restricted events all receiving tests in the larger model
use the clocks of the small apparatus. All the central events as well as their readouts are
restricted to the common slice. Those tests stop at four.
The very same larger model passes five at the very same point when
the allowed events and local clocks are unrestricted. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Axes
open Sheet LocalFrame CausalCuts Module
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {h : Metric U}
  {X : Axes g} {Y : Axes h} {j : ℝ}
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

theorem Agreement.windows (a : X.Agreement Y (engine j) flashes)
    (d : X.patch.Run j) (e : Y.patch.Run j)
    (n : finrank ℝ V = 3) (l : 3 < finrank ℝ U) (i : x ∈ X.patch.zone)
    {f : (ℝ × V) × ℝ → (ℝ × V)} {k : (ℝ × U) × ℝ → (ℝ × U)}
    (b : (X.patch.frame (engine j)).Running x f)
    (c : (Y.patch.frame (engine j)).Running (X.send Y x) k) :
    ClockExact (fun u v => Y.reachable (engine j) (X.send Y u) (X.send Y v)) (reading f) x 4 ∧
    ByClock (Y.reachable (engine j)) (reading k) (X.send Y x) (Fin 5) := by
  have eq : (fun u v => Y.reachable (engine j) (X.send Y u) (X.send Y v)) =
      X.reachable (engine j) := funext fun u => funext fun v => propext (a.paths u v)
  rw [eq,ClockExact]
  refine ⟨⟨(d.small_windows i b 4).mpr (by omega),fun t =>
    (show ¬5 ≤ finrank ℝ V + 1 by omega) ((d.small_windows i b 5).mp t)⟩,?_⟩
  exact (e.small_windows ((X.inside Y _).mpr i) c 5).mpr (by omega)

theorem same_readings (X : Axes g) (Y : Axes h) (m : Potential)
    (x : W) (r : ℝ) :
    X.send Y (reading (X.patch.frame m).rest x r) =
      reading (Y.patch.frame m).rest (X.send Y x) r := by
  have u : X.send Y (1,0) = (1,0) := by simp [send,space]
  by_cases i : x ∈ X.patch.zone
  · simp only [reading,rest,map_add,map_smul,X.direct Y m i,u]
  have q : X.send Y x ∉ Y.patch.zone := mt (X.inside Y x).mp i
  have a : (X.patch.frame m).vec x (1,0) = (1,0) := by
    change X.patch.chart m x (1,0) = _
    rw [Sheet.chart,dif_neg i]
    rfl
  have b : (Y.patch.frame m).vec (X.send Y x) (1,0) = (1,0) := by
    change Y.patch.chart m (X.send Y x) (1,0) = _
    rw [Sheet.chart,dif_neg q]
    rfl
  simp only [reading,rest,map_add,map_smul,a,b,u]

theorem open_fifth (pos : 0 < j) (g : Metric V) (h : Metric U)
    (n : finrank ℝ V = 3) (l : 3 < finrank ℝ U) :
    ∃ X : Axes g, ∃ Y : Axes h, X.patch.Run j ∧ Y.patch.Run j ∧
      X.Agreement Y (engine j) flashes ∧ ∀ x ∈ X.patch.zone,
      ClockExact (fun u v => Y.reachable (engine j) (X.send Y u) (X.send Y v))
        (fun z t => Y.send X (reading (Y.patch.frame (engine j)).rest (X.send Y z) t)) x 4 ∧
      ByClock (Y.reachable (engine j)) (reading (Y.patch.frame (engine j)).rest)
        (X.send Y x) (Fin 5) := by
  obtain ⟨X,Y,d,e,_,_,a,_⟩ := indistinguishable j pos g h n l
  refine ⟨X,Y,d,e,a,fun y i => ?_⟩
  have clock : (fun z t => Y.send X (reading (Y.patch.frame (engine j)).rest (X.send Y z) t)) =
      reading (X.patch.frame (engine j)).rest := by
    funext z t
    rw [← X.same_readings Y,a.return_map]
  rw [clock]
  exact a.windows d e n l i (at_rest (F := X.patch.frame (engine j)) i)
    (at_rest (F := Y.patch.frame (engine j)) ((X.inside Y _).mpr i))

end Axes
end
end Radar.Optics
