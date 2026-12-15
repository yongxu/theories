import OrderUnlimited
import OrderUpper
import BoundaryCuts

/-! The two-sided order test reads the spacetime dimension.
The four-event outcome also rules out all infinite-dimensional
models in this class, and agrees with the earlier rotation test. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

include g

theorem capacity [FiniteDimensional ℝ V] (m : ℕ) :
    Allows (Flat (V := V)) (Fin m) ↔ m ≤ finrank ℝ V + 1 := by
  constructor
  · rintro ⟨p,h⟩
    simpa using h.bound g
  exact fun r => (lower g).mono r

theorem exact (m : ℕ) :
    Exact (Flat (V := V)) m ↔ FiniteDimensional ℝ V ∧ m = finrank ℝ V + 1 := by
  constructor
  · rintro ⟨a,b⟩
    have fin : FiniteDimensional ℝ V := by
      by_contra n
      exact b (unlimited g n m)
    rw [capacity g] at a b
    exact ⟨fin,by omega⟩
  rintro ⟨fin,e⟩
  rw [Exact,capacity g,capacity g]
  omega

theorem four : Exact (Flat (V := V)) 4 ↔ finrank ℝ V = 3 := by
  rw [exact g]
  constructor
  · exact fun h => by omega
  intro a
  exact ⟨finite_of_finrank_pos (by rw [a]; decide),by omega⟩

theorem readings : Exact (Flat (V := V)) 4 ↔ g.ReadsOrder :=
  (four g).trans Metric.test_iff_dimension.symm

omit g [NormedSpace ℝ V] in
theorem convention [Finite I] :
    Allows (Early (V := V)) I ↔ Allows (Flat (V := V)) I :=
  exists_congr fun _ => early_iff

end
end Radar.CausalCuts
