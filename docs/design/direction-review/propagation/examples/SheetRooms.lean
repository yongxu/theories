import GenericClock
import ReadingDimension
import SheetPair

/-! A single illuminated event licenses the order experiment even
where the field has gone dark. The two tests of four dimensions then
agree at every observer anywhere in the expanding chart. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open LocalFrame CausalCuts Module Maxwell.Cone
variable [FiniteDimensional ℝ V] {S : Sheet g} {m : Potential} {q : (ℝ × V) → ℝ}
  {j Λ : ℝ} {y : ℝ × V} {f : (ℝ × V) × ℝ → (ℝ × V)}

theorem Solution.clocks (d : S.Solution m q j Λ) (i : x ∈ S.zone) (lit : q x ≠ 0)
    (b : y ∈ S.zone) (h : (S.frame m).Running y f) :
    ClockExact ((S.frame m).Reaches g) (reading f) y 4 ↔ S.Full := by
  obtain ⟨_,u⟩ := d.chronology i lit
  rw [h.four b u.tight,S.all_four (d.active_two i lit),finrank_prod,finrank_self]
  omega

theorem Solution.four_clocks (d : S.Solution m q j Λ) (i : x ∈ S.zone) (lit : q x ≠ 0)
    (nz : Λ ≠ 0) (b : y ∈ S.zone) (h : (S.frame m).Running y f) :
    ClockExact ((S.frame m).Reaches g) (reading f) y 4 :=
  (d.clocks i lit b h).mpr ((S.all_four (d.active_two i lit)).mpr (d.four i lit nz))

omit [FiniteDimensional ℝ V] in
theorem bright (S : Sheet g) : S.strength flashes (S.pointAt (1/6) 1) ≠ 0 := by
  rw [strength,δ,S.at_phase,S.at_radius,inv_one,mul_one]
  exact (flashes_on _).mpr (by norm_num [LitTime])

theorem Run.small_windows (d : S.Run j) (b : y ∈ S.zone)
    (h : (S.frame (engine j)).Running y f) (n : ℕ) :
    ByClock ((S.frame (engine j)).Reaches g) (reading f) y (Fin n) ↔
      n ≤ finrank ℝ V + 1 := by
  obtain ⟨_,u⟩ := d.law.chronology (S.at_positive _ one_pos) S.bright
  rw [h.tables b u.tight,capacity g]

theorem Run.link (d : S.Run j) (b : y ∈ S.zone)
    (h : (S.frame (engine j)).Running y f) {s : ℝ} (l : s ∈ Icc (0:ℝ) 1) :
    ClockExact ((S.frame (engine j)).Reaches g) (reading f) y 4 ↔
      S.roundChannel (engine j) (S.strength flashes) s := by
  rw [ClockExact,d.small_windows b h,d.small_windows b h,d.tests _ l,finrank_prod,finrank_self]
  omega

end Sheet
end
end Radar.Optics
