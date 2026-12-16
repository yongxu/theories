import NineGaps

/-! Allow a single successful bundle at each event and each
of the nine directions. Schedules and accelerations need not agree. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame
open Horizon

def Chosen (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b) (T : Field U V)
    (K : Constants) :=
  ∀ x ∈ F.region, ∀ i : Fin 9, ∃ (P : F.Bundle p x (Metric.rays e a b i))
    (c : ℝ) (z : ℕ → ℝ), 0 < c ∧ Tendsto z atTop (𝓝[<] (0:ℝ)) ∧
    Tendsto (fun n => P.gap T c K (z n)) atTop (𝓝 0)

variable {T : Field U V}

theorem chosen_iff (K : Constants) (smooth : (F.patch p).Smooth T) :
    F.Chosen p T K ↔ (F.patch p).Nine e a b (F.ricci p) T K.coupling := by
  constructor
  · intro o x i j
    exact (exists_gap_iff K smooth i (p.lightlike j).1 (p.lightlike j).2).mp (o x i j)
  intro d x i j
  exact (exists_gap_iff K smooth i (p.lightlike j).1 (p.lightlike j).2).mpr (d x i j)

end LocalFrame
end
end Radar
