import OpeningClock
import UnevenTicks
import LocalRank

/-! The record includes the common opening and closing events,
the containment of all centers and two delivery queries per cell.
It uses a common step parameter and no common choice of zero.
The first theorem allows any family with uniform clock bounds. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts
variable {f : U × ℝ → U} {r a b K R : ℝ}

variable {I : Type*} [Finite I]

theorem Tight.record {H : U → ℝ → U} (s : F.Tight g) (i : x ∈ F.region)
    (c : ClockBounds (F.Reaches g) H x a b) :
    ByClock (F.Reaches g) H x I ↔ Allows (Flat (V := V)) I := by
  refine ⟨fun t => s.flat_table i (c.to_rooms (fun e d => e.join d) t),fun t => ?_⟩
  obtain ⟨K,k,z⟩ := s.every_small i t
  obtain ⟨n,p,r⟩ := c.from_rooms k z
  exact ⟨n,p,r.frequently⟩

theorem Tight.count {H : U → ℝ → U} (s : F.Tight g) (i : x ∈ F.region)
    (c : ClockBounds (F.Reaches g) H x a b) (n : ℕ) :
    ClockExact (F.Reaches g) H x n ↔
      FiniteDimensional ℝ V ∧ n = Module.finrank ℝ V + 1 := by
  rw [ClockExact,s.record i c,s.record i c]
  exact CausalCuts.exact g n

theorem Running.tables (h : F.Running x f) (i : x ∈ F.region) (s : F.Tight g) :
    ByClock (F.Reaches g) (reading f) x I ↔ Allows (Flat (V := V)) I := by
  obtain ⟨a,b,c⟩ := h.bounds i s
  exact s.record i c

theorem Running.dimension (h : F.Running x f) (i : x ∈ F.region) (s : F.Tight g) (n : ℕ) :
    ClockExact (F.Reaches g) (reading f) x n ↔
      FiniteDimensional ℝ V ∧ n = Module.finrank ℝ V + 1 := by
  obtain ⟨_,_,c⟩ := h.bounds i s
  exact s.count i c n

theorem Running.four (h : F.Running x f) (i : x ∈ F.region) (s : F.Tight g) :
    ClockExact (F.Reaches g) (reading f) x 4 ↔ Module.finrank ℝ V = 3 := by
  rw [ClockExact,h.tables i s,h.tables i s]
  exact CausalCuts.four g

def rest (F : LocalFrame U (W)) (p : U × ℝ) := F.vec p.1 (1,0)

theorem at_rest (i : x ∈ F.region) : F.Running x F.rest := by
  have h : ContinuousAt F.vec (x,(0:ℝ)).1 := (F.smooth _ i).continuousAt
  have q : ContinuousAt (@Prod.fst U ℝ) (x,0) := continuousAt_fst
  refine ⟨(h.comp q).clm_apply continuousAt_const,?_⟩
  simp [rest,F.retract,slack]

end
end Radar.LocalFrame
