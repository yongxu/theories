import Periodic
import FiniteBalls
import Lattice

/-! Locate the precise way the common-station examples evade
identification, and what becomes impossible at finite density. -/
namespace Relay
noncomputable section
open Set Radar

namespace Lattice

theorem finite_four : FiniteBalls four := by
  intro C
  obtain ⟨n,h⟩ := exists_nat_gt C
  exact (bounded n).subset (fun _ p => le_trans p h.le)

theorem forced_dimension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Sites →+ V) (full : Submodule.span ℝ (range a) = ⊤) (h : FiniteBalls a) :
    Module.finrank ℝ V = 4 := by
  obtain ⟨F,_⟩ := finite_balls_unique a four h finite_four full full_four
  exact F.finrank_eq.trans finrank_euclideanSpace_fin

theorem crowded : ∃ C : ℝ, {x | ‖three x‖ ≤ C}.Infinite := by
  by_contra! p
  have h := forced_dimension three full_three p
  rw [finrank_euclideanSpace_fin] at h
  contradiction

end Lattice

variable {G W O T V : Type*} [AddCommGroup G] {S : Survey W (G × T) O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (a : G →+ V) (g : Radar.Metric V)

theorem uniformly_near (full : Submodule.span ℝ (range a) = ⊤) (rank : g.Three) :
    ∃ R : ℝ, ∀ v : V, ∃ x : G, ‖a x - v‖ ≤ R := by
  obtain ⟨e,u,w,p⟩ := rank
  obtain ⟨A,_,f⟩ := tracks a full e
  obtain ⟨B,_,h⟩ := tracks a full u
  obtain ⟨C,_,l⟩ := tracks a full w
  refine ⟨A+B+C,fun v => ?_⟩
  obtain ⟨x,s⟩ := f (g.dot e v)
  obtain ⟨y,t⟩ := h (g.dot u v)
  obtain ⟨z,q⟩ := l (g.dot w v)
  refine ⟨x+y+z,?_⟩
  rw [map_add,map_add,p.covers v,add_sub_add_comm,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add s t)) q)

def FiniteDensity (a : G →+ V) (b : T → V) :=
  ∀ C : ℝ, {i : G × T | ‖a i.1 + b i.2‖ ≤ C}.Finite

theorem finite_types (full : Submodule.span ℝ (range a) = ⊤) (rank : g.Three)
    {b : T → V} (bound : FiniteDensity a b) : Finite T := by
  obtain ⟨R,p⟩ := uniformly_near a g full rank
  apply Set.finite_univ_iff.mp
  apply ((bound R).image Prod.snd).subset
  intro t _
  obtain ⟨x,h⟩ := p (-b t)
  rw [sub_neg_eq_add] at h
  exact ⟨(x,t),h,rfl⟩

theorem no_periodic_space (M : Medium L P)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) (rank : g.Three)
    {b : T → V} (bound : FiniteDensity a b) (h : Periodic L P) : False := by
  haveI := finite_types a g full rank bound
  obtain ⟨e,u,w,p⟩ := rank
  exact M.no_round_plane h a g full size p.aa p.bb p.ab

end
end Relay
