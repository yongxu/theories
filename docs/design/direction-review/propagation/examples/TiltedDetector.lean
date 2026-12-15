import TiltedRecord
import FluxBound
import DarkPair
import SheetPair

/-! A local strict inequality in the new solution. A concrete
Euclidean screen supplies the hypotheses of the separation theorem. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

variable [FiniteDimensional ℝ V]

open ObserverFlux
variable {S p d} {A : (S.frame start).Units} {B : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

theorem Difference.detect (h : Difference S p d x A B) (i : x ∈ S.zone)
    (f : Future v) (t : g.tensor v v = 1) :
    let n := sight g v S.k
    S.matter (S.strength glow) x v v = -S.matter (S.strength glow) x v n ∧
    -stress g (B x) v n < stress g (B x) v v := by
  have z := axis_ne S
  have r : g.tensor S.k S.k = 0 := S.kk
  have m := (h.second.free _ i).1
  constructor
  · apply (ObserverFlux.reading (S.emitter (S.strength glow) x) z r f t).mpr
    change S.matter (S.strength glow) x v S.k = 0
    rw [S.matter_eq,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply,r]
    ring
  apply lt_of_le_of_ne (dominates m z r f t)
  intro e
  obtain ⟨j,b⟩ := (test m z r f t).mp ((ObserverFlux.reading (B x) z r f t).mp e.symm)
  exact h.oblique.ne' (by rw [b,r,mul_zero])

open Relay.Lattice

theorem realized :
    let g := euclidean 3
    ∃ e a b, ∃ p : g.Basis3 e a b, ∃ S : Sheet g,
      S.active = 2 ∧ S.k.1 = 1 ∧ (∃ y ∈ S.zone, S.strength glow y ≠ 0) ∧
      ∀ d : ℝ, 0 < d → ∃ x ∈ S.zone, S.α x < -d ∧
        ∃ o, Difference S p d x (gauge S o d p) (total S o d) := by
  obtain ⟨e,a,b,p⟩ := (show (euclidean 3).Three from Metric.of_rank (by simp [Relay.Lattice.E]))
  let S := Sheet.two p.toTriad
  have n : S.active = 2 := Sheet.two_active _
  refine ⟨e,a,b,p,S,n,rfl,⟨S.pointAt 1 1,S.at_positive _ one_pos,?_⟩,?_⟩
  · apply (switched S (S.at_positive _ one_pos)).mpr
    rw [S.at_phase]
    exact one_pos
  intro d t
  have i := S.at_positive (-d-1) one_pos
  have z : S.α (S.pointAt (-d-1) 1) < -d := by rw [S.at_phase];linarith
  exact ⟨_,i,z,at_any S d p n t i z⟩

end SideWave
end
end Radar.Optics
