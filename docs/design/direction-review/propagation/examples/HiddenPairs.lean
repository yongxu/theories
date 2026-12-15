import RepeatedPairs
import SheetRooms

/-! A single illuminated solution, one fixed coupling, and
arbitrarily many extra pairs. With the same cosmological term
the energy cost is visible. With the same energy the cosmological
term changes. All statements use the whole common chart. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
open LocalFrame CausalCuts
namespace World
variable (A D : World)

structure Pulse : Prop where
  four : A.size = 4
  law : A.model.Solution A.geom 2 1
  fixed : A.model.Fixed 2 1 1
  control : A.Controlled
  pure : A.model.Pure A.geom
  bright : ∃ x ∈ A.model.frame.region, ∃ v, A.geom.tensor v v = 0 ∧
    0 < stress A.geom (A.model.field x) v v

open Relay.Lattice Sheet Maxwell.Cone

def seed (S : Sheet (euclidean 3)) : World where
  Site := ℝ × E 3
  Space := E 3
  model := Model.fromSheet S (pulseWith 1) (S.strength flashes)

theorem lit_sheet : ∃ S, (seed S).Pulse := by
  have t : (euclidean 3).Three := Metric.of_rank (by simp [E])
  have z := t.spacetime
  obtain ⟨e,a,b,u⟩ := t
  let S := two u.toTriad
  have act : S.active = 2 := two_active _
  have p := pulse_law act ((S.all_four act).mpr z) 1
  have i : S.pointAt (1/6) 1 ∈ S.zone := S.at_positive _ one_pos
  obtain ⟨τ,o⟩ := p.chronology i S.bright
  have k := Model.actual p
  have m := Model.constant_shift p act
  rw [mul_one] at k m
  refine ⟨S,z,k,m,⟨τ,o⟩,?_,S.pointAt (1/6) 1,i,S.l,S.ll,?_⟩
  · intro x _
    exact ⟨S.k,S.a,S.strength flashes x,S.axes.beam,S.amplitude _ _⟩
  change 0 < stress (euclidean 3) (S.emitter (S.strength flashes) _) S.l S.l
  rw [S.energy,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply,
    show (euclidean 3).tensor S.k S.l = 1 from S.kl,one_mul,mul_one]
  exact sq_pos_of_ne_zero S.bright

theorem from_light : ∃ A : World, A.Pulse := by
  obtain ⟨S,d⟩ := lit_sheet
  exact ⟨seed S,d⟩

structure Alternative (n : ℕ) (Λ r : ℝ) : Prop where
  size : D.size = 4 + 2*n
  law : D.model.Solution D.geom 2 Λ
  control : D.Controlled
  same : Nonempty (Slice A.model A.geom D.model D.geom r)

variable {A D}

theorem Pulse.magnetic (p : A.Pulse) (n : ℕ) :
    A.Alternative (A.pairs (-1) 1 n) n 1 ((n:ℝ)/2) := by
  have l := (A.laws p.law p.fixed 1 n).1
  rw [show (1:ℝ)-2*1^2 = -1 by norm_num,show (1:ℝ)-2*1^2/2=0 by norm_num,mul_zero,add_zero] at l
  refine ⟨by rw [size_pairs,p.four],l,A.controls p.control _ _ _,?_⟩
  simpa only [one_pow,mul_one_div] using A.common (-1) 1 n

theorem Pulse.radiation (p : A.Pulse) (n : ℕ) :
    A.Alternative (A.pairs 1 0 n) n (1+n) 0 ∧
    (A.pairs 1 0 n).model.Pure (A.pairs 1 0 n).geom := by
  have l := (A.laws p.law p.fixed 0 n).1
  rw [show (1:ℝ)-2*0^2 = 1 by norm_num,show (1:ℝ)-2*0^2/2 = 1 by norm_num,mul_one] at l
  refine ⟨⟨by rw [size_pairs,p.four],l,A.controls p.control _ _ _,?_⟩,
    A.pure_pairs p.pure 1 n⟩
  simpa using A.common 1 0 n

theorem Alternative.lit {n : ℕ} {Λ r : ℝ} (d : A.Alternative D n Λ r)
    (p : A.Pulse) :
    ∃ x ∈ D.model.frame.region, ∃ v, D.geom.tensor v v = 0 ∧
      0 < stress D.geom (D.model.field x) v v ∧
      ClockExact (D.model.frame.Reaches D.geom) (reading D.model.frame.rest) x (4+2*n) := by
  obtain ⟨x,i,v,k,o⟩ := p.bright
  obtain ⟨a⟩ := d.same
  have j := (a.inside _).mpr i
  exact ⟨a.point x,j,a.axis v,(a.metric _ _).trans k,(a.light x k).symm ▸ o,
    d.size ▸ D.clocks d.control j (at_rest j)⟩

end World
end
end Radar.Optics.Extra
