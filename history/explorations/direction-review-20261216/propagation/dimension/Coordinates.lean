import SingleRecord
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Translate the intrinsic statement into ordinary real dimension.
Allow arbitrary, even initially infinite-dimensional, normed spaces. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Module

def coords (e a b : V) := (g.dot e).prod ((g.dot a).prod (g.dot b))

theorem missing {U : Type*} [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U]
    (f : V →ₗ[ℝ] U) (h : finrank ℝ U < finrank ℝ V) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! p
  have inj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun x z => Classical.byContradiction fun n => p x n z))
  exact h.not_ge (LinearMap.finrank_le_finrank_of_injective inj)

variable {g} {e a b : V}

theorem Triad.onto (p : g.Triad e a b) (r s t : ℝ) :
    g.coords e a b (r • e + s • a + t • b) = (r,s,t) := by
  simp [coords,p.ee,p.aa,p.bb,p.ea,p.eb,p.ab,g.sym a e,g.sym b e,g.sym b a]

def Basis3.equivalence (p : g.Basis3 e a b) : V ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
  { g.coords e a b with
    invFun := fun q => q.1 • e + q.2.1 • a + q.2.2 • b
    left_inv := fun x => (p.covers x).symm
    right_inv := fun ⟨r,s,t⟩ => p.onto r s t }

theorem Three.rank (k : g.Three) : finrank ℝ V = 3 := by
  obtain ⟨e,a,b,p⟩ := k
  rw [p.equivalence.finrank_eq]
  simp [finrank_prod]

theorem Three.spacetime (k : g.Three) : finrank ℝ (ℝ × V) = 4 := by
  haveI : Module.Finite ℝ V := finite_of_finrank_pos (by rw [k.rank]; decide)
  rw [finrank_prod,finrank_self,k.rank]

theorem of_rank (h : finrank ℝ V = 3) : g.Three := by
  have pos : 0 < finrank ℝ V := by rw [h]; decide
  haveI : Module.Finite ℝ V := finite_of_finrank_pos pos
  haveI : Nontrivial V := finrank_pos_iff.mp pos
  obtain ⟨r,nr⟩ := exists_ne (0 : V)
  let e := unit r
  obtain ⟨s,ns,es⟩ := missing (g.dot e) (by rw [finrank_self,h]; decide)
  let a := unit s
  obtain ⟨t,nt,eq⟩ := missing ((g.dot e).prod (g.dot a))
    (by rw [finrank_prod,finrank_self,h]; decide)
  let b := unit t
  have p : g.Triad e a b := ⟨g.dot_unit nr,g.dot_unit ns,g.dot_unit nt,g.unit_right es,
    g.unit_right (congrArg Prod.fst eq),g.unit_right (congrArg Prod.snd eq)⟩
  have onto : Function.Surjective (g.coords e a b) := fun ⟨x,y,z⟩ => ⟨_,p.onto x y z⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod,h])).mpr onto
  refine ⟨e,a,b,p.complete ?_⟩
  intro x u v w
  exact inj (by simp [coords,u,v,w])

theorem rank_iff : g.Three ↔ finrank ℝ V = 3 := ⟨Three.rank,of_rank⟩

theorem test_iff_dimension : g.ReadsOrder ↔ finrank ℝ V = 3 := single_iff.trans rank_iff

end
end Radar.Metric
