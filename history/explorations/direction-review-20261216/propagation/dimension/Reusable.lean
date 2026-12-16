import HandOff
import Orientation

/-! With a transverse plane, forgetting a continuously variable
reference loses no net turn, even under further use. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Dao.Core.Continuation

variable {g} {e a b : V}

theorem Basis3.form (p : g.Basis3 e a b) (f : g.Frame e) (x : V) :
    f.atTime 1 x = g.dot e x • e +
      g.dot (f.atTime 1 b) b • (x - g.dot e x • e) +
      g.dot (f.atTime 1 b) a • g.area a b x := by
  have m := congrArg (fun y => f.atTime 1 y) (p.covers x)
  simp only [map_add,map_smul,f.axis,p.right_angle f] at m
  have eq : x - g.dot e x • e = g.dot a x • a + g.dot b x • b := by
    rw [sub_eq_iff_eq_add]
    exact (p.covers x).trans (by abel)
  rw [m,eq,area]
  have d := p.plane (f.perp p.eb 1)
  generalize h₁ : g.dot (f.atTime 1 b) a = j at d ⊢
  generalize h₂ : g.dot (f.atTime 1 b) b = k at d ⊢
  rw [d]
  module

theorem Basis3.commutes (p : g.Basis3 e a b) (f : g.Frame e)
    {R : V →ₗ[ℝ] V} (r : g.Turn e R) (x : V) :
    f.atTime 1 (R x) = R (f.atTime 1 x) := by
  have eq := r.preserves e x
  rw [r.axis] at eq
  rw [p.form f (R x),p.form f x]
  simp only [map_add R,map_smul R,map_sub R,r.axis,p.unchanged r,eq]

theorem Frame.injective (f : g.Frame e) (t : ℝ) : Function.Injective (f.atTime t) := by
  intro x y eq
  have r := f.iso t (x-y) (x-y)
  rw [map_sub,eq,sub_self,g.square,g.square,norm_zero] at r
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem Basis3.forgets (p : g.Basis3 e a b) (ask : (V →ₗ[ℝ] V) → Prop) :
    g.Forgets e ask := by
  intro P Q _ q R r m
  obtain ⟨f,_,_,_,rfl⟩ := r
  have eq : P = Q := by
    ext x
    exact f.injective 1 ((m x).trans (p.commutes f q.turn x).symm)
  rw [eq]
  exact fun _ => Iff.rfl

theorem Basis3.moves (p : g.Basis3 e a b) :
    g.Turn e (g.pair a b) ∧ g.pair a b ≠ LinearMap.id := by
  refine ⟨pair_turn p.aa p.bb ((g.sym _ _).trans p.ea) ((g.sym _ _).trans p.eb),?_⟩
  intro eq
  have h := LinearMap.congr_fun eq a
  simp only [pair,LinearMap.comp_apply,g.reversed p.aa,map_neg,
    g.fixed ((g.sym _ _).trans p.ab : g.dot b a = 0),LinearMap.id_apply] at h
  have r := congrArg (fun x => g.dot a x) h
  norm_num [p.aa] at r

theorem remembers_iff : g.Remembers ↔ g.Three := by
  refine ⟨remembers_three,?_⟩
  rintro ⟨e,a,b,p⟩
  have ne : e ≠ 0 := by intro z; have d := p.ee; simp [z] at d
  exact ⟨e,fun P => P = LinearMap.id,ne,p.forgets _,_,p.moves.1.reach,fun eq => p.moves.2 (eq.mpr rfl)⟩

end
end Radar.Metric
