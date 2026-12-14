import FramePath

/-! Conversely, pairs of reflections are continuously executable with
two extra active directions. No spatial dimension enters the class of
permitted operations. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Submodule
variable {g} {e u v : V} {P : V →ₗ[ℝ] V}

theorem along_pair (uu : g.dot u u = 1) (vv : g.dot v v = 1)
    (nz : u+v ≠ 0) (t : ℝ) : (1-t) • u + t • v ≠ 0 := by
  intro eq
  have h := eq_neg_of_add_eq_zero_left eq
  have d := congrArg (fun x => g.dot x x) h
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_neg,LinearMap.neg_apply,
    uu,vv] at d
  have half : t = 1/2 := by linarith
  rw [half] at eq
  apply nz
  calc
    _ = (2:ℝ) • ((1-1/2 : ℝ) • u + (1/2:ℝ) • v) := by module
    _ = _ := by rw [eq,smul_zero]

theorem mirror_cont {x n : ℝ → V} (cx : Continuous x) (cn : Continuous n) :
    Continuous fun t => g.mirror (n t) (x t) :=
  cx.sub ((continuous_const.mul (g.dot_cont cn cx)).smul cn)

theorem Reach.add_pair (p : g.Reach e P)
    (uu : g.dot u u = 1) (vv : g.dot v v = 1) (ue : g.dot u e = 0) (ve : g.dot v e = 0) :
    g.Reach e ((g.mirror v).comp ((g.mirror u).comp P)) := by
  by_cases nz : u+v = 0
  · have a := eq_neg_of_add_eq_zero_left nz
    have h : (g.mirror v).comp ((g.mirror u).comp P) = P := by
      ext x
      simp only [a,LinearMap.comp_apply,g.mirror_neg,g.twice vv]
    rw [h]
    exact p
  obtain ⟨f,W,finite,sub,rfl⟩ := p
  let y (t : ℝ) := (1-t) • u + t • v
  let n (t : ℝ) := unit (y t)
  have cy : Continuous y := by unfold y; fun_prop
  have cn : Continuous n :=
    (cy.norm.inv₀ fun t => norm_ne_zero_iff.mpr (along_pair uu vv nz t)).smul cy
  have nn (t : ℝ) : g.dot (n t) (n t) = 1 := g.dot_unit (along_pair uu vv nz t)
  have ne (t : ℝ) : g.dot (n t) e = 0 := g.unit_normal (by simp [y,ue,ve])
  have h₀ : n 0 = u := by simp [n,y,normalized g uu]
  have h₁ : n 1 = v := by simp [n,y,normalized g vv]
  let k : g.Frame e := {
    atTime := fun t => (g.mirror (n t)).comp ((g.mirror u).comp (f.atTime t))
    start := fun x => by simp only [LinearMap.comp_apply,f.start,h₀,g.twice uu]
    tracks := fun x => mirror_cont (mirror_cont (f.tracks x) continuous_const) cn
    axis := fun t => by simp only [LinearMap.comp_apply,f.axis,g.fixed ue,g.fixed (ne t)]
    iso := fun t a b => by
      simp only [LinearMap.comp_apply,g.isometry (nn t),g.isometry uu,f.iso]
  }
  let U := W ⊔ span ℝ ({u,v} : Set V)
  have uU : u ∈ U := (le_sup_right : span ℝ ({u,v}:Set V) ≤ U) (subset_span (by simp))
  have vU : v ∈ U := (le_sup_right : span ℝ ({u,v}:Set V) ≤ U) (subset_span (by simp))
  refine ⟨k,U,?_,fun t x => ?_,by simp only [k,h₁]⟩
  · haveI := FiniteDimensional.span_of_finite ℝ (Set.toFinite ({u,v} : Set V))
    exact Submodule.finiteDimensional_sup _ _
  · have nU : n t ∈ U := U.smul_mem _ (U.add_mem (U.smul_mem _ uU) (U.smul_mem _ vU))
    have fx : f.atTime t x - x ∈ U := (le_sup_left : W ≤ U) (sub _ _)
    simp only [k,LinearMap.comp_apply,mirror_apply]
    rw [sub_right_comm,sub_right_comm (f.atTime t x)]
    exact U.sub_mem (U.sub_mem fx (U.smul_mem _ uU)) (U.smul_mem _ nU)

theorem Turn.reach (p : g.Turn e P) : g.Reach e P := by
  induction p with
  | still =>
    exact ⟨Frame.still g e,⊥,inferInstance,fun t x => by simp [Frame.still],rfl⟩
  | pair _ _ _ uu vv ue ve ih => exact ih.add_pair uu vv ue ve

theorem reach_iff : g.Reach e P ↔ g.Turn e P := ⟨Reach.turn,Turn.reach⟩

end
end Radar.Metric
