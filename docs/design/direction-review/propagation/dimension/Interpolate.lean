import HandoffCode

/-! Remove the finite activity restriction on a moving apparatus.
Any finite list of input readings of an arbitrary continuous frame
can still be reproduced exactly by a finite product of turns. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

theorem spare_list (g : Metric V) (inf : ¬ FiniteDimensional ℝ V) (F : Finset V) :
    ∃ w, g.dot w w = 1 ∧ ∀ x ∈ F, g.dot w x = 0 := by
  classical
  let A : V →ₗ[ℝ] (↥F → ℝ) := LinearMap.pi (fun i => g.dot i.val)
  have fail : ¬ Function.Injective A := fun j => inf (FiniteDimensional.of_injective A j)
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨x,y,h,n⟩ := fail
  have zero : A (x-y) = 0 := by rw [map_sub,h,sub_self]
  refine ⟨unit (x-y),g.dot_unit (sub_ne_zero.mpr n),fun z i => g.unit_normal ?_⟩
  rw [g.sym]
  exact congrFun zero ⟨z,i⟩

theorem interpolate (f : g.Frame e) (F : Finset V) :
    ∃ P, g.Reach e P ∧ ∀ x ∈ F, P x = f.atTime 1 x := by
  classical
  by_cases fin : FiniteDimensional ℝ V
  · exact ⟨_,⟨f,⊤,inferInstance,fun _ _ => Submodule.mem_top,rfl⟩,fun _ _ => rfl⟩
  induction F using Finset.induction_on with
  | empty => exact ⟨_,Turn.still.reach,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨P,r,h⟩ := ih
    let A := f.atTime 1
    by_cases agree : P x = A x
    · refine ⟨P,r,?_⟩
      simpa using And.intro agree h
    obtain ⟨w,ww,z⟩ := g.spare_list fin (insert e ((insert x s).image A))
    have we := z e (Finset.mem_insert_self _ _)
    have wz (y) (j : y ∈ insert x s) : g.dot w (A y) = 0 :=
      z _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j))
    let u := unit (P x + -(A x))
    have n : P x + -(A x) ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr agree
    have un : g.dot u u = 1 := g.dot_unit n
    have ue : g.dot u e = 0 := by
      apply g.unit_normal
      have d := r.turn.preserves x e
      rw [r.turn.axis] at d
      have t := f.iso 1 x e
      rw [f.axis] at t
      simp [A,d,t]
    have move : g.mirror u (P x) = A x := by
      have eq : g.dot (P x) (P x) = g.dot (-A x) (-A x) := by
        simp only [r.turn.preserves,map_neg,LinearMap.neg_apply,neg_neg]
        exact (f.iso 1 x x).symm
      simpa only [neg_neg] using g.bisect_equal eq n
    refine ⟨_,r.add_pair un ww ue we,?_⟩
    intro y i
    change g.mirror w (g.mirror u (P y)) = A y
    rw [← g.fixed (wz y i)]
    apply congrArg (g.mirror w)
    rcases Finset.mem_insert.mp i with rfl|j
    · exact move
    have o : g.dot u (A y) = 0 := by
      apply g.unit_normal
      have t : g.dot (P x) (A y) = g.dot x y := by
        rw [show A y = P y from (h _ j).symm,r.turn.preserves]
      rw [map_add,LinearMap.add_apply,map_neg,LinearMap.neg_apply,t,f.iso,add_neg_cancel]
    rw [show P y = A y from h y j,g.fixed o]

end
end Radar.Metric
