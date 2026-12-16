import Descent

/-! Finite transverse turns include all isometries of finite active
rank that do not carry any nonzero vector to its antipode. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Module
variable {g} {P Q : V →ₗ[ℝ] V} {e : V}

theorem Turn.product (p : g.Turn e P) (q : g.Turn e Q) : g.Turn e (P.comp Q) := by
  induction p with
  | still => exact q
  | pair _ u v uu vv ue ve ih => exact .pair ih u v uu vv ue ve

theorem Turn.undo (p : g.Turn e P) :
    ∃ Q, g.Turn e Q ∧ (∀ x, Q (P x) = x) ∧ ∀ x, P (Q x) = x := by
  induction p with
  | still => exact ⟨_,.still,fun _ => rfl,fun _ => rfl⟩
  | pair _ u v uu vv ue ve ih =>
    obtain ⟨Q,q,l,r⟩ := ih
    refine ⟨_,q.product (pair_turn vv uu ve ue),fun x => ?_,fun x => ?_⟩
    · simp only [LinearMap.comp_apply,Radar.Metric.pair,g.twice vv,g.twice uu,l]
    · simp only [LinearMap.comp_apply,Radar.Metric.pair,r,g.twice uu,g.twice vv]

theorem near_identity (iso : ∀ a b, g.dot (P a) (P b) = g.dot a b)
    (fix : P e = e) (small : NoFlip P) [FiniteDimensional ℝ (Active P)] :
    g.Turn e P := by
  suffices ∀ n, ∀ R : V →ₗ[ℝ] V, (∀ a b, g.dot (R a) (R b) = g.dot a b) →
      R e = e → NoFlip R → FiniteDimensional ℝ (Active R) →
      finrank ℝ (Active R) < n → g.Turn e R from
    this (_+1) P iso fix small inferInstance (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro R r re d finite k
    by_cases z : ∃ x, x ∈ Active R ∧ x ≠ 0
    · obtain ⟨x,m,nx⟩ := z
      let a := unit (R x+x)
      let b := unit x
      have nz : R x+x ≠ 0 := fun eq => nx (d x (eq_neg_of_add_eq_zero_left eq))
      have aa : g.dot a a = 1 := g.dot_unit nz
      have bb : g.dot b b = 1 := g.dot_unit nx
      have xe := moved_normal r m re
      have ae : g.dot a e = 0 := by
        apply g.unit_normal
        have rx := r x e
        rw [re,xe] at rx
        rw [map_add,LinearMap.add_apply,rx,xe,add_zero]
      have be : g.dot b e = 0 := g.unit_normal xe
      let L := (g.pair a b).comp R
      have step : Active L < Active R := drops r m nx d
      have close := Submodule.finrank_lt_finrank_of_lt step
      have c := correct r nx d
      have bias : L e = e := by simp only [L,pair,LinearMap.comp_apply,re,g.fixed ae,g.fixed be]
      have p := ih L c.1 bias c.2.2 (Submodule.finiteDimensional_of_le step.le) (by omega)
      have eq : (g.pair b a).comp L = R := by
        ext y
        simp only [L,pair,LinearMap.comp_apply,g.twice bb,g.twice aa]
      rw [← eq]
      exact (pair_turn bb aa be ae).product p
    · push Not at z
      have h : R = LinearMap.id := LinearMap.ext (fun x => sub_eq_zero.mp (z (R x-x) ⟨x,rfl⟩))
      rw [h]
      exact .still

theorem transfer {W : Submodule ℝ V} [FiniteDimensional ℝ W]
    (p : g.Turn e P) (iso : ∀ a b, g.dot (Q a) (Q b) = g.dot a b)
    (qe : Q e = e) (pw : ∀ x, P x - x ∈ W) (qw : ∀ x, Q x - x ∈ W)
    (close : ∀ x, Q x = -P x → x = 0) : g.Turn e Q := by
  obtain ⟨S,s,u,v⟩ := p.undo
  let R := Q.comp S
  have w : Active R ≤ W := by
    rintro _ ⟨x,rfl⟩
    have z := W.sub_mem (qw (S x)) (pw (S x))
    rw [v,sub_sub_sub_cancel_right] at z
    exact z
  haveI := Submodule.finiteDimensional_of_le w
  have r : g.Turn e R := by
    apply near_identity
    · exact fun a b => (iso _ _).trans (s.preserves a b)
    · exact (congrArg Q s.axis).trans qe
    · intro x h
      have eq : S x = 0 := close _ (by rw [v]; exact h)
      exact (v x).symm.trans (by rw [eq,map_zero])
  have eq : R.comp P = Q := LinearMap.ext (fun x => congrArg Q (u x))
  exact eq ▸ r.product p

end
end Radar.Metric
