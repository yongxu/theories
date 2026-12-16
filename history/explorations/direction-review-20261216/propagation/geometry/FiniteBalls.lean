import Measuring

/-! Finitely many stations in every bounded radar ball change
identifiability. Any other additive model is then a linear image.
No finite dimension or preferred generating set is assumed. -/
namespace Relay
noncomputable section
open Set
variable {G V U : Type*} [AddCommGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
  (a : G →+ V) (b : G →+ U)

def FiniteBalls := ∀ C : ℝ, {x | ‖a x‖ ≤ C}.Finite

theorem vanishes (h : FiniteBalls a) {y : U}
    (m : ((0,y) : V × U) ∈ Submodule.span ℝ (range (a.prod b))) : y = 0 := by
  by_contra ne
  obtain ⟨C,c,t⟩ := tracks_span _ m
  obtain ⟨R,le⟩ := ((h C).image (fun x => ‖b x‖)).bddAbove
  obtain ⟨n,r⟩ := exists_nat_gt ((R+C)/‖y‖)
  obtain ⟨x,p⟩ := t n
  rw [Prod.norm_def,max_le_iff] at p
  have first : ‖a x‖ ≤ C := by
    simpa using (show ‖a x - (n:ℝ) • (0:V)‖ ≤ C from p.1)
  have second : ‖b x - (n:ℝ) • y‖ ≤ C := p.2
  have bx : ‖b x‖ ≤ R := le ⟨x,first,rfl⟩
  have q := norm_sub_norm_le ((n:ℝ) • y) (b x)
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at q
  linarith [(div_lt_iff₀ (norm_pos_iff.mpr ne)).mp r]

theorem factors (h : FiniteBalls a) (full : Submodule.span ℝ (range a) = ⊤) :
    ∃ F : V →ₗ[ℝ] U, ∀ x, F (a x) = b x := by
  let H := Submodule.span ℝ (range (a.prod b))
  have unique {v : V} {x y : U} (p : (v,x) ∈ H) (q : (v,y) ∈ H) : x = y := by
    have d := H.sub_mem p q
    rw [Prod.mk_sub_mk,sub_self] at d
    exact sub_eq_zero.mp (vanishes a b h d)
  choose f good using joint a b full
  let L : V →ₗ[ℝ] U := {
    toFun := f
    map_add' x y := unique (good _) (H.add_mem (good _) (good _))
    map_smul' c x := unique (good _) (H.smul_mem c (good _)) }
  exact ⟨L,fun x => unique (good _) (Submodule.subset_span ⟨x,rfl⟩)⟩

theorem left_on_span (full : Submodule.span ℝ (range a) = ⊤)
    {F : V →ₗ[ℝ] U} {K : U →ₗ[ℝ] V}
    (pf : ∀ x, F (a x) = b x) (pk : ∀ x, K (b x) = a x) : Function.LeftInverse K F := by
  intro v
  have h : v ∈ Submodule.span ℝ (range a) := by rw [full]; trivial
  induction h using Submodule.span_induction with
  | mem _ m => obtain ⟨x,rfl⟩ := m; rw [pf,pk]
  | zero => simp
  | add _ _ _ _ x y => rw [map_add,map_add,x,y]
  | smul _ _ _ p => rw [map_smul,map_smul,p]

theorem finite_balls_unique (ha : FiniteBalls a) (hb : FiniteBalls b)
    (full : Submodule.span ℝ (range a) = ⊤) (onto : Submodule.span ℝ (range b) = ⊤) :
    ∃ F : V ≃ₗ[ℝ] U, ∀ x, F (a x) = b x := by
  obtain ⟨f,p⟩ := factors a b ha full
  obtain ⟨k,q⟩ := factors b a hb onto
  exact ⟨{ f with invFun := k
                  left_inv := left_on_span a b full p q
                  right_inv := left_on_span b a onto q p },p⟩

end
end Relay
