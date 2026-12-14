import Magnify

/-! Span, size and additivity pin down the geometry. Even changing
the space of instruments cannot change its real dimension. -/
namespace Relay
noncomputable section
open Set Filter Topology
variable {G V U : Type*} [AddCommGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
  (a : G →+ V) (b : G →+ U)

theorem joint (full : Submodule.span ℝ (range a) = ⊤) (x : V) :
    ∃ y, (x,y) ∈ Submodule.span ℝ (range (a.prod b)) := by
  have h : x ∈ Submodule.span ℝ (range a) := by rw [full]; trivial
  let H := Submodule.span ℝ (range (a.prod b))
  induction h using Submodule.span_induction with
  | mem v h =>
    obtain ⟨k,rfl⟩ := h
    exact ⟨b k,Submodule.subset_span ⟨k,rfl⟩⟩
  | zero => exact ⟨0,H.zero_mem⟩
  | add _ _ _ _ p q =>
    obtain ⟨v,z⟩ := p
    obtain ⟨w,t⟩ := q
    exact ⟨v+w,H.add_mem z t⟩
  | smul c _ _ p =>
    obtain ⟨v,z⟩ := p
    exact ⟨c • v,H.smul_mem c z⟩

theorem same_size (size : ∀ x, ‖a x‖ = ‖b x‖) {z : V × U}
    (m : z ∈ Submodule.span ℝ (range (a.prod b))) : ‖z.1‖ = ‖z.2‖ := by
  obtain ⟨x,t⟩ := magnify _ m
  apply tendsto_nhds_unique t.fst_nhds.norm
  refine t.snd_nhds.norm.congr' (Eventually.of_forall ?_)
  intro n
  change ‖(n:ℝ)⁻¹ • b (x n)‖ = ‖(n:ℝ)⁻¹ • a (x n)‖
  rw [norm_smul,norm_smul,size]

theorem rigid (full : Submodule.span ℝ (range a) = ⊤)
    (onto : Submodule.span ℝ (range b) = ⊤) (size : ∀ x, ‖a x‖ = ‖b x‖) :
    ∃ F : V ≃ₗᵢ[ℝ] U, ∀ x, F (a x) = b x := by
  let H := Submodule.span ℝ (range (a.prod b))
  have unique {v : V} {x y : U} (p : (v,x) ∈ H) (q : (v,y) ∈ H) : x = y := by
    have eq := same_size a b size (H.sub_mem p q)
    simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero] at eq
    exact sub_eq_zero.mp (norm_eq_zero.mp eq.symm)
  choose f good using joint a b full
  have atSites (x) : f (a x) = b x :=
    unique (good _) (Submodule.subset_span ⟨x,rfl⟩)
  let L : V →ₗᵢ[ℝ] U := {
    toFun := f
    map_add' x y := unique (good _) (H.add_mem (good _) (good _))
    map_smul' c x := unique (good _) (H.smul_mem c (good _))
    norm_map' x := (same_size a b size (good x)).symm }
  have sur : Function.Surjective L := by
    change Function.Surjective L.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← onto]
    exact Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact ⟨a x,atSites x⟩)
  exact ⟨LinearIsometryEquiv.ofSurjective L sur,atSites⟩

end
end Relay
