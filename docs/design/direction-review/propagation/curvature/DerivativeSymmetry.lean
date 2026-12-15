import Contract

/-! Both antisymmetries are retained by the covariant derivative.
Only the values of the identity on the open region are used. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

theorem D_opposite (h : x ∈ F.region) (u : W) {s t : U → ℝ}
    (a : ContDiffAt ℝ ∞ s x) (b : ContDiffAt ℝ ∞ t x)
    (eq : ∀ y ∈ F.region, s y + t y = 0) : F.D u s x + F.D u t x = 0 := by
  rw [← F.D_add a b,F.D_congr h (g := fun _ => 0) eq]
  simp [D]

theorem slot_first (y : U) (i j k l : W) :
    F.slot p j k y i l + F.slot p i k y j l = 0 := by
  simp only [slot_apply,F.skew p y i j k,map_neg,LinearMap.neg_apply,neg_add_cancel]

theorem slot_last (h : x ∈ F.region) (i j k l : W) :
    F.slot p j k x i l + F.slot p j l x i k = 0 := F.skew_last p h i j k l

theorem expand_nabla (h : x ∈ F.region) (u i j k l : W) :
    g.tensor (F.nabla p x u i j k) l =
      F.D u (fun y => F.slot p j k y i l) x -
        F.slot p j k x (F.omega p x u i) l - F.slot p j k x i (F.omega p x u l) -
        F.slot p (F.omega p x u j) k x i l - F.slot p j (F.omega p x u k) x i l :=
  F.cov_slot p h u j k i l

theorem nabla_first (h : x ∈ F.region) (u i j k l : W) :
    g.tensor (F.nabla p x u i j k) l + g.tensor (F.nabla p x u j i k) l = 0 := by
  have d := F.D_opposite h u (F.smooth_slot p h j k i l) (F.smooth_slot p h i k j l)
    (fun y _ => F.slot_first p y i j k l)
  rw [F.expand_nabla p h,F.expand_nabla p h]
  linarith only [d,F.slot_first p x (F.omega p x u i) j k l,
    F.slot_first p x i (F.omega p x u j) k l,F.slot_first p x i j (F.omega p x u k) l,
    F.slot_first p x i j k (F.omega p x u l)]

theorem nabla_last (h : x ∈ F.region) (u i j k l : W) :
    g.tensor (F.nabla p x u i j k) l + g.tensor (F.nabla p x u i j l) k = 0 := by
  have d := F.D_opposite h u (F.smooth_slot p h j k i l) (F.smooth_slot p h j l i k)
    (fun _ hy => F.slot_last p hy i j k l)
  rw [F.expand_nabla p h,F.expand_nabla p h]
  linarith only [d,F.slot_last p h (F.omega p x u i) j k l,
    F.slot_last p h i (F.omega p x u j) k l,F.slot_last p h i j (F.omega p x u k) l,
    F.slot_last p h i j k (F.omega p x u l)]

end
end Radar.LocalFrame
