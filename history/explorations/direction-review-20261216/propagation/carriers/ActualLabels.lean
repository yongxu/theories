import FairExposure

/-! Actual finite exposures span the space. Two real linear
predictions agreeing on them agree everywhere. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

def label (D : Travel G) (a : G →+ V) (k : ℕ) (x : G) : ℝ × V := (D.exposure k x,a x)

structure Coordinates (D : Travel G) (a : G →+ V) : Prop where
  sync : D.gauge.Reciprocal
  full : Submodule.span ℝ (range a) = ⊤
  size : ∀ x, ‖a x‖ = D.gauge.radar.time x

theorem coordinates (D : Travel G) (s : D.gauge.Reciprocal) :
    D.Coordinates D.gauge.build.position :=
  ⟨s,D.gauge.build.generating,D.gauge.build.measured⟩

omit [NormedSpace ℝ V] in
theorem unit_label (D : Travel G) (a : G →+ V) : D.label a 1 0 = (1,0) := by
  simp [label,exposure,Gauge.drift]

theorem Coordinates.label_joins (b : D.Coordinates a) : D.Joins (D.label a) := by
  intro k x l y p q
  exact Prod.ext (D.exposure_joins b.sync k x l y p q) (map_add a x y)

theorem Coordinates.label_future (b : D.Coordinates a) (p : D.ticks x ≤ k) :
    Future (D.label a k x) := by
  have e : D.gauge.time x ≤ (k:ℝ) :=
    (show D.rate x ≤ (D.ticks x:ℝ) by
      simpa [bill] using D.no_larger x (n := 1) (by decide)).trans (Nat.cast_le.mpr p)
  change ‖a x‖ ≤ (k:ℝ) - D.gauge.drift x
  rw [b.size,le_sub_iff_add_le,← D.gauge.split]
  exact e

theorem label_decomp (D : Travel G) (a : G →+ V) (k : ℕ) (x : G) :
    D.label a k x = D.exposure k x • ((1,0) : ℝ × V) + (0,a x) := by
  simp [label,Prod.smul_mk]

theorem Coordinates.determine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : D.Coordinates a) {F H : (ℝ × V) →ₗ[ℝ] E}
    (e : ∀ k x, D.ticks x ≤ k → F (D.label a k x) = H (D.label a k x)) : F = H := by
  have t := e 1 0 (by simp [D.idle])
  rw [unit_label] at t
  have spatial (v : V) : F (0,v) = H (0,v) := by
    have s : v ∈ Submodule.span ℝ (range a) := by rw [b.full];trivial
    induction s using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x,rfl⟩ := hv
      have m := e _ x le_rfl
      rw [label_decomp,map_add,map_add,map_smul,map_smul,t] at m
      exact add_left_cancel m
    | zero => exact (map_zero F).trans (map_zero H).symm
    | add x y _ _ i j =>
      rw [show ((0,x+y):ℝ × V) = (0,x)+(0,y) by simp,map_add,map_add,i,j]
    | smul c x _ i =>
      rw [show ((0,c • x):ℝ × V) = c • ((0,x):ℝ × V) by simp [Prod.smul_mk],
        map_smul,map_smul,i]
  apply LinearMap.ext
  intro z
  rw [show z = z.1 • ((1,0):ℝ × V) + (0,z.2) by simp [Prod.smul_mk],
    map_add,map_add,map_smul,map_smul,t,spatial]

end
end Relay.Travel
