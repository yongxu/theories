import InteriorReturn

/-! The sharp differential condition: at each event the range of
the derivative contains some timelike vector. Its preimage is unspecified.
In particular the inverse map need not be supplied. -/
namespace Radar.Overlap
noncomputable section
open Filter Topology Set LocalFrame
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

variable {C : Overlap F H}

def HasTimeImage (C : Overlap F H) :=
  ∀ x ∈ F.region, ∃ v, ‖(C.pushed x v).2‖ < (C.pushed x v).1

theorem HasTimeImage.of_onto (C : Overlap F H)
    (d : ∀ x ∈ F.region, Function.Surjective (fderiv ℝ C.atPoint x)) : C.HasTimeImage := by
  intro x i
  obtain ⟨v,b⟩ := d x i (H.vec (C.atPoint x) (1,0))
  refine ⟨v,?_⟩
  simp [pushed,b,H.retract]

theorem SameCones.has_time (h : C.SameCones g) : C.HasTimeImage := by
  intro x i
  let w : W := C.matrix x (1,0)
  have p : 0 < g.tensor w w := h.positive i
  have s : Future w := (h.test i _).mp (show Future ((1,0) : W) by simp [Future])
  have u : 0 ≤ w.1 := (norm_nonneg _).trans s
  refine ⟨F.vec x (1,0),?_⟩
  change ‖w.2‖ < w.1
  rw [Metric.tensor_apply,g.square] at p
  nlinarith [norm_nonneg w.2]

namespace SameOrder
variable (p : C.SameOrder g)
include p

theorem reflects (short : F.Tight g) (i : x ∈ F.region)
    (time : ∃ w, ‖(C.pushed x w).2‖ < (C.pushed x w).1)
    (h : H.causal g (C.atPoint x) (fderiv ℝ C.atPoint x v)) : F.causal g x v := by
  obtain ⟨w,q⟩ := time
  have a : Future (C.pushed x v) := (H.causal_iff g _ _).mp h
  have b (t : ℝ) (u : 0 < t) :
      ‖(C.pushed x (v + t • w)).2‖ < (C.pushed x (v + t • w)).1 := by
    rw [map_add,map_smul]
    change ‖(C.pushed x v).2 + t • (C.pushed x w).2‖ <
      (C.pushed x v).1 + t * (C.pushed x w).1
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos u]
    exact add_lt_add_of_le_of_lt a (mul_lt_mul_of_pos_left q u)
  have r : Continuous (fun t : ℝ => v + t • w) := by fun_prop
  have s : Tendsto (fun t : ℝ => v + t • w) (𝓝[>] 0) (𝓝 v) := by
    simpa using (r.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply (causal_closed F g x).mem_of_tendsto s
  filter_upwards [self_mem_nhdsWithin] with t l
  exact short.causal_of_readable i (p.interior i (b t l))

theorem cones_iff (short : F.Tight g) (full : C.Filled g) :
    C.SameCones g ↔ C.HasTimeImage :=
  ⟨SameCones.has_time,fun t x i v => ⟨p.pushes short full i v,p.reflects short i (t x i)⟩⟩

end SameOrder
end
end Radar.Overlap
