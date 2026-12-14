import NullForm
import Magnify

/-! An additive re-reading preserving future reachability in both
directions already preserves the null boundary. One clock calibration
then fixes the entire bilinear form. -/
namespace Radar
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Chart
variable (F : Chart V)

def Reflects := ∀ z, Future (F.act z) → Future z

def map : (ℝ × V) →ₗ[ℝ] (ℝ × V) := {
  F.act with map_smul' := F.linear }

theorem maps_null (h : F.Reflects) (x : V) :
    ‖(F.act (‖x‖,x)).2‖ = (F.act (‖x‖,x)).1 := by
  let z : ℝ × V := (‖x‖,x)
  let e : ℝ × V := (1,0)
  have valid : Future z := le_rfl
  refine le_antisymm (F.moves z valid) ?_
  by_contra! strict
  let A := (F.act z).1 - ‖(F.act z).2‖
  let B := (F.act e).1 + ‖(F.act e).2‖
  have a : 0 < A := sub_pos.mpr strict
  have b : 0 ≤ B := add_nonneg
    ((norm_nonneg _).trans (F.moves e (by simp [e,Future]))) (norm_nonneg _)
  let s := A / (B+1)
  have d : 0 < B+1 := by linarith
  have p : 0 < s := div_pos a d
  have small : s*B < A := by
    have q : s*(B+1) = A := div_mul_cancel₀ _ d.ne'
    linarith
  have fits : Future (F.act (z-s • e)) := by
    rw [Future,map_sub,F.linear,Prod.snd_sub,Prod.fst_sub,Prod.smul_snd,Prod.smul_fst,
      smul_eq_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos p]
    unfold A B at small
    linarith
  have k := h _ fits
  simp [Future,z,e] at k
  linarith

end Chart

namespace Metric
variable (g : Metric V)

theorem change_form (F : Chart V) (h : F.Reflects) (z w : ℝ × V) :
    g.tensor (F.act z) (F.act w) =
      g.tensor (F.act (1,0)) (F.act (1,0)) * g.tensor z w := by
  let q := (g.tensor.compl₁₂ F.map F.map)
  have sym : ∀ x y, q x y = q y x := fun x y => g.tensor_symm _ _
  have nulls : ∀ x : V, q (‖x‖,x) (‖x‖,x) = 0 := by
    intro x
    change g.tensor (F.act (‖x‖,x)) (F.act (‖x‖,x)) = 0
    rw [tensor_apply,g.square,F.maps_null h,sq,sub_self]
  have d := g.null_determines q sym nulls
  exact LinearMap.congr_fun (LinearMap.congr_fun d z) w

theorem calibration (F : Chart V) (h : F.Reflects)
    (unit : g.tensor (F.act (1,0)) (F.act (1,0)) = 1) (z w : ℝ × V) :
    g.tensor (F.act z) (F.act w) = g.tensor z w := by
  rw [g.change_form F h,unit,one_mul]

theorem oriented : Oriented g.tensor {z | Future z} where
  symmetric := g.tensor_symm
  closed := Relay.future_closed
  scales _ h _ p := Relay.future_scale h p
  sharp _ h k := Relay.pointed h k
  covers z h := by
    rcases le_total 0 z.1 with u|u
    · exact .inl ((g.future_iff _).mpr ⟨u,h⟩)
    · refine .inr ((g.future_iff _).mpr ⟨neg_nonneg.mpr u,?_⟩)
      change 0 ≤ g.tensor (-z) (-z)
      simpa

end Metric
end
end Radar
