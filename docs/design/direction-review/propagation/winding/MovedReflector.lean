import MovingDevice
import FewestPulses

/-! Keep the central clock inertial and accelerate only the remote
device. Uniform proper acceleration suffices to fake the three
central records in the open flat chart. -/
namespace Radar.Gradiometer.Motion
noncomputable section
open Real Set Filter Topology
open Cylinder
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}

def hyperbolic (L : ℝ) (pos : 0 < L) : Change where
  read s := L*(exp (s/L) - 1)
  speed s := exp (s/L)
  zero := by simp
  rate s := by
    convert ((((hasDerivAt_id' s).div_const L).exp.sub_const 1).const_mul L) using 1
    field_simp
  pos _ := exp_pos _
  unit s := by rw [← exp_add,neg_div,add_neg_cancel,exp_zero]

variable {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)
include h

theorem traveller :
    ∃ (H : Change) (s : ℝ), H.read s = d ∧ H.read (-s) = d-arrival d := by
  have a := h.1
  have b := sub_pos.mpr (later_than_first h)
  have c := sub_pos.mpr (sooner h)
  let L := d*(arrival d-d)/(2*d-arrival d)
  have pos : 0 < L := by unfold L; positivity
  let s := L * log (d/(arrival d-d))
  have eq : exp (s/L) = d/(arrival d-d) := by
    rw [show s/L = log (d/(arrival d-d)) by unfold s; field_simp,exp_log (by positivity)]
  refine ⟨hyperbolic L pos,s,?_,?_⟩
  · change L * (exp (s/L)-1) = d
    rw [eq]
    unfold L
    rw [div_mul_eq_mul_div,(div_eq_iff c.ne')]
    field_simp [b.ne']
    ring
  · change L * (exp (-s/L)-1) = _
    rw [neg_div,exp_neg,eq]
    unfold L
    rw [div_mul_eq_mul_div,(div_eq_iff c.ne')]
    field_simp [b.ne']
    ring

theorem fake_reflector :
    ∃ C R : Clock (space V).flat.frame p, C.Free ∧ ¬ R.Free ∧
      ThreeReplies p C R d := by
  obtain ⟨H,s,a,b⟩ := traveller h
  let C := Cylinder.central p
  let R := H.ride p d
  have x : R.pos (-s) = point e (-arrival d) 0 := by
    simp [R,Change.ride,a,b]
  have y : R.pos 0 = point e (-d) d := by simp [R,Change.ride,H.zero]
  have z : R.pos s = point e 0 (arrival d) := by simp [R,Change.ride,a,b]
  have free : C.Free := line_free p _ _ _ _ _ _ _
  have three : ThreeReplies p C R d := by
    refine ⟨⟨mem_univ _,-s,?_,?_⟩,⟨mem_univ _,0,?_,?_⟩,⟨mem_univ _,s,?_,?_⟩⟩
    · unfold C
      rw [origin]
      apply null_hit x (mem_univ _)
      left
      exact ⟨rfl,by linarith [h.1,later_than_first h]⟩
    · rw [x]
      apply null_hit (origin p 0) (mem_univ _)
      right
      exact ⟨by linarith [h.1,later_than_first h],rfl⟩
    · unfold C
      rw [origin]
      exact null_hit y (mem_univ _) (.inl ⟨rfl,by linarith [h.1]⟩)
    · rw [y]
      exact null_hit (origin p d) (mem_univ _) (.inr ⟨by linarith [h.1],rfl⟩)
    · unfold C
      rw [origin]
      exact null_hit z (mem_univ _) (.inl ⟨rfl,by linarith [h.1,later_than_first h]⟩)
    · rw [z]
      exact null_hit (origin p _) (mem_univ _) (.inr ⟨by linarith [h.1,later_than_first h],rfl⟩)
  exact ⟨_,_,free,fun f => no_three_flat p h free f three,three⟩

end
end Radar.Gradiometer.Motion
