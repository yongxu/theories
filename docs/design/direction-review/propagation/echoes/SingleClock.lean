import EchoConvexity
import WhatToKeep

/-! Three prearranged pulses, tagged for identification. Only the
central times are read. Both devices are freely falling and the
remote device returns the signal immediately. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)

def ThreeReplies {F : LocalFrame (ℝ × V) (ℝ × V)} (C R : Clock F p) (d : ℝ) :=
  Echo C R (-(arrival d)) 0 ∧ Echo C R (-d) d ∧ Echo C R 0 (arrival d)

include h

theorem prior_at :
    -arrival d ∈ (falling p 0).duration ∧
    First ((falling p 0).pos (-arrival d)) (falling p (mirror d)) (-d) ∧
    First ((falling p (mirror d)).pos (-d)) (falling p 0) 0 := by
  let C := falling p 0
  let R := falling p (mirror d)
  have a : -arrival d ∈ window := by
    constructor <;> linarith [(echo_fits h).1,(echo_fits h).2]
  have i := start_fits h
  have b := convex_region p
  have x (r : ℝ) : X (-d) r = -X d r := by simp [X,den,neg_div]
  have y (r : ℝ) : Y (-d) r = Y d r := by simp [Y,den]
  have z : X (-arrival d) 0 = -(2*sin d) := by
    rw [send,← central,receive]
  refine ⟨a,first b (C.inside _ a) R i p.ee (sine h) ?_,
    first b (R.inside _ i) C zero_in (opposite g p.ee) (sine h) ?_⟩
  · change event e (-d) (mirror d) - event e (-arrival d) 0 = _
    rw [event,event,x,y,(meets h).1,(meets h).2,z]
    simp [Y,Prod.mk_sub_mk,two_mul]
  · change event e 0 0 - event e (-d) (mirror d) = _
    rw [event,event,x,y,(meets h).1,(meets h).2]
    simp [X,Y,Prod.mk_sub_mk]

theorem prior : Echo (falling p 0) (falling p (mirror d)) (-(arrival d)) 0 :=
  ⟨(prior_at p h).1,-d,(prior_at p h).2⟩

theorem three_curved : ThreeReplies p (falling p 0) (falling p (mirror d)) d := by
  obtain ⟨a,b,i,j,m,n⟩ := curved_record p h
  exact ⟨prior p h,⟨a,0,i,j⟩,⟨b,d,m,n⟩⟩

theorem no_three_flat {A : Ruler W}
    {C R : Clock A.flat.frame p} (free : C.Free) (turn : R.Free) :
    ¬ ThreeReplies p C R d := by
  rintro ⟨a,b,c⟩
  have j := Echo.no_peak free turn a b c h.1 (later_than_first h)
  simp only [sub_neg_eq_add,sub_zero,zero_add,max_self,← two_mul] at j
  exact (sooner h).not_ge j

end
end Radar.Gradiometer
