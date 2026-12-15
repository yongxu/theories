import FewestPulses

/-! The full local causal interval of the three-pulse experiment
shrinks to the initial event. Intermediate points on all allowed
signal routes are constrained by the same estimate. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {F : LocalFrame (ℝ × V) (ℝ × V)} {C R : Clock F p} {s u : ℝ}

def Diamond (F : LocalFrame (ℝ × V) (ℝ × V)) (g : Metric V) (x z : W) :=
  {y | LocalFrame.Joined F.region (F.causal g) x y ∧
       LocalFrame.Joined F.region (F.causal g) y z}

theorem Echo.local_event (h : Echo C R s t) (i : u ∈ C.duration)
    {v : ℝ} (j : v ∈ C.duration) (m : u ≤ s) (n : t ≤ v) :
    ∃ r, First (C.pos s) R r ∧ First (R.pos r) C t ∧
      R.pos r ∈ Diamond F g (C.pos u) (C.pos v) := by
  obtain ⟨a,r,b,k⟩ := h
  exact ⟨r,b,k,((C.reach i a m).join b.2.1),k.2.1.join (C.reach k.1 j n)⟩

variable (p) {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)

def experimental (d : ℝ) :=
  Diamond (curved p).frame g ((falling p 0).pos (-arrival d)) ((falling p 0).pos (arrival d))

include h in
theorem small_interval : experimental p d ⊆ _root_.Metric.ball (0:W) (2*d) := by
  rintro y ⟨i,j⟩
  have a := needed p (A := curved p) i
  have b := needed p (A := curved p) j
  have u : (falling p 0).pos (-arrival d) = (-(2*sin d),0) := by
    change event e (-arrival d) 0 = _
    rw [event,send,← central,receive]
    simp [Y]
  have v : (falling p 0).pos (arrival d) = (2*sin d,0) := by
    change event e (arrival d) 0 = _
    rw [event,receive]
    simp [Y]
  rw [u] at a
  rw [v] at b
  change ‖(y-(-(2*sin d),0)).2‖ ≤ (y-(-(2*sin d),0)).1 at a
  change ‖((2*sin d,0)-y).2‖ ≤ ((2*sin d,0)-y).1 at b
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,zero_sub,norm_neg] at a b
  rw [_root_.Metric.mem_ball,dist_zero_right,Prod.norm_mk,max_lt_iff,Real.norm_eq_abs,abs_lt]
  exact ⟨⟨by linarith [sin_lt h.1,norm_nonneg y.2],by linarith [sin_lt h.1,norm_nonneg y.2]⟩,
    by linarith [sin_lt h.1]⟩

end
end Radar.Gradiometer
