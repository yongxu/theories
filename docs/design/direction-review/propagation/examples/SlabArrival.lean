import SlabEnd
import LightBounce

/-! Any direct null leg reaches a timelike probe at its
unique first possible reception. A later reflection, a relay
chain or waiting cannot shorten the original round trip. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)

include p
theorem chord (s z x y : ℝ) :
    g.tensor (point e a s z y - point e a s z x) (point e a s z y - point e a s z x) =
      (y-x) * (elapsed s y - elapsed s x) + z^2*(y-x)^4/12 := by
  have h : point e a s z y - point e a s z x =
      (y-x) • O + (shift s z y-shift s z x) • K +
        (z*y^2/2-z*x^2/2) • ((0,a) : W) := by
    unfold point
    module
  rw [h,form p]
  unfold shift
  ring

variable [FiniteDimensional ℝ V]

theorem strictly (f : (scene p d).Probe 0 O z) (it : t ∈ f.domain) (iw : w ∈ f.domain)
    (n : 0 ≤ t) (m : t < w) : 0 < g.tensor (f.path w-f.path t) (f.path w-f.path t) := by
  have a := last p d f n it
  have b := last p d f (n.trans m.le) iw
  have v : readAt s t < readAt s w := by
    rw [← (grows d).lt_iff_lt,(runs d a).2,(runs d b).2]
    exact m
  rw [forced p d f n it a,forced p d f (n.trans m.le) iw b,chord p,(runs d a).2,(runs d b).2]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr v) (sub_pos.mpr m)) (by positivity)

theorem earliest (f : (scene p d).Probe 0 O z) (it : t ∈ f.domain) (iw : w ∈ f.domain)
    (n : 0 ≤ t) {x : ℝ × V} (h : (model g K d).frame.Reaches g x (f.path t))
    (c : g.tensor (f.path w - x) (f.path w - x) = 0) : w ≤ t := by
  by_contra! m
  have l := Gradiometer.needed p (A := model g K d) h
  have j := Gradiometer.needed p (A := model g K d) (stable p d f it iw m.le)
  have q := strictly p d f it iw n m
  have i : ‖(f.path w - f.path t).2‖ < (f.path w - f.path t).1 := by
    refine lt_of_le_of_ne j ?_
    intro r
    rw [Metric.tensor_apply,g.square,r,sq] at q
    linarith
  have y : ‖(f.path w-x).2‖ < (f.path w-x).1 := by
    rw [← sub_add_sub_cancel (f.path w) (f.path t) x,Prod.snd_add,Prod.fst_add]
    exact lt_of_le_of_lt (norm_add_le _ _) (add_lt_add_of_lt_of_le i l)
  rw [Metric.tensor_apply,g.square] at c
  nlinarith [norm_nonneg (f.path w - x).2]

theorem Direct.null {x y : ℝ × V} (v : Direct p d x y) : g.tensor (y-x) (y-x) = 0 := by
  have j := v.2.2 0 (left_mem_Icc.mpr zero_le_one)
  have k := j.2.2.1
  have b := factor_pos d j.1
  simp only [beamSpeed,map_smul,LinearMap.smul_apply,smul_eq_mul] at k
  exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_left b.ne')).resolve_left b.ne'

variable {P : (scene p d).Probe 0 (1,0) 1} {Q : (scene p d).Probe 0 (1,0) 0}

theorem first_return (ir : r ∈ P.domain) (iw : w ∈ Q.domain)
    (o : Direct p d (Q.path t) (P.path r)) (j : Direct p d (P.path r) (Q.path w))
    (n : 0 ≤ z) (q : viaProbe g P Q t z) : w ≤ z := by
  obtain ⟨_,iz,_,⟨y,⟨iy,u⟩,rfl⟩,a,b⟩ := q
  have h := earliest p d P iy ir u a (o.null)
  exact earliest p d Q iz iw n ((stable p d P ir iy h).join b) j.null

end
end Radar.Radiation.Signal
