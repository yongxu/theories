import SlabSeparation

/-! Two cuts for the charged reflection. The proof keeps
exact continuous remainders after the first three orders cancel.
Only the sign for sufficiently early departures is needed. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

def quartic (s : ℝ) := (71+90*s)/36

def middle (s h : ℝ) := h/2-1/4-11*s/24

def seam (s h x : ℝ) := x+x^2*(1/2+x*(1/3+s/2+x*middle s h))

def endAt (s h x : ℝ) := x+x^2*(1+x*(1+s+x*h))

def residual (s h x : ℝ) :=
  let B := 1+s
  let J := 1+x*(B+h*x)
  let U := 1+x*J
  let W := -s+x/3
  let V := 1+x*W
  h - s*(2*(B+h*x)+J^2) + J*(U^2+U+1)/3-2/3-W^2-B*W*(V^2+V+1)

theorem residual_id (s h x : ℝ) :
    elapsed s (endAt s h x) - elapsed s x - elapsed s x^2 - (1+s)*elapsed s x^3 =
      x^4 * residual s h x := by
  unfold endAt elapsed residual
  ring

theorem at_origin (s h : ℝ) : residual s h 0 = h+1/3 := by
  unfold residual
  ring

def endpointError (s h u : ℝ) :=
  (elapsed s (endAt s h (readAt s u)) - u - u^2 - (1+s)*u^3)/u^4

theorem endpoint_limit {s : ℝ} (d : s^2 = 1) (h : ℝ) :
    Tendsto (endpointError s h) (𝓝[>] 0) (𝓝 (h+1/3)) := by
  have b := read_d d (at_zero d).2
  rw [(at_zero d).1,show length s 0 = 1 by simp [length],one_pow,inv_one] at b
  have t : Tendsto (fun u => readAt s u/u) (𝓝[>] 0) (𝓝 1) := by
    simpa [(at_zero d).1,div_eq_mul_inv,mul_comm] using b.tendsto_slope_zero_right
  have j : ContinuousAt (residual s h) (readAt s 0) := by unfold residual;fun_prop
  have w := (j.tendsto.comp b.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [(at_zero d).1,at_origin] at w
  have e := (t.pow 4).mul w
  rw [one_pow,one_mul] at e
  apply e.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (at_zero d).2)] with u i
  change (readAt s u/u)^4 * residual s h (readAt s u) = endpointError s h u
  rw [div_pow,div_mul_eq_mul_div,← residual_id,(runs d i).2,endpointError]

end
end Radar.Radiation.Signal
