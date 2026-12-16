import FourthShift

/-! The outgoing and incoming legs have the same leading
residual at a common trial event. Its sign changes strictly at
the fourth coefficient, including the contributions of the field. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

def tail (s j k n r v x : ℝ) :=
  let L := k+x*n
  let H := 1/2+x*r
  let U := 1+x*H
  let C := 1+x*v
  let D := j+x*L
  L^2+2*j*n - 2*s*L*(D+j) + D^2*(-s*(H+v)+(U^2+U*C+C^2)/3)
    + (L*U^3 + j*H*(U^2+U+1))/3 - r - H^2*(U^2+2*U+3)/4

theorem tail_id (s j k n r v x : ℝ) (h : j^2 = 1/4)
    (u : 2*j*k-2*s*j^2+j/3-1/2 = 0)
    (y z : ℝ) (a : y = x+x^2*(1/2+x*r)) (b : z = x+x^2*v)
    (c : y-z = x^2*(j+x*(k+x*n))) :
    square s y z = x^6 * tail s j k n r v x := by
  have e : elapsed s y - elapsed s z =
      (y-z) * (1-s*(y+z)+(y^2+y*z+z^2)/3) := by
    unfold elapsed
    ring
  rw [square,e,c,a,b]
  unfold tail
  dsimp only
  linear_combination x^4*h + x^5*u

def outward (s h x : ℝ) :=
  tail s (1/2) (1/3+s/2) (middle s h) (1/3+s/2+x*middle s h) 0 x

def inward (s h x : ℝ) :=
  tail s (-1/2) (-(2/3+s/2)) (middle s h-h) (1/3+s/2+x*middle s h)
    (1+x*(1+s+x*h)) x

theorem legs (s h x : ℝ) :
    square s (seam s h x) x = x^6 * outward s h x ∧
      square s (seam s h x) (endAt s h x) = x^6 * inward s h x := by
  constructor
  · unfold outward
    apply tail_id <;> first | rfl | ring1 | (unfold seam; ring)
  unfold inward
  apply tail_id <;> first | rfl | ring1 | (unfold seam endAt; ring)

theorem leading {s : ℝ} (d : s^2 = 1) (h : ℝ) :
    outward s h 0 = (h-quartic s)/2 ∧ inward s h 0 = (h-quartic s)/2 := by
  rcases sq_eq_one_iff.mp d with rfl|rfl <;>
    (unfold outward inward tail middle quartic; constructor <;> ring)

theorem usable (s h : ℝ) : ∀ᶠ x in 𝓝[>] 0,
    0 < x ∧ x < seam s h x ∧ seam s h x < endAt s h x ∧ endAt s h x < 1 := by
  have a : Continuous (fun x => 1/2+x*(1/3+s/2+x*middle s h)) := by fun_prop
  have b : Continuous (fun x => 1+x*(1+s+x*h)) := by fun_prop
  have c : Continuous (endAt s h) := by unfold endAt;fun_prop
  have i := (a.continuousAt (x := 0)).eventually (lt_mem_nhds (by norm_num : (0:ℝ) <
    1/2+0*(1/3+s/2+0*middle s h)))
  have j := (a.continuousAt (x := 0)).eventually_lt (b.continuousAt (x := 0)) (by norm_num)
  have k := (c.continuousAt (x := 0)).eventually (gt_mem_nhds (by norm_num [endAt] :
    endAt s h 0 < 1))
  filter_upwards [self_mem_nhdsWithin, i.filter_mono nhdsWithin_le_nhds,
    j.filter_mono nhdsWithin_le_nhds,k.filter_mono nhdsWithin_le_nhds] with x hx u v w
  have xp : 0 < x := hx
  exact ⟨xp,lt_add_of_pos_right _ (mul_pos (sq_pos_of_pos xp) u),
    add_lt_add_right (mul_lt_mul_of_pos_left v (sq_pos_of_pos xp)) _,w⟩

end
end Radar.Radiation.Signal
