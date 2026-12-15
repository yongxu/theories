import FourthShift

/-! An arbitrary quartic remainder with a limit suffices.
No derivative of the echo function away from the common launch
is required. Write the two displays at scales u and v in the
same units and change the order of the two experiments. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Expansion

def err (B : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  (F t-t-t^2-B*t^3)/t^4

def step (F : ℝ → ℝ) (u δ t : ℝ) := F (u*t)/u + δ*t^4

def rate (B : ℝ) (F : ℝ → ℝ) (u δ t : ℝ) :=
  u+t*(B*u^2 + (err B F (u*t)*u^3+δ)*t)

def rel (B : ℝ) (F : ℝ → ℝ) (u δ t : ℝ) :=
  1+t*rate B F u δ t

def mix (B : ℝ) (F : ℝ → ℝ) (u v δ t : ℝ) :=
  let c := err B F (u*t)*u^3+δ
  let L := rate B F u δ t
  let R := rel B F u δ t
  c + v*(2*(B*u^2+c*t)+L^2)+B*v^2*L*(R^2+R+1)+
    err B F (v*step F u δ t)*v^3*R^4

def finalTerm (B C u v δ : ℝ) :=
  C*u^3+δ+v*(2*(B*u^2)+u^2)+B*v^2*u*(1^2+1+1)+C*v^3

variable {F : ℝ → ℝ} {B C u v t : ℝ}

theorem shift (B : ℝ) (F : ℝ → ℝ) (δ : ℝ) (i : 0 < u) (j : 0 < t) :
    step F u δ t = t*rel B F u δ t := by
  unfold step rel rate err
  field_simp
  ring

theorem expand (B : ℝ) (F : ℝ → ℝ) (δ : ℝ) (i : 0 < u) (j : 0 < v)
    (k : 0 < t) (l : 0 < step F u δ t) :
    step F v 0 (step F u δ t) =
      t+(u+v)*t^2+(B*(u^2+v^2)+2*u*v)*t^3+mix B F u v δ t*t^4 := by
  have a := shift B F 0 j l
  let R := rel B F u δ t
  let L := rate B F u δ t
  let c := err B F (u*t)*u^3+δ
  let e := err B F (v*step F u δ t)
  let y := step F u δ t
  have b : step F v 0 y = y+v*y^2+B*v^2*y^3+e*v^3*y^4 := by
    rw [a]
    change y * (1 + y*(v+y*(B*v^2+(e*v^3+0)*y))) = _
    ring
  have r : R = 1+t*L := rfl
  have m : L = u+t*(B*u^2+c*t) := rfl
  have w : y = t*R := shift B F δ i k
  rw [b]
  change y+v*y^2+B*v^2*y^3+e*v^3*y^4 =
    t+(u+v)*t^2+(B*(u^2+v^2)+2*u*v)*t^3+
      (c+v*(2*(B*u^2+c*t)+L^2)+B*v^2*L*(R^2+R+1)+e*v^3*R^4)*t^4
  rw [w,r,m]
  ring

theorem forward (i : 0 < u) : Tendsto (fun t => u*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have a : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using a.const_mul u
  filter_upwards [self_mem_nhdsWithin] with t k
  exact mul_pos i k

variable (h : Tendsto (err B F) (𝓝[>] 0) (𝓝 C))
include h

theorem rate_limit (δ : ℝ) (i : 0 < u) : Tendsto (rate B F u δ) (𝓝[>] 0) (𝓝 u) := by
  have a : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have f := h.comp (forward i)
  simpa only [zero_mul,add_zero] using
    (a.mul ((((f.mul_const (u^3)).add_const δ).mul a).const_add (B*u^2))).const_add u

theorem rel_limit (δ : ℝ) (i : 0 < u) : Tendsto (rel B F u δ) (𝓝[>] 0) (𝓝 1) := by
  have a : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa only [zero_mul,add_zero] using
    (a.mul (rate_limit h δ i)).const_add 1

theorem step_limit (δ : ℝ) (i : 0 < u) :
    Tendsto (step F u δ) (𝓝[>] 0) (𝓝[>] 0) := by
  have a : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have b := rel_limit h δ i
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have q := a.mul b
    rw [zero_mul] at q
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with t k
    exact (shift B F δ i k).symm
  filter_upwards [self_mem_nhdsWithin,b.eventually (lt_mem_nhds zero_lt_one)] with t j k
  exact (shift B F δ i j).symm ▸ mul_pos (show 0 < t from j) k

theorem mix_limit (δ : ℝ) (i : 0 < u) (j : 0 < v) :
    Tendsto (mix B F u v δ) (𝓝[>] 0) (𝓝 (finalTerm B C u v δ)) := by
  have a : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have b := rate_limit h δ i
  have c := rel_limit h δ i
  have f := ((h.comp (forward i)).mul_const (u^3)).add_const δ
  have g := h.comp ((forward j).comp (step_limit h δ i))
  have r := (((f.mul a).const_add (B*u^2)).const_mul 2).add (b.pow 2)
  have q := (((b.const_mul (B*v^2)).mul (((c.pow 2).add c).add_const 1)))
  simpa only [finalTerm,mul_zero,add_zero,one_pow,mul_one] using
    (((f.add (r.const_mul v)).add q).add ((g.mul_const (v^3)).mul (c.pow 4)))

end Expansion
end
end Radar.Radiation.Signal
