import EchoExpansion

/-! Composition and rescaling of early returns. Only
the quadratic and cubic coefficients are needed. The inverse
rescaling is an accounting device, never an available signal. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Filter Topology Set

def correctionAt (f : ℝ → ℝ) (u t : ℝ) := (f t-t-u*t^2)/t^3

def normalized (f : ℝ → ℝ) (u t : ℝ) :=
  1+t*(u+t*correctionAt f u t)

variable {f F : ℝ → ℝ} {s a b C t : ℝ}

theorem reform (f : ℝ → ℝ) (a : ℝ) (i : 0 < t) :
    f t = t*normalized f a t := by
  unfold normalized correctionAt
  field_simp
  ring

theorem norm_limit (h : Tendsto (correctionAt f a) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (normalized f a) (𝓝[>] 0) (𝓝 1) := by
  have t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa only [zero_mul,add_zero] using (t.mul ((t.mul h).const_add a)).const_add 1

theorem identify (f : ℝ → ℝ) (a : ℝ) (i : 0 < t) :
    f t = t+a*t^2+correctionAt f a t*t^3 := by
  unfold correctionAt
  field_simp
  ring

theorem maps_right (h : Tendsto (correctionAt f a) (𝓝[>] 0) (𝓝 b)) :
    Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
  have v : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have w := norm_limit h
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have l := v.mul w
    rw [zero_mul] at l
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with t i
    exact (reform f a i).symm
  filter_upwards [self_mem_nhdsWithin,w.eventually (lt_mem_nhds zero_lt_one)] with t i j
  exact (reform f a i).symm ▸ mul_pos (show 0 < t from i) j

theorem grow (f g : ℝ → ℝ) (a u : ℝ) (i : 0 < t) (j : 0 < g t) :
    let R := normalized g u t
    let q := correctionAt g u t
    correctionAt (f ∘ g) (a+u) t =
      q + a*(u+t*q)*(R+1) + correctionAt f a (g t)*R^3 := by
  let P := correctionAt f a (g t)
  let R := normalized g u t
  let q := correctionAt g u t
  have h : g t = t*R := reform g u i
  have w : R = 1+t*(u+t*q) := rfl
  have z : f (g t) = g t+a*(g t)^2+P*(g t)^3 := identify f a j
  change (f (g t)-t-(a+u)*t^2)/t^3 = q + a*(u+t*q)*(R+1) + P*R^3
  rw [z,h,w]
  field_simp
  ring

theorem joined {g : ℝ → ℝ} {u v : ℝ}
    (h : Tendsto (correctionAt f a) (𝓝[>] 0) (𝓝 b))
    (k : Tendsto (correctionAt g u) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (correctionAt (f ∘ g) (a+u)) (𝓝[>] 0) (𝓝 (b+2*a*u+v)) := by
  have t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have m := maps_right k
  have r := norm_limit k
  have p := k.add ((((t.mul k).const_add u).const_mul a).mul (r.add_const 1))
  have e := p.add ((h.comp m).mul (r.pow 3))
  rw [show v+a*(u+0*v)*(1+1)+b*1^3 = b+2*a*u+v by ring] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin,m.eventually self_mem_nhdsWithin] with t i j
  exact (grow f g a u i j).symm

theorem scaled {M : ℝ} (i : 0 < M)
    (h : Tendsto (correctionAt f a) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (correctionAt (fun t => f (M*t)/M) (a*M)) (𝓝[>] 0) (𝓝 (b*M^2)) := by
  apply ((h.comp (Expansion.forward i)).mul_const (M^2)).congr'
  filter_upwards [self_mem_nhdsWithin] with t j
  change correctionAt f a (M*t) * M^2 = correctionAt _ _ _
  unfold correctionAt
  have o : 0 < t := j
  field_simp

theorem short (h : Tendsto (Expansion.err (1+s) F) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s)) := by
  have t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have b := (h.mul t).const_add (1+s)
  rw [mul_zero,add_zero] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with t j
  have i : 0 < t := j
  change 1+s+Expansion.err (1+s) F t*t = _
  unfold Expansion.err correctionAt
  field_simp
  ring

end
end Radar.Radiation.Signal.Menu
