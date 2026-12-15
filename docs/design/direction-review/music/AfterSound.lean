import Resonance

/-! No fresh start for the first mode. Its freely evolving velocity
modulates a second source. Only the second mode starts at rest. -/
set_option autoImplicit false
noncomputable section
namespace Music
open Real
variable {m n p : ℕ} {F x y v w : ℝ → ℝ} {r k u z : ℝ}

theorem Motion.samePosition (a : Motion m F x v) (b : Motion m F y w)
    (hx : x 0 = y 0) (hv : v 0 = w 0) (t : ℝ) : x t = y t := by
  have flat (s : ℝ) : HasDerivAt (x - y) 0 s := by
    have h := (a s).1.sub (b s).1
    rwa [a.sameVelocity b hx hv s, sub_self] at h
  have h := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt)
    (fun s => (flat s).deriv) t 0
  exact sub_eq_zero.mp (by simpa [hx] using h)

/-- A quarter cycle shift exposes the error in using speed alone.
A resonant sine force leaves zero velocity and nonzero displacement. -/
theorem quarterTurn (hm : 0 < m) :
    Finish m (fun t => sin (m*t)) (-π / m) 0 := by
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨fun t => (sin (m*t) - m*t*cos (m*t)) / (2*(m : ℝ)^2),
    fun t => t*sin (m*t)/2, ?_, by simp, by simp, ?_, by simp [sin_end]⟩
  · intro t
    constructor
    · convert ((angle m t).sin.sub ((angle m t).mul
        (angle m t).cos)).div_const (2*(m : ℝ)^2) using 1
      field_simp
      ring
    · convert ((hasDerivAt_id' t).mul (angle m t).sin).div_const 2 using 1
      field_simp
      ring
  · simp only [sin_end,cos_nat_mul_two_pi]
    field_simp
    ring

theorem Finish.unique (a : Finish m F r k) (b : Finish m F u z) :
    r = u ∧ k = z := by
  obtain ⟨_,_,h,hx,hv,rfl,rfl⟩ := a
  obtain ⟨_,_,g,gy,gw,rfl,rfl⟩ := b
  exact ⟨h.samePosition g (hx.trans gy.symm) (hv.trans gw.symm) _,
    h.sameVelocity g (hx.trans gy.symm) (hv.trans gw.symm) _⟩

private theorem sineOff (hm : 0 < m) (h : n ≠ m) :
    Finish m (fun t => sin (n*t)) 0 0 := by
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have sq : (m : ℝ)^2 - (n : ℝ)^2 ≠ 0 := by
    have ne : (n : ℝ) ≠ m := by exact_mod_cast h
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    intro e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp e) with e | e
    · exact ne e.symm
    · linarith
  let D := ((m : ℝ)^2 - (n : ℝ)^2) * m
  refine ⟨fun t => (sin (n*t)*m - sin (m*t)*n)/D,
    fun t => (cos (n*t)*n*m - cos (m*t)*m*n)/D, ?_, by simp,
    by simp [mul_comm], by simp [sin_end], by simp only [cos_nat_mul_two_pi]; ring⟩
  intro t
  constructor
  · exact ((((angle n t).sin.mul_const (m : ℝ)).sub
      ((angle m t).sin.mul_const (n : ℝ))).div_const D)
  · convert (((((angle n t).cos.mul_const (n : ℝ)).mul_const (m : ℝ)).sub
      (((angle m t).cos.mul_const (m : ℝ)).mul_const (n : ℝ))).div_const D) using 1
    unfold D
    field_simp
    ring

def wave (n : ℕ) (a t : ℝ) := cos (n*t + a)

private theorem waveOff (hm : 0 < m) (hne : n ≠ m) (a : ℝ) :
    Finish m (wave n a) 0 0 := by
  have c : Finish m (tone n) 0 0 := off hne
  have h := (c.scale (cos a)).add ((sineOff hm hne).scale (-sin a))
  simp only [mul_zero, add_zero] at h
  convert h using 1
  funext t
  unfold wave tone
  rw [cos_add]
  ring

private theorem squareOff (hm : 0 < m) (hn : m < n) (a : ℝ) :
    Finish m (fun t => (wave n a t)^2) 0 0 := by
  have h := ((waveOff (n := 0) hm (by omega) 0).add
    (waveOff (n := n+n) hm (by omega) (2*a))).scale (1/2)
  simp only [add_zero, mul_zero] at h
  convert h using 1
  funext t
  unfold wave
  rw [show (↑(n+n) : ℝ)*t + 2*a = 2*(n*t+a) by push_cast; ring,
    cos_two_mul, Nat.cast_zero, zero_mul, add_zero, cos_zero]
  ring

private theorem waveAt (hm : 0 < m) (d : ℕ) (a : ℝ) :
    Finish m (wave d a) (if d = m then π*sin a/m else 0)
      (if d = m then π*cos a else 0) := by
  split
  · subst d
    have c : Finish m (tone m) 0 π := on hm
    have h := (c.scale (cos a)).add ((quarterTurn hm).scale (-sin a))
    convert h using 1
    · funext t
      unfold wave tone
      rw [cos_add]
      ring
    · ring
    · ring
  · exact waveOff hm (by assumption) a

/-- Arbitrary onset phases. The phases alter the state but the energy
of this pair is independent of them at a full window. -/
theorem phasePair (hm : 0 < m) (hn : m < n) (d : ℕ) (a b : ℝ) :
    Finish m (fun t => (wave n a t + wave (n+d) b t)^2)
      (if d = m then π*sin (b-a)/m else 0) (if d = m then π*cos (b-a) else 0) := by
  have h := (((squareOff hm hn a).add (squareOff (n := n+d) hm (by omega) b)).add
    (waveAt hm d (b-a))).add (waveOff (n := n+d+n) hm (by omega) (b+a))
  simp only [add_zero, zero_add] at h
  convert h using 1
  funext t
  unfold wave
  rw [show (↑(n+d+n) : ℝ)*t + (b+a) = (↑(n+d)*t+b) + (n*t+a) by push_cast; ring,
    show (d : ℝ)*t + (b-a) = (↑(n+d)*t+b) - (n*t+a) by push_cast; ring,
    cos_sub (↑(n+d)*t+b) (n*t+a), cos_add (↑(n+d)*t+b) (n*t+a)]
  ring

theorem shiftedPair (hm : 0 < m) (hn : m < n) :
    Finish m (fun t => (tone n t + sin (↑(n+m)*t))^2) (-π/m) 0 := by
  have h := phasePair hm hn m 0 (-(π/2))
  simpa [wave, tone, cos_add, cos_neg, sin_neg] using h

/-- The first mode evolves freely from both inherited coordinates. -/
private theorem free (hm : 0 < m) (r k : ℝ) :
    Motion m (fun _ => 0) (fun t => r * tone m t + k * sin (m*t) / m)
      (fun t => k * tone m t - m * r * sin (m*t)) := by
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  intro t
  unfold tone
  constructor
  · convert ((angle m t).cos.const_mul r).add
      (((angle m t).sin.const_mul k).div_const (m : ℝ)) using 1
    field_simp
    ring
  · convert ((angle m t).cos.const_mul k).sub
      ((angle m t).sin.const_mul (m * r)) using 1
    field_simp
    ring

/-- The second oscillator starts at rest. Only the source at p+m and
the first oscillator's live velocity enter its forcing term. -/
def Pass (m p : ℕ) (F : ℝ → ℝ) (u z : ℝ) : Prop :=
  ∃ x v y w, Motion m F x v ∧ x 0 = 0 ∧ v 0 = 0 ∧
    Motion m (fun _ => 0) y w ∧ y 0 = x (2*π) ∧ w 0 = v (2*π) ∧
    Finish (p+m+m) (fun t => 2 * w t * tone (p+m) t) u z

private theorem mixed (hm : 0 < m) (p : ℕ) (r k : ℝ) :
    Finish (p+m+m)
      (fun t => 2 * (k * tone m t - m * r * sin (m*t)) * tone (p+m) t)
      (m*r*π / ↑(p+m+m)) (k*π) := by
  have pos : 0 < p+m+m := by omega
  have ne : p ≠ p+m+m := by omega
  have a : Finish (p+m+m) (tone p) 0 0 := off ne
  have b : Finish (p+m+m) (tone (p+m+m)) 0 π := on pos
  have h := ((a.add b).scale k).add
    (((sineOff pos ne).add ((quarterTurn pos).scale (-1))).scale (m*r))
  simp only [zero_add, add_zero, mul_zero] at h
  convert h using 1
  · funext t
    unfold tone
    rw [show (↑(p+m+m) : ℝ) * t = ↑(p+m) * t + (m : ℝ) * t by push_cast; ring,
      show (p : ℝ) * t = ↑(p+m) * t - (m : ℝ) * t by push_cast; ring,
      cos_sub, cos_add, sin_sub, sin_add]
    ring
  · ring

/-- Arbitrary first-window endpoints, including a turning point. -/
theorem passIff (hm : 0 < m) (h : Finish m F r k) (p : ℕ) :
    Pass m p F u z ↔ u = m*r*π / ↑(p+m+m) ∧ z = k*π := by
  obtain ⟨x,v,a,hx,hv,ex,ev⟩ := h
  constructor
  · rintro ⟨x',v',y,w,b,hu,hr,c,hy,hw,last⟩
    have py : y 0 = r * tone m 0 + k * sin (m*0) / (m : ℝ) := by
      rw [hy,b.samePosition a (hu.trans hx.symm) (hr.trans hv.symm),ex]
      simp [tone]
    have pw : w 0 = k * tone m 0 - m * r * sin (m*0) := by
      rw [hw,b.sameVelocity a (hu.trans hx.symm) (hr.trans hv.symm),ev]
      simp [tone]
    have he : w = fun t => k * tone m t - m * r * sin (m*t) :=
      funext (c.sameVelocity (free hm r k) py pw)
    rw [he] at last
    exact last.unique (mixed hm p r k)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x,v,_,_,a,hx,hv,free hm r k,by simp [tone,ex],by simp [tone,ev],mixed hm p r k⟩

/-- Twice the normalized mechanical energy. The gain is externally powered. -/
def energy2 (m : ℕ) (r k : ℝ) := k^2 + (m*r)^2

theorem passEnergy (hm : 0 < m) (h : Finish m F r k) (q : Pass m p F u z) :
    energy2 (p+m+m) u z = π^2 * energy2 m r k := by
  have hp : 0 < (↑(p+m+m) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨rfl,rfl⟩ := (passIff hm h p).mp q
  unfold energy2
  field_simp

theorem pairEnergy (hm : 0 < m) (hn : m < n) (d : ℕ) (a b : ℝ)
    (h : Finish m (fun t => (wave n a t + wave (n+d) b t)^2) r k) :
    energy2 m r k = if d = m then π^2 else 0 := by
  obtain ⟨rfl,rfl⟩ := h.unique (phasePair hm hn d a b)
  unfold energy2
  split
  · have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [mul_div_cancel₀ _ pos.ne', mul_pow, mul_pow, ← mul_add,
      cos_sq_add_sin_sq, mul_one]
  · simp

end Music
