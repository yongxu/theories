import AfterSound
import Mathlib.Tactic.NormNum

/-! Contrast two stopping times on the very same solutions. -/
set_option autoImplicit false
noncomputable section
namespace Music
open Real

def pairForce (d : ℕ) (t : ℝ) := (tone 336 t + tone (336+d) t)^2

private theorem expandPair (d : ℕ) :
    pairForce d = fun t => tone 0 t + (1/2) * (tone 672 t + tone (672+d+d) t)
      + tone (672+d) t + tone d t := by
  funext t
  unfold pairForce tone
  rw [show (↑(672+d+d) : ℝ)*t = 2*(↑(336+d)*t) by push_cast; ring,
      show ((672 : ℕ) : ℝ)*t = 2*(((336 : ℕ) : ℝ)*t) by push_cast; ring,
      show (↑(672+d) : ℝ)*t = ↑(336+d)*t + ((336 : ℕ) : ℝ)*t by push_cast; ring,
      show (d : ℝ)*t = ↑(336+d)*t - ((336 : ℕ) : ℝ)*t by push_cast; ring,
      cos_sub, cos_add, cos_two_mul, cos_two_mul, Nat.cast_zero, zero_mul, cos_zero]
  ring

private theorem shortTwo :
    ∃ r k, Ends 6 (pairForce 2) (π/6) r k ∧ 1/10 < r := by
  have off6 (n : ℕ) (ne : n ≠ 6) := offAt ne (π/6)
  have h := (((off6 0 (by decide)).add
    (((off6 672 (by decide)).add (off6 676 (by decide))).scale (1/2))).add
      (off6 674 (by decide))).add (off6 2 (by decide))
  rw [expandPair]
  refine ⟨_, _, h, ?_⟩
  have hc (n : ℕ) (x : ℝ) (e : (n : ℝ)*(π/6) = x + (56 : ℕ)*(2*π)) :
      cos ((n : ℝ)*(π/6)) = cos x := by rw [e,cos_add_nat_mul_two_pi]
  rw [hc 672 0 (by push_cast; ring), hc 676 (π - π/3) (by push_cast; ring),
    hc 674 (π/3) (by push_cast; ring), cos_pi_sub, cos_pi_div_three,
    show ((2 : ℕ) : ℝ)*(π/6) = π/3 by push_cast; ring, cos_pi_div_three,
    show ((6 : ℕ) : ℝ)*(π/6) = π by push_cast; ring, cos_pi]
  norm_num

private theorem shortSix :
    ∃ r, Ends 6 (pairForce 6) (π/6) r (-π/12) ∧ 0 < r ∧ r < 1/18 := by
  have off6 (n : ℕ) (ne : n ≠ 6) := offAt ne (π/6)
  have h := (((off6 0 (by decide)).add
    (((off6 672 (by decide)).add (off6 684 (by decide))).scale (1/2))).add
      (off6 678 (by decide))).add (onAt (m := 6) (by decide) (π/6))
  rw [expandPair]
  rw [show ((672 : ℕ) : ℝ)*(π/6) = (56 : ℕ)*(2*π) by push_cast; ring,
    show ((684 : ℕ) : ℝ)*(π/6) = (57 : ℕ)*(2*π) by push_cast; ring,
    show ((678 : ℕ) : ℝ)*(π/6) = π + (56 : ℕ)*(2*π) by push_cast; ring,
    show ((6 : ℕ) : ℝ)*(π/6) = π by push_cast; ring,
    cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi] at h
  simp only [cos_nat_mul_two_pi,sin_end,cos_pi,sin_pi,Nat.cast_zero,zero_mul,
    sin_zero,cos_zero,neg_zero,sub_zero,zero_div,mul_zero,add_zero,zero_add] at h
  have split : ∃ r k, Ends 6 (fun t => tone 0 t + (1/2)*(tone 672 t + tone 684 t)
      + tone 678 t + tone 6 t) (π/6) r k ∧ k = -π/12 ∧ 0 < r ∧ r < 1/18 := by
    refine ⟨_,_,h,?_,?_,?_⟩ <;> norm_num
  obtain ⟨r,_,hr,rfl,hb⟩ := split
  exact ⟨r,hr,hb⟩

theorem stopEarlier :
    ∃ x v y w, Motion 6 (pairForce 2) x v ∧ Motion 6 (pairForce 6) y w ∧
      x 0 = 0 ∧ v 0 = 0 ∧ y 0 = 0 ∧ w 0 = 0 ∧
      energy2 6 (y (π/6)) (w (π/6)) < energy2 6 (x (π/6)) (v (π/6)) ∧
      energy2 6 (x (2*π)) (v (2*π)) < energy2 6 (y (2*π)) (w (2*π)) := by
  obtain ⟨r,k,⟨x,v,h,hx,hv,ex,ev⟩,hr⟩ := shortTwo
  obtain ⟨s,⟨y,w,g,gy,gw,ey,ew⟩,hs,hs'⟩ := shortSix
  have full (d : ℕ) : Finish 6 (pairForce d) 0 (if d = 6 then π else 0) := by
    simpa [pairForce,Kick] using together (m := 6) (n := 336) (by decide) (by decide) d 1 1
  have first : Finish 6 (pairForce 2) (x (2*π)) (v (2*π)) := ⟨x,v,h,hx,hv,rfl,rfl⟩
  have second : Finish 6 (pairForce 6) (y (2*π)) (w (2*π)) := ⟨y,w,g,gy,gw,rfl,rfl⟩
  obtain ⟨a,b⟩ := first.unique (full 2)
  obtain ⟨c,d⟩ := second.unique (full 6)
  refine ⟨x,v,y,w,h,g,hx,hv,gy,gw,?_,?_⟩
  · rw [ex,ev,ey,ew]
    unfold energy2
    have pr : π^2 ≤ 4^2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    have cr : (1/10 : ℝ)^2 < r^2 := by nlinarith
    have cs : s^2 < (1/18 : ℝ)^2 := by nlinarith
    push_cast
    nlinarith [sq_nonneg k]
  · rw [a,b,c,d]
    norm_num [energy2]
    exact pow_pos pi_pos _

end Music
