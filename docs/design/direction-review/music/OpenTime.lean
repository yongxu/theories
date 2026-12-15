import OpenRise

/-! A lower bound on the waiting time to *any* large response,
not just on the time of our particular witness. -/
set_option autoImplicit false
noncomputable section
namespace Music.Band
open Set Real Music.Chain
variable {x : Run} {T e t : ℝ}

private theorem floorSlow (p : Live x T) (i : Start x e) (he : e ∈ Icc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) : -(2*e) ≤ x.c t := by
  have k := falls (f := fun v => (-(2*e) - x.c v) * exp v) (T := T) (fun v hv => by
    obtain ⟨_,_,_,_,_,dc,_⟩ := p v hv
    refine ⟨_,(dc.const_sub (-(2*e))).mul (hasDerivAt_exp v), ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right (p.bounds i he hv).2.2.2.2.1 (exp_pos v).le]) ht
  obtain ⟨_,_,_,_,_,c,_⟩ := i
  simp only [c,exp_zero,mul_one] at k
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (k.trans (by linarith [he.1])) (exp_pos t))

theorem Live.delay (p : Live x T) (i : Start x e) (he : e ∈ Icc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) : |x.b t-e| ≤ 3*e*t := by
  have speed (v : ℝ) (hv : v ∈ Icc (0:ℝ) T) :
      |(x.d v - x.a v)*x.c v| ≤ 3*e := by
    have m := p.bounds i he hv
    have fast : |x.d v - x.a v| ≤ 3/2 :=
      abs_le.mpr ⟨by linarith [m.2.1],m.2.2.2.2.2⟩
    have slow : |x.c v| ≤ 2*e := abs_le.mpr ⟨floorSlow p i he hv,p.ceiling i he hv⟩
    rw [abs_mul]
    linarith only [mul_le_mul fast slow (abs_nonneg _) (by norm_num)]
  have start := i.2.2.2.1
  rw [abs_le]
  constructor
  · have k := falls (f := fun v => -x.b v - 3*e*v) (T := T) (fun v hv => by
      obtain ⟨_,_,_,b,_⟩ := p v hv
      refine ⟨_,b.neg.sub ((hasDerivAt_id' v).const_mul (3*e)), ?_⟩
      linarith only [(abs_le.mp (speed v hv)).1]) ht
    simp only [start] at k
    linarith
  · have k := falls (f := fun v => x.b v - 3*e*v) (T := T) (fun v hv => by
      obtain ⟨_,_,_,b,_⟩ := p v hv
      refine ⟨_,b.sub ((hasDerivAt_id' v).const_mul (3*e)), ?_⟩
      linarith only [(abs_le.mp (speed v hv)).2]) ht
    simp only [start] at k
    linarith

theorem Live.waitForQuarter (p : Live x T) (i : Start x e) (he : e ∈ Icc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) (large : 1/4 ≤ |x.b t|) : 1/24 ≤ e*t := by
  have k := p.delay i he ht
  have m := abs_add_le (x.b t-e) e
  rw [sub_add_cancel,abs_of_nonneg he.1] at m
  linarith [he.2]

theorem Live.noSeed (p : Live x T) (i : Start x 0) (ht : t ∈ Icc (0:ℝ) T) :
    x.b t = 0 := by
  simpa using p.delay i (by constructor <;> norm_num) ht

end Music.Band
