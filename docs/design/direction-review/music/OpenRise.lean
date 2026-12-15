import OpenBand

/-! No stop, change of coefficients, new input or clearing of a mode.
A half-unit of accumulated slow amplitude is a witness, not a control. -/
set_option autoImplicit false
noncomputable section
namespace Music.Band
open Set Real Music.Chain
variable {x : Run} {T e t u : ℝ}

private theorem initDrive (i : Start x e) : drive x 0 = e := by
  obtain ⟨z,y,a,b,d,_⟩ := i
  simp [drive,z,y,a,b,d]

private theorem inT (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) t) :
    u ∈ Icc (0:ℝ) T := ⟨hu.1,hu.2.trans ht.2⟩

private theorem slow (p : Live x T) (i : Start x e) (ht : t ∈ Icc (0:ℝ) T)
    (h : ∀ v ∈ Icc (0:ℝ) t, 0 ≤ drive x v) : 0 ≤ x.c t := by
  have k := falls (f := fun v => -(x.c v * exp v)) (T := t) (fun v hv => by
    obtain ⟨_,_,_,_,_,dc,_⟩ := p v (inT ht hv)
    refine ⟨_,(dc.mul (hasDerivAt_exp v)).neg, ?_⟩
    nlinarith only [mul_nonneg (h v hv) (exp_pos v).le]) ⟨ht.1,le_rfl⟩
  obtain ⟨_,_,_,_,_,c,_⟩ := i
  simp only [c,zero_mul,neg_zero,neg_nonpos] at k
  exact nonneg_of_mul_nonneg_left k (exp_pos t)

theorem Live.ceiling (p : Live x T) (i : Start x e) (he : e ∈ Icc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) : x.c t ≤ 2*e := by
  have k := falls (f := fun v => (x.c v - 2*e) * exp v) (T := T) (fun v hv => by
    obtain ⟨_,_,_,_,_,dc,_⟩ := p v hv
    refine ⟨_,(dc.sub_const (2*e)).mul (hasDerivAt_exp v), ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right (p.bounds i he hv).2.2.2.1 (exp_pos v).le]) ht
  obtain ⟨_,_,_,_,_,c,_⟩ := i
  simp only [c,exp_zero,mul_one] at k
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (k.trans (by linarith [he.1])) (exp_pos t))

-- Stop the *proof* at the first F=e/4, or use the entire interval.
private theorem firstLevel (p : Live x T) (i : Start x e) (he : 0 < e) (hT : 0 ≤ T) :
    ∃ s ∈ Icc (0:ℝ) T, (∀ v ∈ Icc (0:ℝ) s, e/4 ≤ drive x v) ∧
      (drive x s = e/4 ∨ s = T) := by
  have cont : ContinuousOn (drive x) (Icc (0:ℝ) T) :=
    fun _ hv => (p.slope hv).continuousAt.continuousWithinAt
  let S := {v ∈ Icc (0:ℝ) T | drive x v = e/4}
  have mid (v : ℝ) (hv : v ∈ Icc (0:ℝ) T) (bad : drive x v < e/4) :
      ∃ r ∈ S, r ≤ v := by
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc' hv.1
      (cont.mono (Icc_subset_Icc_right hv.2))
      (show e/4 ∈ Icc (drive x v) (drive x 0) from ⟨bad.le, by rw [initDrive i]; linarith⟩)
    exact ⟨r,⟨inT hv hr,eq⟩,hr.2⟩
  by_cases non : S.Nonempty
  · have closed : IsClosed S := isClosed_Icc.isClosed_eq cont continuousOn_const
    obtain ⟨s,⟨hs,eq⟩,least⟩ := (isCompact_Icc.of_isClosed_subset closed
      (show S ⊆ Icc (0:ℝ) T from fun _ h => h.1)).exists_isLeast non
    refine ⟨s,hs,fun v hv => ?_,Or.inl eq⟩
    by_contra! bad
    obtain ⟨r,hr,le⟩ := mid v (inT hs hv) bad
    have hvs := le_antisymm hv.2 ((least hr).trans le)
    rw [hvs,eq] at bad
    exact (lt_irrefl _) bad
  · refine ⟨T,⟨hT,le_rfl⟩,fun v hv => ?_,Or.inr rfl⟩
    by_contra! bad
    obtain ⟨r,hr,_⟩ := mid v hv bad
    exact non ⟨r,hr⟩

private theorem reach (p : Live x T) (i : Start x e) (he : e ∈ Ioc (0:ℝ) (1/8))
    (enough : 4 ≤ e*T) :
    ∃ t ∈ Icc (0:ℝ) T, x.q t = 1/2 ∧ ∀ v ∈ Icc (0:ℝ) t, 0 ≤ x.c v := by
  have hT : 0 ≤ T := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ e*T) he.1
  obtain ⟨s,hs,hf,stop⟩ := firstLevel p i he.1 hT
  have pos (v : ℝ) (hv : v ∈ Icc (0:ℝ) s) : 0 ≤ x.c v :=
    slow p i (inT hs hv) (fun w hw => le_trans (by linarith [he.1]) (hf w (inT hv hw)))
  have he' : e ∈ Icc (0:ℝ) (1/8) := ⟨he.1.le,he.2⟩
  have c := i.2.2.2.2.2.1
  have q := i.2.2.2.2.2.2
  have big : 1/2 ≤ x.q s := by
    rcases stop with eq | eq
    · have k := falls (f := fun v => -drive x v - (3*e/2)*x.q v) (T := s) (fun v hv => by
        obtain ⟨_,_,_,_,_,_,dq⟩ := p v (inT hs hv)
        refine ⟨_,(p.slope (inT hs hv)).neg.sub (dq.const_mul _), ?_⟩
        nlinarith only [mul_le_mul_of_nonneg_right (p.bounds i he' (inT hs hv)).1
          (pos v hv)]) ⟨hs.1,le_rfl⟩
      simp only [eq,initDrive i,q] at k
      apply le_of_mul_le_mul_left _ he.1
      linarith
    · have k := falls (f := fun v => e/4*v - x.c v - x.q v) (T := s) (fun v hv => by
        obtain ⟨_,_,_,_,_,dc,dq⟩ := p v (inT hs hv)
        refine ⟨_,(((hasDerivAt_id' v).const_mul (e/4)).sub dc).sub dq, ?_⟩
        linarith [hf v hv]) ⟨hs.1,le_rfl⟩
      simp only [q,c] at k
      rw [← eq] at enough
      linarith [p.ceiling i he' hs,he.2]
  have cont : ContinuousOn x.q (Icc (0:ℝ) s) :=
    fun v hv => (p v (inT hs hv)).2.2.2.2.2.2.continuousAt.continuousWithinAt
  obtain ⟨t,ht,hq⟩ := intermediate_value_Icc hs.1 cont
    (show (1/2:ℝ) ∈ Icc (x.q 0) (x.q s) from ⟨by rw [q]; norm_num,big⟩)
  exact ⟨t,inT hs ht,hq,fun v hv => pos v (inT ht hv)⟩

private theorem turn (p : Live x T) (i : Start x e) (he : e ∈ Icc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) (pos : ∀ v ∈ Icc (0:ℝ) t, 0 ≤ x.c v) :
    x.b t ≤ e - x.q t + 3/4*x.q t^3 := by
  have low (v : ℝ) (hv : v ∈ Icc (0:ℝ) t) : e - 3/2*x.q v ≤ x.b v := by
    have k := falls (f := fun r => -x.b r - 3/2*x.q r) (T := t) (fun r hr => by
      obtain ⟨_,_,_,b,_,_,q⟩ := p r (inT ht hr)
      refine ⟨_,b.neg.sub (q.const_mul (3/2)), ?_⟩
      nlinarith only [mul_le_mul_of_nonneg_right (p.bounds i he (inT ht hr)).2.1
        (pos r hr)]) hv
    obtain ⟨_,_,_,b,_,_,q⟩ := i
    simp only [b,q] at k
    linarith
  have speed (v : ℝ) (hv : v ∈ Icc (0:ℝ) t) : x.d v - x.a v ≤ -1 + 9/4*x.q v^2 := by
    have k := falls (f := fun r => x.d r - x.a r - 9/4*x.q r^2) (T := t) (fun r hr => by
      obtain ⟨_,_,a,_,d,_,q⟩ := p r (inT ht hr)
      refine ⟨_,(d.sub a).sub ((q.pow 2).const_mul (9/4)), ?_⟩
      have upper : x.y r - 2*x.b r ≤ 9/2*x.q r := by
        linarith [low r hr,(p.bounds i he (inT ht hr)).2.2.1,he.1]
      nlinarith only [mul_le_mul_of_nonneg_right upper (pos r hr)]) hv
    obtain ⟨_,_,a,_,d,_,q⟩ := i
    simp only [a,d,q] at k
    linarith
  have k := falls (f := fun v => x.b v + x.q v - 3/4*x.q v^3) (T := t) (fun v hv => by
    obtain ⟨_,_,_,b,_,_,q⟩ := p v (inT ht hv)
    refine ⟨_,(b.add q).sub ((q.pow 3).const_mul (3/4)), ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right (speed v hv) (pos v hv)]) ⟨ht.1,le_rfl⟩
  obtain ⟨_,_,_,b,_,_,q⟩ := i
  simp only [b,q] at k
  linarith

theorem Live.growth (p : Live x T) (i : Start x e) (he : e ∈ Ioc (0:ℝ) (1/8))
    (enough : 4 ≤ e*T) :
    ∃ t ∈ Icc (0:ℝ) T, 1/4 ≤ e*t ∧ x.q t = 1/2 ∧ x.b t < -1/4 := by
  obtain ⟨t,ht,hq,pos⟩ := reach p i he enough
  have he' : e ∈ Icc (0:ℝ) (1/8) := ⟨he.1.le,he.2⟩
  have bound := turn p i he' ht pos
  rw [hq] at bound
  refine ⟨t,ht,?_,hq,by linarith [he.2]⟩
  have k := falls (f := fun v => x.q v - 2*e*v) (T := T) (fun v hv => by
    obtain ⟨_,_,_,_,_,_,q⟩ := p v hv
    refine ⟨_,q.sub ((hasDerivAt_id' v).const_mul (2*e)), ?_⟩
    linarith [p.ceiling i he' hv]) ht
  obtain ⟨_,_,_,_,_,_,q⟩ := i
  simp only [q,hq] at k
  linarith

end Music.Band
