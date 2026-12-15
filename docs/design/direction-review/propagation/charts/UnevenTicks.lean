import ClockRooms

/-! Select a device and a bounded positive rate factor for
each center and signed step. Repeated queries with these same
arguments use the same event. No rate is in the record. -/
namespace Radar.CausalCuts
noncomputable section
open Filter Topology Set
variable {U : Type*} [PseudoMetricSpace U] {R : U → U → Prop} {W V H : U → ℝ → U}
  {x : U} {a b c d l h : ℝ}

theorem ClockBounds.either (s : ClockBounds R W x a b) (t : ClockBounds R V x c d)
    (use : ∀ y r, H y r = W y r ∨ H y r = V y r) :
    ClockBounds R H x (min a c) (max b d) := by
  refine ⟨lt_min s.small t.small,t.large.trans_le (le_max_right _ _),?_,?_⟩
  · intro K k
    filter_upwards [s.near K k,t.near K k,self_mem_nhdsWithin] with r m n p
    intro y i
    have q : 0 < r := p
    have b' := mul_le_mul_of_nonneg_right (le_max_left b d) q.le
    have d' := mul_le_mul_of_nonneg_right (le_max_right b d) q.le
    obtain ⟨e,f,g⟩ := m y i
    obtain ⟨j,k,w⟩ := n y i
    refine ⟨?_,?_,?_⟩
    · rcases use y (-r) with u|u <;> rw [u]
      · exact e.trans_le b'
      exact j.trans_le d'
    · rcases use y r with u|u <;> rw [u]
      · exact f.trans_le b'
      exact k.trans_le d'
    intro z u
    have v := g z (u.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) q.le))
    have l := w z (u.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) q.le))
    constructor
    · rcases use y (-r) with e|e <;> rw [e]
      · exact v.1
      exact l.1
    rcases use y r with e|e <;> rw [e]
    · exact v.2
    exact l.2
  filter_upwards [s.span,t.span,self_mem_nhdsWithin] with r m n p
  intro y i u
  have q : 0 < r := p
  rcases use x r with e|e <;> rw [e] at u
  · exact (m y i u).trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) q.le)
  exact (n y i u).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) q.le)

theorem uniform_ticks {P : ℝ → Prop} (p : 0 < h) (t : ∀ᶠ r in 𝓝[>] (0:ℝ), P r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s, 0 < s → s ≤ h*r → P s := by
  obtain ⟨w,q,e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp t
  filter_upwards [(rescale_pos p).eventually
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds q))] with r j
  exact fun s k m => e ⟨k,m.trans_lt j⟩

theorem ClockBounds.retime (s : ClockBounds R W x a b) (p : 0 < l) (le : l ≤ h)
    (use : ∀ y t, ∃ u ∈ Icc l h, H y t = W y (u*t)) :
    ClockBounds R H x (a*l) (b*h) := by
  have q := p.trans_le le
  refine ⟨mul_pos s.small p,mul_pos s.large q,?_,?_⟩
  · intro K k
    filter_upwards [uniform_ticks q (s.near (K/l) (div_pos k p)),self_mem_nhdsWithin] with r m pr
    intro y i
    have rp : 0 < r := pr
    have good (u) (e : u ∈ Icc l h) :
        dist (W y (-(u*r))) y < b*h*r ∧ dist (W y (u*r)) y < b*h*r ∧
        ∀ z, dist z y < a*l*r → R (W y (-(u*r))) z ∧ R z (W y (u*r)) := by
      have up := mul_le_mul_of_nonneg_right e.2 rp.le
      have low := mul_le_mul_of_nonneg_right e.1 rp.le
      have y' : dist y x < K/l*(u*r) := by
        apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left low (div_pos k p).le)
        rwa [← mul_assoc,div_mul_cancel₀ _ p.ne']
      obtain ⟨d,f,g⟩ := m _ (mul_pos (p.trans_le e.1) rp) up y y'
      have j := mul_le_mul_of_nonneg_left up s.large.le
      simp only [mul_assoc]
      exact ⟨d.trans_le j,f.trans_le j,fun z t =>
        g z (t.trans_le (mul_le_mul_of_nonneg_left low s.small.le))⟩
    obtain ⟨u,e,j⟩ := use y (-r)
    obtain ⟨v,f,k'⟩ := use y r
    rw [mul_neg] at j
    rw [Step,j,k']
    exact ⟨(good u e).1,(good v f).2.1,fun z t =>
      ⟨((good u e).2.2 z t).1,((good v f).2.2 z t).2⟩⟩
  filter_upwards [uniform_ticks q s.span,self_mem_nhdsWithin] with r m pr
  intro y i j
  have rp : 0 < r := pr
  obtain ⟨u,e,z⟩ := use x r
  rw [z] at j
  have up := mul_le_mul_of_nonneg_right e.2 rp.le
  rw [mul_assoc]
  exact (m _ (mul_pos (p.trans_le e.1) rp) up y i j).trans_le
    (mul_le_mul_of_nonneg_left up s.large.le)

end
end Radar.CausalCuts
