import SheetAlone

/-! Remove even an a priori bound on the duration of the observed
record. A repeated positive increment followed by further gain
forces selection before the end of the pulse. -/
namespace Radar.Optics.Sheet
noncomputable section
open Maxwell.Cone Set

variable {j s t u w a : ℝ} {C : ℝ → ℝ}

theorem quiet {x : ℝ} (e : x ≤ 0 ∨ 1 ≤ x) : flashes x = 0 := by
  apply not_ne_iff.mp
  intro h
  have p := lit_time ((flashes_on x).mp h)
  exact e.elim p.1.not_ge p.2.not_ge

theorem continues (p : 0 < j) (s : ℝ) : 0 < Mass.amount j flashes s := by
  rcases le_total 0 s with a|a
  · exact Mass.amount_pos p _ a
  have h : Mass.amount j flashes 0 = Mass.amount j flashes s := by
    apply flat_on a
    intro t i
    simpa [quiet (.inl i.2)] using Mass.amount_rate j smooth_flashes.continuous t
  rw [← h]
  exact Mass.amount_pos p _ le_rfl

theorem always_ticks (p : 0 < j) : StrictMono (totalTo (nearRate j)) := by
  have k : Continuous (Mass.amount j flashes) := (Mass.fromPulse j smooth_flashes).smooth.continuous
  have d : Continuous (nearRate j) := (continuous_const.mul k).sqrt
  exact fun s t l => sub_pos.mp (increases d l fun y _ =>
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (continues p y)))

theorem within_signal (m : StrictMono C) (p : 0 < a) (b : ℝ)
    (k : Pick C (units a b nearCount) s u w t) : InRun s u w t := by
  obtain ⟨l,h,r,e,q,f,g⟩ := k
  have j := m.lt_iff_lt.mp l
  have i := m.lt_iff_lt.mp h
  have z := m.lt_iff_lt.mp r
  have ss : nearCount 0 < nearCount s := by
    apply (mul_lt_mul_iff_right₀ p).mp
    unfold units at f e
    linarith only [f,e]
  have tt : nearCount t < nearCount 1 := by
    have e' : nearCount 0 < nearCount u := by simpa [units,mul_lt_mul_iff_right₀ p] using e
    have q' : nearCount u = nearCount w := by simpa [units,mul_right_inj' p.ne'] using q
    have a₀ : 0 < u := by
      by_contra! v
      apply e'.ne
      apply flat_on v
      intro t d
      simpa [atRest,quiet (.inl d.2)] using total_deriv (smooth_rest smooth_flashes.continuous) t
    have a₁ : w < 1 := by
      by_contra! v
      have a₂ : nearCount t = nearCount w := by
        apply flat_on z.le
        intro x d
        simpa [atRest,quiet (.inr (v.trans d.1))] using
          total_deriv (smooth_rest smooth_flashes.continuous) x
      unfold units at g e
      rw [a₂,← q'] at g
      linarith only [g,e]
    have a₂ := halt_level (near_halt a₀.le i a₁.le e' q')
    have o : nearCount 0 = 0 := by simp [nearCount,totalTo]
    apply (mul_lt_mul_iff_right₀ p).mp
    unfold units at g e
    nlinarith only [g,e,congrArg (fun x => a*x) a₂,congrArg (fun x => a*x) o]
  have y : 0 < s := by
    by_contra! u
    apply ss.ne
    apply flat_on u
    intro t d
    simpa [atRest,quiet (.inl d.2)] using total_deriv (smooth_rest smooth_flashes.continuous) t
  have x : t < 1 := by
    by_contra! u
    apply tt.ne
    apply flat_on u
    intro t d
    simpa [atRest,quiet (.inr d.1)] using total_deriv (smooth_rest smooth_flashes.continuous) t
  unfold InRun
  simp only [mem_Icc]
  exact ⟨⟨y.le,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,x.le⟩⟩

end
end Radar.Optics.Sheet
