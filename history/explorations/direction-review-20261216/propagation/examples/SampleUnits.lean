import SheetSample

/-! At a single event the four curvature readings share a unit.
Allow an independent energy gain. Two dimensionless ratios classify
the entire record in the illuminated sector with positive transverse
sectional value and equal axial and transverse readings. -/
namespace Radar.Optics.Sheet.Sample
noncomputable section
variable (s t : Sample)

def units (u e : ℝ) : Sample :=
  ⟨u*s.main,u*s.ahead,u*s.aside,u*s.axial,e*s.energy⟩

def same := ∃ u e, 0 < u ∧ 0 < e ∧ s.units u e = t

def signal := s.radiation/s.plane
def background := s.offset/s.plane

theorem moves (u e : ℝ) :
    (s.units u e).radiation = u*s.radiation ∧
    (s.units u e).mixed = u*s.mixed ∧ (s.units u e).plane = u*s.plane ∧
    (s.units u e).bend = u*s.bend ∧ (s.units u e).offset = u*s.offset := by
  simp only [units,bend,radiation,offset,mixed,plane]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem invariant (p : s.same t) : s.signal = t.signal ∧ s.background = t.background := by
  obtain ⟨u,e,r,_,eq⟩ := p
  obtain ⟨a,_,b,_,d⟩ := s.moves u e
  rw [← eq,signal,signal,background,background,a,b,d,mul_div_mul_left _ _ r.ne',
    mul_div_mul_left _ _ r.ne']
  exact ⟨rfl,rfl⟩

theorem reconstruct (a : s.radiation = t.radiation) (b : s.offset = t.offset)
    (c : s.plane = t.plane) (d : s.axial = t.axial) (e : s.energy = t.energy) : s = t := by
  cases s
  cases t
  dsimp only [radiation,offset,mixed,plane] at a b c d e
  congr 1 <;> linarith only [a,b,c,d,e]

theorem complete (a : 0 < s.plane) (b : 0 < t.plane)
    (c : 0 < s.energy) (d : 0 < t.energy)
    (i : s.axial = s.plane) (k : t.axial = t.plane) :
    s.same t ↔ s.signal = t.signal ∧ s.background = t.background := by
  refine ⟨s.invariant t,?_⟩
  rintro ⟨p,q⟩
  unfold signal at p
  unfold background at q
  have r := (div_eq_div_iff a.ne' b.ne').mp p
  have z := (div_eq_div_iff a.ne' b.ne').mp q
  let u := t.plane/s.plane
  let e := t.energy/s.energy
  obtain ⟨x,_,l,_,y⟩ := s.moves u e
  unfold u at x l y
  refine ⟨u,e,div_pos b a,div_pos d c,reconstruct _ _ ?_ ?_ ?_ ?_ ?_⟩
  · rw [x,div_mul_eq_mul_div,div_eq_iff a.ne',mul_comm,r]
  · rw [y,div_mul_eq_mul_div,div_eq_iff a.ne',mul_comm,z]
  · rw [l,div_mul_cancel₀ _ a.ne']
  · change t.plane/s.plane*s.axial = _
    rw [i,k,div_mul_cancel₀ _ a.ne']
  exact div_mul_cancel₀ _ c.ne'

end
end Radar.Optics.Sheet.Sample
