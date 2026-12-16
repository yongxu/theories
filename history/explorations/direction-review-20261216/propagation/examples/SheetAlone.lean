import SheetWindow

/-! Once the model has been specified with zero cosmological
term the held station can make the prediction using just its own
two arms. This is a conditional prediction, not a test of the
whole field equation. -/
namespace Radar.Optics.Sheet
noncomputable section
open Maxwell.Cone Set

def solo (p : Sample) := p.main / p.axial + 1/2

theorem two_arms (p : Sample) (a : p.axial = p.plane) (u : p.offset = 0)
    (c : 0 < p.plane) : solo p = p.signal := by
  rw [solo,a,Sample.signal]
  have k : 2*p.main+p.plane = 2*p.radiation := by
    unfold Sample.offset Sample.mixed at u
    unfold Sample.radiation
    linarith
  field_simp
  linarith only [k]

theorem solo_units (p : Sample) {b : ℝ} (e : 0 < b) :
    b*p.main/(b*p.axial) + 1/2 = solo p := by rw [solo,mul_div_mul_left _ _ e.ne']

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  [FiniteDimensional ℝ V] (S : Sheet g) {b : ℝ × V} (d : S.Second b) (n : S.active = 2)
  {j a s t u w : ℝ} {C : ℝ → ℝ}

include d n

theorem own_arms (p : 0 < j) (e : 0 ≤ t) : solo (S.snapshot j t b) =
    (S.snapshot j t b).signal := by
  have i := S.rest_fits d n p e
  apply two_arms _ i.2.1 i.2.2
  rw [S.rest_plane d p e]
  exact mul_pos zero_lt_two (Mass.amount_pos p _ e)

theorem before_end (p : 0 < j) (m : StrictMonoOn C (Icc 0 1))
    (h : 0 < a) (k : ℝ) (i : InRun s u w t) (l : Pick C (units a k nearCount) s u w t) :
    let r := Real.sqrt (solo (S.snapshot j s b)/solo (S.snapshot j t b))
    1 < r ∧ r < 3 ∧ t < 1 ∧
    forecast r = (S.snapshot j 1 b).axial/(S.snapshot j 0 b).axial := by
  obtain ⟨rfl,rfl,_⟩ := picked m h k i l
  have z := S.predict d n p
  rw [S.own_arms d n p (by norm_num : (0:ℝ) ≤ 1/6),
    S.own_arms d n p (by norm_num : (0:ℝ) ≤ 5/6),
    (S.rest_fits d n p zero_le_one).2.1,(S.rest_fits d n p le_rfl).2.1]
  exact ⟨z.1,z.2.1,by norm_num,z.2.2⟩

end
end Radar.Optics.Sheet
