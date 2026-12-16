import Congestion
import IntegerDates

/-! Fit a single calendar to the seven distinct coordinate times.
The coincident middle events at two different stations both have
the exact integer date zero, without a launch offset. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

open Filter Topology
variable {m k : ℕ → ℕ} {s r : ℝ}

def AtTime (d : ℕ → ℤ) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |(d i:ℝ) - (i:ℝ)*t| < i*ε

theorem fits_floor (t : ℝ) : AtTime (fun i => ⌊(i:ℝ)*t⌋) t := by
  intro ε e
  obtain ⟨b,q⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop b] with i u
  apply lt_trans _ ((div_lt_iff₀ e).mp (q.trans_le (Nat.cast_le.mpr u)))
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le ((i:ℝ)*t),Int.lt_floor_add_one ((i:ℝ)*t)]

theorem AtTime.neg {d : ℕ → ℤ} {t : ℝ} (p : AtTime d t) : AtTime (-d) (-t) := by
  intro ε e
  filter_upwards [p ε e] with i z
  rw [Pi.neg_apply,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact z

theorem Scales.fits (h : Scales m s) : AtTime (fun i => m i) s := by
  intro ε e
  filter_upwards [Metric.tendsto_nhds.mp h _ e,eventually_gt_atTop 0] with i p t
  have z : (0:ℝ) < i := Nat.cast_pos.mpr t
  rw [Real.dist_eq,show (m i:ℝ)/i-s = ((m i:ℝ)-i*s)/i by field_simp,abs_div,abs_of_pos z,
    div_lt_iff₀ z] at p
  simpa [mul_comm] using p

structure Calendar (s r : ℝ) (m k : ℕ → ℕ) where
  date : ℝ → ℕ → ℤ
  fits : ∀ t, AtTime (date t) t
  zero : date 0 = 0
  short : date s = fun i => (m i : ℤ)
  long : date r = fun i => (k i : ℤ)
  double : date (2*s) = fun i => ((2*m i : ℕ) : ℤ)
  negative : ∀ t, 0 < t → date (-t) = -date t

theorem calendar (h : Scales m s) (q : Scales k r) (p : 0 < s) (l : s < r) (v : r < 2*s) :
    Nonempty (Calendar s r m k) := by
  let f := fun t : ℝ =>
    if t = s then (fun i => (m i:ℤ)) else
    if t = r then (fun i => (k i:ℤ)) else
    if t = 2*s then (fun i => ((2*m i:ℕ):ℤ)) else (fun i : ℕ => ⌊(i:ℝ)*t⌋)
  have good (t : ℝ) : AtTime (f t) t := by
    unfold f
    split_ifs with a b c
    · exact a.symm ▸ h.fits
    · exact b.symm ▸ q.fits
    · exact c.symm ▸ h.twice.fits
    · exact fits_floor t
  let d := fun t : ℝ => if t < 0 then -f (-t) else f t
  have e : 0 < r := p.trans l
  have w := l.trans v
  have z : 0 < 2*s := p.trans w
  refine ⟨d,?_,?_,?_,?_,?_,?_⟩
  · intro t
    unfold d
    split
    · simpa using (good (-t)).neg
    · exact good t
  · ext i
    simp [d,f,p.ne,e.ne,z.ne]
  · simp [d,f,p.not_gt]
  · simp [d,f,e.not_gt,l.ne']
  · simp [d,f,z.not_gt,w.ne',v.ne']
  · intro t a
    simp [d,neg_lt_zero.mpr a,a.not_gt]

end
end Relay.TrackPlan
