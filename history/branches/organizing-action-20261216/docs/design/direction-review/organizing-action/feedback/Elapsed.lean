import LastChance

/-! The fixed-length construction meets the one-clock bound,
even against competitors with variable length and arbitrary
choices of when to sense or stop. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem serial_of_fits {m q k n a t : Nat} {p : Bool → Plan}
    (ok : Fits m q k n p) (before : a ≤ t) (start : k+q ≤ a) (endBy : n+q ≤ t) :
    Serial m a t p := by
  obtain ⟨⟨_,paid,read,fixed,yes⟩,cheap⟩ := ok
  unfold perform at paid yes
  refine ⟨before,?_,read,fixed,?_⟩
  · intro h sm b
    have limit := cheap b h sm
    obtain ⟨len,back⟩ := paid h sm b
    exact ⟨by unfold elapsed; omega,back⟩
  · intro h sm b
    have limit := cheap b h sm
    apply stays _ fixed _ _ _ k
    rw [have_time a k h (p b) (by omega)]
    exact yes h sm b

theorem serial_iff (m a t : Nat) :
    (∃ p, Serial m a t p) ↔
      a ≤ t ∧ 2*m+1 ≤ a ∧ 2 ≤ t ∧ 3*m ≤ t ∧ (0 < m → 4 ≤ t) := by
  refine ⟨fun ⟨_,ok⟩ => one_clock_bound ok,?_⟩
  rintro ⟨order,early,two,late,four⟩
  by_cases big : 2 ≤ m
  · have yes : Price m m (m+1) (2*m) := by unfold Price Budget; omega
    exact ⟨_,serial_of_fits (achieve _ _ _ _ yes) order (by omega) (by omega)⟩
  · have yes : Price m 0 (2*m+1) (2*m+2) := by unfold Price Budget; omega
    exact ⟨_,serial_of_fits (achieve _ _ _ _ yes) order (by omega) (by omega)⟩

/-- A writer that never checks spends exactly its emissions.
For m≥2 the only possible saving on the full visit is the last
unit of rounding when m is odd. -/
theorem one_tick (m : Nat) (big : 2 ≤ m) :
    (∃ p, Serial m (2*m+1) (3*m) p) ∧
    ((∃ encode, ByBeat m (2*m+1) (3*m) encode) ↔ m%2 = 0) ∧
    (∃ encode, ByBeat m (2*m+1) (3*m+m%2) encode) := by
  rw [serial_iff,by_beat_iff,by_beat_iff]
  omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
