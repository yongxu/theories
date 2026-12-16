import Cycle

/-! What can a sender learn from the time until the receiver is free?
Only the two fixed routes may vary between the comparisons. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

def burden (n k : Nat) (different : Bool) : Nat :=
  (swing k - if n%2 = 0 ∨ different = false then 0 else 2).natAbs

theorem oriented (n k : Nat) (a b : Bool) :
    residue n k a b =
      orient b (swing k - if n%2 = 0 ∨ via a b = false then 0 else 2) := by
  cases a <;> cases b <;> by_cases e : n%2 = 0 <;>
    simp [residue,orient,via,e] <;> omega

theorem duration (n k : Nat) (a b : Bool) :
    (residue n k a b).natAbs = burden n k (via a b) := by
  rw [oriented]
  unfold orient burden
  split <;> omega

theorem time_needed {s : Desk} {u v : H} (ready : Ready s (size u))
    (hu : port u = some true) (hv : port v = some true)
    (short : size v ≤ size u) (d : Nat) (a b : Bool) :
    size (round d a b u v s).ear =
      burden (size u) (min d (size u - size v)) (via a b) := by
  unfold size at *
  rw [balance ready hu hv short,duration]
  rfl

/-- Even an adaptive alternative with one event per beat must pay this much. -/
theorem deadline {s : Desk} {u v : H} (ready : Ready s (size u))
    (hu : port u = some true) (hv : port v = some true)
    (short : size v ≤ size u) (d : Nat) (a b : Bool) (t : Nat) :
    Future.canSettle (round d a b u v s).ear t ↔
      burden (size u) (min d (size u - size v)) (via a b) ≤ t := by
  rw [Future.settle_iff,← time_needed ready hu hv short d a b]
  unfold size
  omega

/-- An immediate finish has a unique cheap preparation in each case.
A single extra beat cannot change the answer. -/
theorem free (n k : Nat) (x : Bool) :
    burden n k x = 0 ↔
      (k ≤ 1 ∧ (n%2 = 0 ∨ x = false)) ∨ (k = 2 ∧ n%2 = 1 ∧ x = true) := by
  cases x <;> simp [burden,swing] <;> repeat' first | omega | split

theorem even_cost (n k : Nat) (x : Bool) : burden n k x % 2 = 0 := by
  unfold burden swing
  repeat' first | omega | split

/-- This concerns elapsed recovery time, without access to either site's sign. -/
theorem same_time (n k : Nat) (x y : Bool) :
    burden n k x = burden n k y ↔ n%2 = 0 ∨ x = y := by
  have parity : swing k % 2 = 0 := by unfold swing; split <;> omega
  cases x <;> cases y <;> simp [burden] <;> split <;> omega

/-- All caps are allowed. The two contexts still have disjoint ways
to finish immediately on odd tasks. -/
theorem universal_cap (n v : Nat) :
    (∃ d, ∀ x, burden n (min d (n-v)) x = 0) ↔ n%2 = 0 := by
  constructor
  · rintro ⟨d,h⟩
    have e := (same_time _ _ _ _).mp ((h true).trans (h false).symm)
    simp at e
    exact e
  · intro e
    exact ⟨0,fun x => (free ..).mpr (.inl ⟨by omega,.inl e⟩)⟩

theorem individual_cap (n v : Nat) :
    (∀ x, ∃ d, burden n (min d (n-v)) x = 0) ↔ n%2 = 0 ∨ v+2 ≤ n := by
  constructor
  · intro h
    obtain ⟨d,e⟩ := h true
    rw [free] at e
    simp at e
    omega
  · intro h x
    rcases h with e | width
    · exact ⟨0, (free ..).mpr (.inl ⟨by omega,.inl e⟩)⟩
    by_cases e : n%2 = 0
    · exact ⟨0, (free ..).mpr (.inl ⟨by omega,.inl e⟩)⟩
    cases x
    · exact ⟨0, (free ..).mpr (.inl ⟨by omega,.inr rfl⟩)⟩
    · exact ⟨2, (free ..).mpr (.inr ⟨by omega, by omega,rfl⟩)⟩

/-- When the contacts differ, any saving at the listener's end
requires at least that much work by the sender. -/
theorem combined (n k : Nat) (odd : n%2 = 1) :
    2 ≤ k + burden n k true ∧
    (k + burden n k true = 2 ↔ k = 0 ∨ k = 2) := by
  simp [burden,swing,odd]
  split <;> omega

end Organizing.Ports.Drafts.Feedback
