import LeaveOneOut

/-! Return to the original two public trials and the split at D. After
one contact the two readers may object. At terminal time a single
execution point may lose either record, even the most recent one. -/
set_option autoImplicit false
namespace InTime.WhoActs
open JointDecision.Attempts JointDecision.Raw.Four JointDecision.Field AtTheReceiver Composite
open InTime.Missing

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h p q : Past}

/-- The decoder knows neither share, field, past, direction, number of
contacts nor updated row. The initial post-write gain 36 is public. -/
theorem fromTrials (fr : d.Free) (ne : p ≠ q)
    (past : h = p ∨ h = q) (w : H → ℤ) (v : Division.Values (Option J))
    (share : inherits (lastValues d p q h true w) middle v)
    (first L : Division.Plan (Option J)) (len : first.length = 1)
    (pre : internalTo none (some middle) first) (post : internalTo none (some middle) L) :
    let s := splitAt (lastStock true) middle 2
    let u := Division.exchange s v first
    let signal := reports (rows s first) u none (some middle) L
    let reader := onSurvivor 36 (restoreOne d p) (restoreOne d q)
    Division.Allowed s first ∧ Division.Allowed (rows s first) L ∧
    (possible signal oneLeft (mandate d h) ↔
      (none,some middle) ∈ L ∧ (some middle,none) ∈ L) ∧
    (possible signal oneLeft (mandate d h) →
      ∀ flags lost, oneLeft lost → mandate d h flags (reader (erase lost (signal flags)))) := by
  classical
  intro s u signal reader
  have dif : (none : Option J) ≠ some middle := by simp
  obtain ⟨g, opp⟩ := fromZero (goneAtD true) (lawful (lastStock true) middle 2)
  have four : Division.gain (s none) (s (some middle)) = 4 := g
  obtain ⟨admitted, next, strength, sum⟩ := along dif opp four.ge v first pre
  rw [four, len] at strength
  have now : Division.gain (rows s first none) (rows s first (some middle)) = 36 := strength
  have big : 10 ≤ Division.gain (rows s first none) (rows s first (some middle)) := by omega
  have actions :
      (u none + u (some middle) = -1 ∧ restore d h (restoreOne d p)) ∨
      (u none + u (some middle) = 1 ∧ restore d h (restoreOne d q)) := by
    rw [share.1] at sum
    rcases past with rfl | rfl
    · rw [firstTotal fr ne] at sum
      exact .inl ⟨sum, restores fr _⟩
    · rw [secondTotal fr ne] at sum
      exact .inr ⟨sum, restores fr _⟩
  have iff' := roundTripIff dif next big u L post actions
  refine ⟨admitted, (along dif next ((show 4 ≤ (10 : ℤ) by decide).trans big) u L post).1, iff', ?_⟩
  intro can flags l live
  have each := fromEither dif next big u L post (iff'.mp can) actions flags
  rw [now] at each
  by_cases off : l false
  · have yes := live.resolve_left (not_not.mpr off)
    simpa [reader, signal, onSurvivor, erase, off, yes] using each true
  · simpa [reader, signal, onSurvivor, erase, off] using each false

end InTime.WhoActs
