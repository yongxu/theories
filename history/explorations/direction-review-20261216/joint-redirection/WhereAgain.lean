import NewEncounter

/-! The same recipient that loses the old evidence channel can
transmit its reading to new successors. No external input sent by
the original outsider can reach them through these contacts. -/
set_option autoImplicit false
namespace JointDecision.Field.Four
open Division Raw.Four Cut

theorem oldContactLost (n : ℕ) :
    ¬Reach .sharing (fun _ => True) other (alone fromA) n :=
  afterZero gone _ _ _

def nextPair := divide other fromA (fun _ => false) 1

theorem bornAgain : Event other fromA nextPair :=
  (division other fromA (fun _ => false) 1).event

theorem newContact (x : ℤ) (w : H → ℤ)
    {u : Values (Option J)} (allocation : inherits (otherNow x w) fromA u)
    (δ : Values (Option J)) :
    let total := x + δ none + δ (some fromA)
    Rejoined nextPair (u+δ) none (some fromA) total ∧
      Rejoined nextPair (u+δ) (some fromA) none total := by
  have both := rejoin gone bornAgain (Or.inl rfl) allocation δ
  rw [(sameResult x w).2] at both
  exact both

/-- The exact new effect needs neither descendant to have learned
the old reading before the encounter. Both marginals are unrestricted. -/
theorem arbitrary (x : ℤ) (w : H → ℤ) (a : ℤ) :
    (∃ u, inherits (otherNow x w) fromA u ∧ u none = a) ∧
    (∃ u, inherits (otherNow x w) fromA u ∧ u (some fromA) = a) := by
  refine ⟨⟨_,anyShare _ _ a,rfl⟩,⟨_,anyShare _ _ (x-a),?_⟩⟩
  simp [portion,(sameResult x w).2]

/-- If the new component is absent, the two old zero components
cannot create a contact by local conservation alone. -/
theorem stillOff {t : Stock (Option J) (Option H)} (e : Event other fromA t)
    (off : t none none = 0) : ¬Meets t none (some fromA) := by
  intro h
  exact h.2 (by rw [(fromZero gone e).1,off]; decide)

end JointDecision.Field.Four
