import HandOver
import InTime

/-! The old positive-support experiment, followed by a fresh choice of
whether to undo the exit. The second budget starts after delivery. -/
set_option autoImplicit false
namespace InTime
open JointDecision JointDecision.Attempts JointDecision.Hidden Composite Finset
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G}

def omitReport (d : Two G) := tell d (meter false) 1

theorem omitIff (fr : d.Free) (i y : Fin 3) :
    omitReport d (history i) y ↔ i ≠ y := by
  rw [omitReport, tell, recorded fr, ← possibleIff, exclude]
  simp

theorem detector (fr : d.Free) :
    ∃ act : Fin 3 → Plan G, ∀ h y, omitReport d h y → reacts d powers 2 h (act y) := by
  obtain ⟨act, ok, _⟩ := knownExact fr 1 false
  refine ⟨act, fun h y pos => ?_⟩
  obtain ⟨i, rfl⟩ := history.surjective h
  rw [← winIff, show wins d 2 (act y) = univ.erase y from ok y]
  exact mem_erase.mpr ⟨(omitIff fr i y).mp pos, mem_univ _⟩

/-- Same guarantee, same initial measurement, same actual plan in
all three comparisons. No access to the old qubit at handoff. -/
theorem thresholds (fr : d.Free) {act : Fin 3 → Plan G}
    (ok : ∀ h y, omitReport d h y → reacts d powers 2 h (act y)) (m : Nat) :
    (canReturn d powers (delivery d powers (omitReport d) (fun _ => 2) act
      (fun _ _ => ())) (fun _ => m) ↔ 3 ≤ m) ∧
    (canReturn d powers (delivery d powers (omitReport d) (fun _ => 2) act
      (fun y _ => y)) (fun _ => m) ↔ 2 ≤ m) ∧
    (canReturn d powers (delivery d powers (omitReport d) (fun _ => 2) act
      Prod.mk) (fun _ => m) ↔ 1 ≤ m) := by
  classical
  have missing := mt (blocks fr) spaced
  have total (h : Past) : ∃ y, omitReport d h y := by
    obtain ⟨i, rfl⟩ := history.surjective h
    by_cases eq : i = 0
    · exact ⟨1, (omitIff fr i 1).mpr (by rw [eq]; decide)⟩
    · exact ⟨0, (omitIff fr i 0).mpr eq⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [justSuccess total ok, returnIff fr missing]
    simp [width, powers]
  · rw [answerOnly ok, returnIff fr missing]
    have size (y : Fin 3) : width (fun h => omitReport d h y) = 2 := by
      rw [reindex]
      have eq : (fun i => omitReport d (history i) y) = (fun i => i ≠ y) :=
        funext fun i => propext (omitIff fr i y)
      rw [eq]
      fin_cases y <;> simp [width, filter_ne']
    simp [size]
  · rw [returnIff fr missing]
    constructor
    · intro bound
      have pos := (omitIff fr 0 1).mpr (by decide)
      let msg := ((1 : Fin 3), heard (scene d powers (history 0)) 2 (act 1))
      refine le_trans ?_ (bound msg)
      exact card_pos.mpr ⟨history 0, mem_filter.mpr ⟨mem_univ _,
        1, pos, ok _ _ pos, rfl⟩⟩
    · intro b y
      have yes := oneMore fr spaced (omitReport d) (fun _ => 2) act
      exact ((returnIff fr missing _ _).mp yes y).trans b

end
end InTime
