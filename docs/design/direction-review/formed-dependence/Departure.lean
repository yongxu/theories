import Trace

namespace Contact

variable {G I : Type*} [Group G] [DecidableEq I]
variable {s t u : I → G} {i j : I}

theorem Reach.trans (h : Reach s t) (k : Reach t u) : Reach s u := by
  induction k with
  | start => exact h
  | step _ i j dir ih => exact .step ih i j dir

/-- The same resources remain available. Inverting the last step still works
because its source was not consumed. Self-transport does nothing. -/
theorem Reach.reverse (h : Reach s t) : Reach t s := by
  induction h with
  | start => exact .start
  | @step v _ k l g dir ih =>
    by_cases e : l = k
    · subst l
      have c : Commute g (v k) := by
        rcases dir with rfl | rfl
        · exact .refl _
        · exact (Commute.refl _).inv_left
      simpa [update, (fixed _ _).mpr c] using ih
    · have back : g⁻¹ = update v k g l ∨ g⁻¹ = (update v k g l)⁻¹ := by
        simp only [update, Function.update_of_ne e]
        rcases dir with rfl | rfl
        · exact .inr rfl
        · exact .inl (inv_inv _)
      have rev := Reach.step (Reach.start (s := update v k g)) k l back
      have r : Reach (update v k g) v := by simpa [update, undo] using rev
      exact r.trans ih

/-- No new eventual possibilities of *any* kind while the whole closed system stays. -/
theorem unchanged (h : Reach s t) (goal : (I → G) → Prop) :
    (∃ u, Reach s u ∧ goal u) ↔ ∃ u, Reach t u ∧ goal u :=
  ⟨fun ⟨u, hu, e⟩ => ⟨u, h.reverse.trans hu, e⟩,
   fun ⟨u, hu, e⟩ => ⟨u, h.trans hu, e⟩⟩

/-- There is some actual change after any number of further encounters iff
the remaining family already contains a pair that do not commute. -/
theorem can_change (s : I → G) :
    (∃ t, Reach s t ∧ t ≠ s) ↔ ∃ i j, ¬Commute (s i) (s j) := by
  constructor
  · rintro ⟨t, ht, ne⟩
    by_contra none
    have all (i j : I) : Commute (s i) (s j) := by
      by_contra e
      exact none ⟨i, j, e⟩
    apply ne
    clear ne
    induction ht with
    | start => rfl
    | @step v _ k l g dir ih =>
      subst v
      have c : Commute g (s k) := by
        rcases dir with rfl | rfl
        · exact all _ _
        · exact (all _ _).inv_left
      simp [update, (fixed _ _).mpr c]
  · rintro ⟨i, j, e⟩
    refine ⟨_, Reach.step .start j i (.inl rfl), fun eq => e ?_⟩
    apply (fixed _ _).mp
    simpa [update] using congrFun eq j

/-- Keep only i and j. All operations outside the pair are now unavailable. -/
def keep (s : I → G) (i j : I) (b : Bool) := if b then s i else s j

def live (s : I → G) (i j : I) : Prop :=
  ∃ v, Reach (keep s i j) v ∧ v ≠ keep s i j

omit [DecidableEq I] in
theorem live_iff (s : I → G) (i j : I) : live s i j ↔ ¬Commute (s i) (s j) := by
  rw [live, can_change]
  constructor
  · rintro ⟨b, d, ne⟩ h
    apply ne
    cases b <;> cases d
    · exact .refl _
    · exact h.symm
    · exact h
    · exact .refl _
  · exact fun h => ⟨true, false, h⟩

theorem leave_iff (s : I → G) (ne : i ≠ j) :
    (∃ t, Reach s t ∧ live t i j) ↔
    ∃ x, Solo s i x ∧ carry x (s j) ≠ s j := by
  simp only [live_iff, ne_eq, fixed]
  exact possible_iff_solo s ne

namespace Three
open Site

/-- The third contact restores the initiator. Keeping only the two ends then
separates the histories with and without the middle contact. -/
theorem after_departure :
    ¬live (setup together) left right ∧
    (Reach (setup together) (stored together) ∧ live (stored together) left right) ∧
    ∀ t, Reach (setup apart) t → ¬live t left right := by
  refine ⟨fun h => (live_iff _ _ _).mp h initial.1, ⟨write _, ?_⟩,
    fun t ht h => (live_iff _ _ _).mp h (separated _ ht)⟩
  apply (live_iff _ _ _).mpr
  intro h
  have eq : returned together left = a := by
    simpa only [returned, update, Function.update_self] using (fixed _ _).mpr h.symm
  exact (by decide : (0 : M) ≠ 1) (seen.2.1.symm.trans
    ((congrArg (fun p : Op => p 0) eq).trans seen.2.2))

end Three
end Contact
