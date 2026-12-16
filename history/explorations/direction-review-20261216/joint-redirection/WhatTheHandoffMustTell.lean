import OutOfView

/-! Conditional interface for two supplied record values. Both the
pair of possible materials and the meaning of the values are known
in advance. This by itself does not generate a report. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P : State G}
    {z : G} {n : ℕ} {B : Type v} {a b : B}

/-- Inputs a,b are the records received on the two possible histories.
The chooser is a single function. -/
def chooses (P s : State G) (z : G) (n : ℕ) (a b : B) :=
  ∃ f : B → Plan G, fulfills P s z n (f a) ∧ fulfills P (insert z s) z n (f b)

theorem informed (sub : P ⊆ s) (ok : within s {z} n)
    (diff : a ≠ b) : chooses P s z n a b := by
  classical
  obtain ⟨L,k,done⟩ := ok
  obtain ⟨A,h,le,eq⟩ := harvest (Subset.refl s) L
  have has : z ∈ run s A := by
    rw [eq];exact mem_union.mpr (.inr (endSub _ _ (done (mem_singleton_self ..))))
  refine ⟨fun x => if x = a then fixed A else .stop,?_,?_⟩
  · simp only [if_true]
    unfold fulfills finish
    rw [fixedPath _ _ _ (by omega)]
    exact ⟨has,h.protect sub⟩
  simp only [if_neg (Ne.symm diff)]
  cases n <;> exact ⟨mem_insert_self ..,sub.trans (subset_insert ..)⟩

theorem givenRecords (sub : P ⊆ s) (ok : within s {z} n) :
    chooses P s z n a b ↔ a ≠ b ∨ possibleWhile P s z n := by
  constructor
  · rintro ⟨f,l,r⟩
    by_cases same : a = b
    · subst b;exact .inr ⟨f a,l,r⟩
    exact .inl same
  rintro (diff|⟨p,l,r⟩)
  · exact informed sub ok diff
  exact ⟨fun _ => p,l,r⟩

theorem fromRecord (sub : P ⊆ s) (out : z ∉ s) (ok : common s z {z} n) :
    chooses P s z n a b ↔ a ≠ b ∨ possibleWhile P s z n := by
  obtain ⟨L,k,done⟩ := rightTime out ok
  exact givenRecords sub ⟨L,k.le,done⟩

theorem exactlyWhen (sub : P ⊆ s) (out : z ∉ s) (ok : common s z {z} n)
    (cost : ¬possibleWhile s s z n) :
    ¬chooses P s z n a b ↔ a = b ∧ actsWith s z ⊆ P := by
  obtain ⟨closed,late,_⟩ := (lossExactly (Subset.refl s) out ok).mp cost
  rw [fromRecord sub out ok,not_or,not_ne_iff,lossExactly sub out ok,
    and_iff_right closed,and_iff_right late]

theorem burden (out : z ∉ s) (cost : ¬possibleWhile s s z n)
    (same : a = b) {f : B → Plan G}
    (l : fulfills P s z n (f a)) (r : fulfills P (insert z s) z n (f b)) :
    ∃ x ∈ actsWith s z, x ∉ P ∧
      (opportunityLost s n (f a) x ∨ opportunityLost (insert z s) n (f b) x) := by
  subst b;exact whoLoses out cost l r

end JointDecision.Attempts.Futures.Handoff
