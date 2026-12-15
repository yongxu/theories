import UnfinishedWork

/-! An addressed failure is a new physical input. Ordinary contacts can end
a lifetime, and a failure at an absent recipient has no effect. -/
set_option autoImplicit false
namespace Concern.Pending
open Composite JointDecision.Attempts.Futures
variable {G : Type*} [Group G] [DecidableEq G]

def mark (change : Bool → Bool) (i : G) (s : State G) (z : Bool) : Script G → Bool
  | [] => z
  | (x,y)::l =>
    let t := step s x y
    let w := if i ∈ s ∧ i ∈ t then
                if i = y ∧ ¬enabled s x y then change z else z
             else false
    mark change i t w l

/-- Any one-bit update that separates one extra missed contact regardless
of the preceding bit must toggle. It cannot separate two extra such misses. -/
theorem onlyToggle (change : Bool → Bool) :
    (∀ z, change z ≠ z) ↔ change = Bool.not := by
  constructor
  · intro h
    funext z
    specialize h z
    cases z <;> cases e : change _ <;> simp_all
  · rintro rfl z
    cases z <;> decide

theorem invisiblePair (change : Bool → Bool) (separates : ∀ z, change z ≠ z)
    (z : Bool) : change (change z) = z := by
  rw [(onlyToggle _).mp separates]
  cases z <;> rfl

/-- A discrepancy survives exactly as long as its current carrier. -/
theorem retained (i : G) (s : State G) (here : i ∈ s) (a b : Bool) (l : Script G) :
    mark Bool.not i s a l ≠ mark Bool.not i s b l ↔
      a ≠ b ∧ keptDuring {i} s l := by
  induction l generalizing s a b with
  | nil => simp [mark,keptDuring,here]
  | cons c l ih =>
    obtain ⟨x,y⟩ := c
    by_cases stay : i ∈ step s x y
    · simp only [mark,stay,if_true,ih _ stay,keptDuring,
        Finset.singleton_subset_iff,here,true_and]
      split
      · cases a <;> cases b <;> simp
      · rfl
    · have gone : ¬ keptDuring {i} (step s x y) l := by
        intro h
        exact stay (h.initial (Finset.mem_singleton_self _))
      simp [mark,stay,keptDuring,gone]

/-- A single inserted miss, possibly followed by other failures, with
identical operations and material thereafter. -/
theorem oneMoreMiss {x y : G} {s : State G} (here : y ∈ s)
    (off : ¬ enabled s x y) (z : Bool) (l : Script G) :
    mark Bool.not y s z ((x,y)::l) ≠ mark Bool.not y s z l ↔
      keptDuring {y} s l := by
  rw [mark,show step s x y = s from if_neg off]
  simp only [here,and_self,off,not_false_eq_true,if_true]
  rw [retained _ _ here]
  cases z <;> simp

theorem alreadyMarked {x y : G} {s : State G} (here : y ∈ s)
    (off : ¬ enabled s x y) (l : Script G) :
    mark (fun _ => true) y s true ((x,y)::l) = mark (fun _ => true) y s true l := by
  rw [mark,show step s x y = s from if_neg off]
  simp [here,off]

end Concern.Pending
