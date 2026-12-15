import ActionOrOutcome

/-! Challenge the lower bound using only membership of the requested item,
and separate fitting outcomes from having information to choose that way. -/
set_option autoImplicit false
namespace Concern.Pending
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff
open Four Four.Local
set_option maxRecDepth 4096
variable {G : Type*} [Group G] [DecidableEq G]

/-- If the first call can add z in the smaller stock, it removes z in
the larger one. No requirement on the rest of either final stock. -/
theorem oneCannot {s t : State G} {z : G} (sub : s ⊆ t) (no : z ∉ s) (yes : z ∈ t)
    (x y : G) (hit : z ∈ step s x y) : z ∉ step t x y := by
  have on : enabled s x y := by
    by_contra off
    rw [step,if_neg off] at hit
    exact no hit
  have eq : z = x*y := by
    by_contra ne
    exact no ((notChanged _ ne).mp hit)
  rw [step,if_pos (enabledMore sub on),← eq,target]
  exact fun h => h yes

theorem twoForPresence {s t : State G} {z : G} {n : ℕ} {p : Plan G}
    (sub : s ⊆ t) (no : z ∉ s) (yes : z ∈ t)
    (one : z ∈ finish s n p) (two : z ∈ finish t n p) : 2 ≤ n := by
  match n with
  | 0 => exact (no one).elim
  | 1 =>
    cases p with
    | stop => exact (no one).elim
    | ask x y _ _ => exact (oneCannot sub no yes x y one two).elim
  | _+2 => omega

/-- Includes all prior interventions that leave this contact enabled. -/
theorem stillTwo {s : State G} {n : ℕ} {p : Plan G} {x y : G}
    (on : enabled s x y)
    (a : x*y ∈ finish s n p) (b : x*y ∈ finish (step s x y) n p) : 2 ≤ n := by
  rw [step,if_pos on,Composite.flip] at b
  split at b
  · exact twoForPresence (z := x*y) (s := s.erase (x*y)) (t := s) (erase_subset ..)
      (by simp) (by assumption) b a
  · exact twoForPresence (subset_insert ..) (by assumption) (mem_insert_self ..) a b

theorem sharp :
    (∀ n p, u ∈ finish now n p → u ∈ finish added n p → 2 ≤ n) ∧
    (∃ p, u ∈ finish now 2 p ∧ u ∈ finish added 2 p) := by
  have yes : u ∈ added := mem_insert_self ..
  refine ⟨fun _ _ => twoForPresence (subset_insert u now) facts.2.2.1 yes, talk false (key 4), ?_, ?_⟩
  · rw [askNow.1.2]
    exact yes
  · rw [(afterContact []).2.2.1.2]
    exact yes

/-- A fixed ordering on actual end states can fit a pair of choices
which NO rule using only the common history could produce. -/
theorem cannotImplement {Q : Type*} (read : Script M → Q)
    (rule : Q → Bool) (r : Bool → Prop) (strict : ∃ i, r i) :
    let pick := fun i : Bool => rule (read (contacts source (if i then done else early)))
    ¬ Fits outcome (Comparisons.log pick r) := by
  intro pick
  rw [byConsequence _ _ strict]
  exact fun h => h (congrArg (fun l => rule (read l)) arrangements.2.2.2.2.2)

end Concern.Pending
