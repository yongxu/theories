import When
import Dao.Core.LandedCatch

/-! One policy for any family of lakes. A record is what the
operator can actually read at this catch, including retained history.
Only the abstract stopping criterion needs recall. -/
set_option autoImplicit false

namespace Fishery
open Dao.Core.Unfolding Dao.Core.LandedCatch When
open Dao.Core.LandedCatch.State

universe u v
variable {W : Type u} {O : Type v} (read : W → Nat → O)
  (H : Nat) (limit : W → Nat)

/-- The same operational reader must actually moor in every lake,
with viability at every accessible state and the requested catch. -/
def Deliver (want : W → Nat → Prop) :=
  ∃ rule : Nat → O → Bool, ∀ x, ∃ k,
    SafeYield H (limit x + 3) (fun n => rule n (read x n)) k ∧ want x k

/-- End of season may force mooring even if the rule asks to go on.
Normalize the reader in that direction only. -/
theorem reduction (room : ∀ x, limit x ≤ H) (want : W → Nat → Prop) :
    Deliver read H limit want ↔ Serves read (fun x n => want x n ∧ n ≤ limit x) := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨fun n o => if n < H then p n o else false,?_⟩
    intro x
    obtain ⟨k,safe,good⟩ := h x
    obtain ⟨season,stock⟩ := safeBound safe
    obtain ⟨r,path⟩ := safe.1
    have log := auditReach path
    have healthy : 2 ≤ r := safe.2 _ path
    refine ⟨k,⟨?_,?_⟩,good,by omega⟩
    · by_cases before : k < H
      · simp only [if_pos before]
        rcases log.2.2.2 with stopped | late | empty
        · exact stopped
        · exact (Nat.not_le_of_gt before late).elim
        · omega
      · exact if_neg before
    · intro n lt
      exact (if_pos (Nat.lt_of_lt_of_le lt season)).trans (log.2.2.1 n lt)
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro x
    obtain ⟨k,⟨stop,go⟩,good,cap⟩ := h x
    have eq : limit x + 3 = k + ((limit x - k + 2) + 1) := by omega
    refine ⟨k,?_,good⟩
    rw [eq]
    exact safeStop (Nat.le_trans cap (room x)) (by omega) go (.inl stop)

theorem floorIff (need : W → Nat) (room : ∀ x, limit x ≤ H) (mem : Recall read) :
    Deliver read H limit (fun x k => need x ≤ k) ↔
    ∀ x y, read x (limit x) = read y (limit x) → need y ≤ limit x :=
  (reduction read H limit room _).trans (interval read need limit mem)

/-- A bound on loss against each lake's own optimum. Quantification
over worlds may be infinite. The catch caps are the old BestSafe values. -/
theorem regretIff (d : Nat) (room : ∀ x, limit x ≤ H) (mem : Recall read) :
    Deliver read H limit (fun x k => limit x ≤ k+d) ↔
    ∀ x y, read x (limit x) = read y (limit x) → limit y ≤ limit x+d :=
  (reduction read H limit room _).trans (shortfall read limit mem d)

theorem benchmark (room : ∀ x, limit x ≤ H) (x : W) (k : Nat) :
    BestSafe H (limit x + 3) k ↔ k = limit x :=
  bestSafeIff (room x)

/-- Complete sensor histories have recall, including noninjective
sensors and arbitrarily many possible initial stocks. -/
theorem logRecall {Z : Type} (sensor : State → Z) :
    Recall (fun x => fishingLog sensor (limit x + 3)) := by
  intro x y n eq k le
  induction le with
  | refl => exact eq
  | step _ ih => exact ih (List.cons.inj eq).2

/-- Exact worst shortfall for the *actual* catch-and-menu traces of
the two original lakes. -/
theorem fourSeven (d : Nat) :
    Deliver (records (catchAndMenu 4) 1 4) 4 (fun w => if w then 4 else 1)
      (fun w k => (if w then 4 else 1) ≤ k+d) ↔ 3 ≤ d := by
  let cap : Bool → Nat := fun w => if w then 4 else 1
  have room : ∀ x, cap x ≤ 4 := by decide
  have mem : Recall (records (catchAndMenu 4) 1 4) := logRecall cap _
  refine (regretIff _ _ cap d room mem).trans ?_
  constructor
  · intro test
    have h : 4 ≤ 1 + d := test false true rfl
    omega
  · intro le x y _
    cases x <;> cases y <;> simp only [cap, Bool.false_eq_true, if_true, if_false] <;> omega

theorem earlySurvey :
    Deliver (records (surveyAt 1) 1 4) 4 (fun w => if w then 4 else 1)
      (fun w k => (if w then 4 else 1) ≤ k+0) := by
  let cap : Bool → Nat := fun w => if w then 4 else 1
  have mem : Recall (records (surveyAt 1) 1 4) := logRecall cap _
  have sep := (fisheryDeadline _ (by decide : 1 < 4) (Nat.le_refl 4)).mp
    samplingDeadlineInstance.1
  apply (regretIff _ 4 cap 0 (by decide) mem).mpr
  intro x y h
  cases x <;> cases y
  · exact Nat.le_refl _
  · exact (sep h).elim
  · decide
  · exact Nat.le_refl _

end Fishery
