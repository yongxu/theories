import Transmission
import Reconsider
import RosterRevoke

/-!
An execution layer for the distributed decision. A schedule offers
delivery slots with identities, not votes. Suppress a slot if its
origin did not send. The original eligibility, deduplication, restart,
expiry and final quorum-revoke transition are used verbatim.
-/
set_option autoImplicit false
namespace JointDecision.Hearing
open RosterRevoke JointPracticeContinuation
open OrganizationalRuleInheritance (voters)
open Classical in
noncomputable def signs (C : Team Nat) (i : Nat) := decide (C i)

open Classical in
theorem signsIff (C : Team Nat) (i : Nat) : signs C i = true ↔ C i :=
  decide_eq_true_iff

noncomputable def used (C : Team Nat) : Notice → Bool
  | .arrived i => signs C i
  | .tick | .restart => true

noncomputable def send (w : List Notice) (C : Team Nat) := w.filter (used C)

theorem receiveFilter (w : List Notice) (C : Team Nat) (prior : Option (List Nat)) :
    (send w C).foldl receive (prior.map (List.filter (signs C))) =
      (w.foldl receive prior).map (List.filter (signs C)) := by
  induction w generalizing prior with
  | nil => rfl
  | cons event w ih =>
    change ((event :: w).filter (used C)).foldl receive _ = _
    rw [List.filter_cons, List.foldl_cons]
    cases event with
    | tick => cases prior <;> exact ih none
    | restart => exact ih (some [])
    | arrived i =>
      cases prior with
      | none =>
        cases b : signs C i <;> simpa only [used, b, Bool.false_eq_true, if_false, if_true,
          List.foldl_cons, receive, Option.map_none, send] using ih none
      | some ids =>
        have k := ih (some (ids ++ [i]))
        cases b : signs C i <;> simp only [used, b, Bool.false_eq_true, if_false, if_true,
          List.foldl_cons, receive, Option.map_some, List.filter_append, List.filter_cons,
          List.filter_nil, List.append_nil, send] at k ⊢ <;> exact k

def gate (s : State) (k : Nat) (w : List Notice) (C : Team Nat) :=
  ByVote s k (send w C)

theorem counts (s : State) (k : Nat) (w : List Notice) (C : Team Nat) :
    gate s k w C ↔ ∃ ids, inbox w = some ids ∧
      k ≤ ((voters s.org ids).filter (signs C)).length := by
  have filter (ids : List Nat) :
      voters s.org (ids.filter (signs C)) = (voters s.org ids).filter (signs C) := by
    unfold voters
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_filter]
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  have eq : inbox (send w C) = (inbox w).map (List.filter (signs C)) :=
    receiveFilter w C (some [])
  rw [gate, byVoteIff, eq]
  cases inbox w with
  | none => simp
  | some ids => simp [filter]

theorem live (s : State) (k : Nat) {w : List Notice} {ids : List Nat}
    (endOfPoll : inbox w = some ids) (C : Team Nat) :
    gate s k w C ↔ k ≤ ((voters s.org ids).filter (signs C)).length := by
  rw [counts, endOfPoll]
  simp

theorem increases (s : State) (k : Nat) (w : List Notice) : Increasing (gate s k w) := by
  intro C B sub ok
  obtain ⟨ids, endOfPoll, big⟩ := (counts ..).mp ok
  have eq : ((voters s.org ids).filter (signs B)).filter (signs C) =
      (voters s.org ids).filter (signs C) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, signsIff, signsIff]
    exact ⟨And.left, fun h => ⟨h, sub _ h⟩⟩
  refine (counts ..).mpr ⟨ids, endOfPoll, Nat.le_trans big ?_⟩
  rw [← eq]
  exact List.length_filter_le _ _

/-- No motion to revoke is credited for a passive timeout. -/
theorem elapsed {w : List Notice} (expired : inbox w = none)
    (s : State) (k : Nat) (C : Team Nat) : ¬ gate s k w C := by
  rw [counts, expired]
  simp

universe u v w z
variable {E : Type u} {S : Type v} {T : Type w} {Z : Type z}
    {D : Intrinsic.System S} {a : E → S} {x y : S}

/-- The endorsements use only the actual demand messages after a prefix
of meetings. The verdict is the original vote, not a substituted flag.
Quantification over the hidden schedule is inside the protocol guarantee. -/
theorem finalPollExact (h : Critical D a x y) (v : Nat → E → Prop) (ms : List (Nat → Prop))
    (s : State) (k : Nat) (slots : T → List Notice) (p : Bool → Z) :
    (∃ rule : Nat → (E → Prop) → Prop, ∀ r : E → Prop, ∀ t,
      ByVote s k (send (slots t) (fun i => rule i (pool (fun j => read v j r) ms i))) ↔
        ¬ fixedLabelEnds p (trials h r)) ↔
      ∃ C, Covers (pool v ms) (fun t => gate s k (slots t)) C := by
  simp only [actualRead]
  exact reopening h p _ (fun _ => increases _ _ _)

theorem effect (h : Critical D a x y) (v : Nat → E → Prop) (ms : List (Nat → Prop))
    (s : State) (k : Nat) (slots : T → List Notice)
    {C : Team Nat} (covers : Covers (pool v ms) (fun t => gate s k (slots t)) C)
    (r : E → Prop) (t : T) :
    ByVote s k (send (slots t) (fun i =>
      submit (pool v ms) C i (pool (fun j => read v j r) ms i))) ↔ loss D a x y r := by
  rw [actualRead, h.lossIff]
  exact implements (fun _ => increases _ _ _) covers r t

end JointDecision.Hearing
