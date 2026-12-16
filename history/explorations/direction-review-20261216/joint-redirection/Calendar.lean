import JointPoll

/-!
Each slot has an absolute starting time. An answer at that time
cannot be repaired retroactively. A restart erases outstanding
signatures, but neither knowledge nor elapsed time. As in Window,
only the part before the first expiration is available.
-/
set_option autoImplicit false
namespace JointDecision.Calendar
open RosterRevoke
open OrganizationalRuleInheritance (voters)

abbrev Slot := Nat × Nat
abbrev Rules := Nat → Nat → Prop

def offered : List Notice → Nat → List Slot → List Slot
  | [], _, pending => pending
  | .tick :: _, _, pending => pending
  | .restart :: w, i, _ => offered w (i+1) []
  | .arrived a :: w, i, pending => offered w (i+1) (pending ++ [(a,i)])

open Classical in
noncomputable def send (answer : Rules) : List Notice → Nat → List Notice
  | [], _ => []
  | .tick :: _, _ => []
  | .restart :: w, i => .restart :: send answer w (i+1)
  | .arrived a :: w, i =>
      if answer a i then .arrived a :: send answer w (i+1) else send answer w (i+1)

open Classical in
noncomputable def ids (answer : Rules) (slots : List Slot) :=
  (slots.filter (fun p => decide (answer p.1 p.2))).map Prod.fst

theorem receipt (answer : Rules) (w : List Notice) (i : Nat) (pending : List Slot) :
    (send answer w i).foldl receive (some (ids answer pending)) =
      some (ids answer (offered w i pending)) := by
  classical
  induction w generalizing i pending with
  | nil => rfl
  | cons event w ih =>
    cases event with
    | tick => rfl
    | restart => exact ih (i+1) []
    | arrived a =>
      have h := ih (i+1) (pending ++ [(a,i)])
      by_cases hit : answer a i <;>
        simp [send,offered,hit,receive,ids] at h ⊢ <;> exact h

theorem twoIds (l : List Nat) :
    2 ≤ (voters late.org l).length ↔ 1 ∈ l ∧ 3 ∈ l := by
  have eq : voters late.org l = [1,3].filter (fun i => l.contains i) := by
    unfold voters
    have roster : [1,3] = late.org.roster.eraseDups.filter late.org.present.contains := by decide
    rw [roster,List.filter_filter]
    apply List.filter_congr
    exact fun _ _ => Bool.and_comm ..
  rw [eq]
  by_cases u : 1 ∈ l <;> by_cases v : 3 ∈ l <;> simp [u,v]

def has (s : List Slot) (i : Nat) (p : Nat → Prop) :=
  ∃ j, (i,j) ∈ s ∧ p j

theorem included (answer : Rules) (slots : List Slot) (i : Nat) :
    i ∈ ids answer slots ↔ has slots i (answer i) := by
  classical
  simp only [ids,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,k⟩,⟨here,on⟩,rfl⟩
    exact ⟨k,here,on⟩
  · rintro ⟨k,here,on⟩
    exact ⟨(i,k),⟨here,on⟩,rfl⟩

def slots (w : List Notice) (j : Nat) := offered (w.take j) 0 []
def passes (w : List Notice) (answer : Rules) (j : Nat) :=
  ByVote late 2 (send answer (w.take j) 0)

theorem both (w : List Notice) (answer : Rules) (j : Nat) :
    passes w answer j ↔
      has (slots w j) 1 (answer 1) ∧ has (slots w j) 3 (answer 3) := by
  have eq : inbox (send answer (w.take j) 0) = some (ids answer (slots w j)) :=
    receipt answer _ _ []
  rw [passes,byVoteIff,eq]
  simp [twoIds,included]

end JointDecision.Calendar
