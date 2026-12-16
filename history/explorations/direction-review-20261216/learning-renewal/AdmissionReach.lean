import JointPracticeContinuation

/-!
When is the failure to admit a trained person reversible? Use the archived
practice process. Possibility quantifies over admissible ballots. It does not
imply that any particular member will vote yes. Absence here is permanent.
-/
namespace AdmissionReach

open JointPracticeContinuation

section Roster
open OrganizationalRuleInheritance

/-- Would a fourteen-day unopposed ballot naming everyone present pass?
The denominator includes absent members. -/
def enough (s : OrganizationalRuleInheritance.State) :=
  governance s ⟨s.present, [], 14⟩

/-- If even unanimous support from those present falls short, the roster and
adopted rule stay fixed and attendance can shrink. Methods, completed work,
reviews and proposals may still change. -/
def unchanged (s t : OrganizationalRuleInheritance.State) : Prop :=
  t.roster = s.roster ∧ t.present ⊆ s.present ∧ t.rule = s.rule ∧ t.adoptions = s.adoptions

private theorem anyBallot {s t : OrganizationalRuleInheritance.State} (h : unchanged s t)
    (b : Ballot) (yes : governance t b = true) : enough s = true := by
  have sub : voters t b.yes =
      (voters s s.present).filter (fun i => t.present.contains i && b.yes.contains i) := by
    unfold voters
    rw [h.1, List.filter_filter]
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨fun e => ⟨e, h.2.1 e.1, h.2.1 e.1⟩, fun e => e.1⟩
  have le : (voters t b.yes).length ≤ (voters s s.present).length := by
    rw [sub]
    exact List.length_filter_le _ _
  simp only [governance, Bool.and_eq_true, decide_eq_true_eq, h.1] at yes
  have c : consistent s ⟨s.present, [], 14⟩ = true := by simp [consistent]
  simp only [enough, governance, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨c, yes.1.1.2⟩, Nat.le_refl _⟩, Nat.le_trans yes.2 (Nat.mul_le_mul_left _ le)⟩

private theorem unchangedSelf (s : OrganizationalRuleInheritance.State) : unchanged s s :=
  ⟨rfl, fun _ h => h, rfl, rfl⟩

private theorem orgStep {s t : OrganizationalRuleInheritance.State}
    {e : OrganizationalRuleInheritance.Event} (low : enough s = false)
    (ok : OrganizationalRuleInheritance.step s e = some t) : unchanged s t := by
  have no (b : Ballot) : governance s b = false := by
    cases h : governance s b with
    | false => rfl
    | true => exact Bool.false_ne_true (low.symm.trans (anyBallot (unchangedSelf s) b h)) |>.elim
  cases e with
  | enroll c b => simp [OrganizationalRuleInheritance.step, no b] at ok
  | adopt b => cases h : s.proposal <;> simp [OrganizationalRuleInheritance.step, h, no b] at ok
  | handoff cs =>
    cases ok
    exact ⟨rfl, List.filter_sublist.subset, rfl, rfl⟩
  | review | propose | integrate =>
    simp only [OrganizationalRuleInheritance.step] at ok
    split at ok <;> cases ok
    exact ⟨rfl, fun _ h => h, rfl, rfl⟩
end Roster

private theorem oneStep {s t : State} {e : Event} (low : enough s.org = false)
    (ok : step s e = some t) : unchanged s.org t.org := by
  cases e with
  | attempt | respond | revise | changeContext =>
    simp only [step] at ok
    repeat' split at ok
    all_goals cases ok <;> exact unchangedSelf _
  | retry =>
    simp only [step] at ok
    split at ok
    · cases ok
    split at ok
    · obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact orgStep low h
    · cases ok
  | organizational a =>
    cases a <;> simp only [step] at ok
    · cases ok
    all_goals
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact orgStep low h

/-- No sequence of permitted acts can then add a member or adopt a rule. -/
theorem forever {s t : State} {events : List Event} (low : enough s.org = false)
    (ok : run s events = some t) : unchanged s.org t.org := by
  induction events generalizing s with
  | nil => cases ok; exact unchangedSelf _
  | cons e es ih =>
    simp only [run] at ok
    cases h : step s e with
    | none => simp [h] at ok
    | some mid =>
      have first := oneStep low h
      have low' : enough mid.org = false := by
        cases bit : enough mid.org with
        | false => rfl
        | true => exact Bool.false_ne_true (low.symm.trans (anyBallot first _ bit)) |>.elim
      have last := ih low' (by simpa [h] using ok)
      exact ⟨last.1.trans first.1, List.Subset.trans last.2.1 first.2.1,
        last.2.2.1.trans first.2.2.1, last.2.2.2.trans first.2.2.2⟩

/-- The candidate is still present, has a review on record and is not yet
on the roster. This does not require a promise of support from anyone. -/
theorem canJoin {s : State} {i : Nat} (present : i ∈ s.org.present)
    (newcomer : i ∉ s.org.roster) (done : s.org.reviews.any (fun e => e.2 == i) = true) :
    (∃ events t, run s events = some t ∧ i ∈ t.org.roster) ↔ enough s.org = true := by
  constructor
  · rintro ⟨events, t, ok, joined⟩
    cases h : enough s.org with
    | true => rfl
    | false =>
      rw [(forever h ok).1] at joined
      exact False.elim (newcomer joined)
  · intro yes
    refine ⟨[.organizational (.enroll i ⟨s.org.present, [], 14⟩)],
      {s with org := {s.org with roster := s.org.roster ++ [i]}}, ?_, by simp⟩
    unfold enough at yes
    simp [run, step, OrganizationalRuleInheritance.step, present, newcomer, done, yes]

def lesson (cs : List Nat) : List Event :=
  .organizational (.handoff cs) :: practice 1 3

/-- The same successful lesson for 3 after 0 leaves. Remove just 2 from
those present. The stored roster still has 0, 1 and 2. The two trained
states differ only in the list of those present. -/
theorem afterDeparture :
    let taught := after second (lesson [1,2,3,4,5])
    run initial firstHistory = some first ∧
    run first secondHistory = some second ∧
    run second (lesson [1,2,3,4,5]) = some taught ∧
    run second (lesson [1,3,4,5]) = some narrowPracticed ∧
    taught = {narrowPracticed with org :=
      {narrowPracticed.org with present := [1,2,3,4,5]}} ∧
    methodAt narrowPracticed 3 = true ∧
    narrowPracticed.org.roster = [0,1,2] ∧
    narrowPracticed.org.present = [1,3,4,5] ∧
    narrowPracticed.org.reviews.any (fun p => p.2 == 3) = true ∧
    step taught (.organizational (.enroll 3 ballot)) = some continued ∧
    (∀ es t, run narrowPracticed es = some t →
      3 ∉ t.org.roster ∧ unchanged narrowPracticed.org t.org) := by
  refine ⟨first_history_enacts_revision.1, acquired_participation_forms_next_review.1,
    by decide, by decide, by decide, operation_can_continue_while_admission_fails.2.1,
    by decide, by decide, by decide, by decide, ?_⟩
  intro es t ok
  have h := forever (by decide) ok
  exact ⟨by rw [h.1]; decide, h⟩

/-- Start just before voting. If 2 stays for the ballot, 3 can then guide
4 through a real practice. Either way 3 can still use the method. With
the same final attendance, even the successful branch cannot admit 4. -/
theorem lastVote :
    let taught := after second (lesson [1,2,3,4,5])
    let leave := Event.organizational (.handoff [1,3,4,5])
    let late := after continued [leave]
    let trained := after late (practice 3 4)
    step taught leave = some narrowPracticed ∧
    step continued leave = some late ∧
    late = {narrowPracticed with org :=
      {narrowPracticed.org with roster := [0,1,2,3]}} ∧
    (∀ s ∈ [narrowPracticed, late], ∃ t, step s (.attempt 3 true) = some t ∧
      t.trial = some ⟨3, true, false, true⟩) ∧
    run narrowPracticed [.attempt 4 false, .respond 3] = none ∧
    run late (practice 3 4) = some trained ∧
    methodAt trained 4 = true ∧
    trained.org.reviews = (3,4) :: late.org.reviews ∧
    (∀ es t, run late es = some t → 4 ∉ t.org.roster ∧ unchanged late.org t.org) := by
  intro taught leave late trained
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, by decide, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨after narrowPracticed [.attempt 3 true], by decide, by decide⟩
    · exact ⟨after late [.attempt 3 true], by decide, by decide⟩
  · intro es t ok
    have h := forever (by decide) ok
    exact ⟨by rw [h.1]; decide, h⟩

#print axioms forever
#print axioms canJoin
#print axioms afterDeparture
#print axioms lastVote
end AdmissionReach
