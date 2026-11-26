import OwedSchedule
import Becoming.CoreHelpers
import Becoming.GuardHorizon

/-!
AI-written. A reading can hide the identities of the exact pending set,
the readiness times, and the durations. A conservative public envelope
lets one serial plan serve every hidden state which gives that reading.
The absolute due time of each named job is fixed across those states.
-/
namespace OwedResponse

open OwedSchedule

structure Profile (Job : Type) where
  owed : Job → Prop
  resources : Resources Job
  start : Nat

/-- Permissions used in the envelope must really be granted; readiness
and service duration in the envelope may overestimate the actual values. -/
structure ResourcesCover {Job : Type} (actual envelope : Resources Job) : Prop where
  permit : ∀ j, envelope.permit j = true → actual.permit j = true
  ready : ∀ j, actual.readyAt j ≤ envelope.readyAt j
  duration : ∀ j, actual.duration j ≤ envelope.duration j

structure Covers {Job : Type} (actual envelope : Profile Job) : Prop where
  owed : ∀ j, actual.owed j → envelope.owed j
  resources : ResourcesCover actual.resources envelope.resources
  start : actual.start ≤ envelope.start

theorem finishAt_le_of_cover {Job : Type} {actual envelope : Resources Job}
    (cover : ResourcesCover actual envelope) {t u : Nat} (before : t ≤ u) (j : Job) :
    finishAt actual t j ≤ finishAt envelope u j := by
  apply Nat.add_le_add _ (cover.duration j)
  exact Becoming.CoreHelpers.natMax_le
    (Nat.le_trans before (Becoming.CoreHelpers.le_natMax_left u (envelope.readyAt j)))
    (Nat.le_trans (cover.ready j) (Becoming.CoreHelpers.le_natMax_right u (envelope.readyAt j)))

/-- Shared time is compared at every prefix of the *same* serial plan. -/
theorem slots_of_cover {Job : Type} {due : Job → Nat} {actual envelope : Resources Job}
    (cover : ResourcesCover actual envelope) {t u : Nat} (before : t ≤ u) {plan : List Job}
    (fits : Slots due envelope u plan) : Slots due actual t plan := by
  induction plan generalizing t u with
  | nil => trivial
  | cons j rest ih =>
    obtain ⟨allowed, onTime, tail⟩ := fits
    have earlier := finishAt_le_of_cover cover before j
    exact ⟨cover.permit j allowed, Nat.le_trans earlier onTime, ih earlier tail⟩

theorem good_of_cover {Job : Type} {due : Job → Nat} {actual envelope : Profile Job}
    {plan : List Job} (cover : Covers actual envelope)
    (cert : Certificate due envelope.owed envelope.resources envelope.start plan) :
    Good due actual.owed actual.resources actual.start plan :=
  good_of_slots cert.1 (fun j hj => cert.2.1 j (cover.owed j hj))
    (slots_of_cover cover.resources cover.start cert.2.2)

/-- The local checks only concern one envelope per observation. The same
schedule is then executable at all physical states sharing that observation.
Use a reachable-state subtype for S to restrict the recognition obligations. -/
theorem uniform_of_envelopes {S O Job : Type} (due : Job → Nat)
    (read : S → O) (actual : S → Profile Job) (envelope : O → Profile Job)
    (covers : ∀ s, Covers (actual s) (envelope (read s)))
    (each : ∀ o, ∃ plan, Certificate due (envelope o).owed
      (envelope o).resources (envelope o).start plan)
    (choice : Becoming.Viability.ChoiceOver O (List Job)) :
    Becoming.GuardHorizon.UniformPolicy read
      (fun s plan => Good due (actual s).owed (actual s).resources (actual s).start plan) := by
  apply (Becoming.GuardHorizon.uniform_policy_iff_fiber_feasible choice read _).2
  intro o
  obtain ⟨plan, certified⟩ := each o
  refine ⟨plan, ?_⟩
  intro s hs
  cases hs
  exact good_of_cover (covers s) certified

/-- The hidden bit names the one owed and authorised job. -/
private def hiddenResource (world : Bool) : Resources Bool where
  permit j := j == world
  readyAt _ := 0
  duration _ := 1

private def hiddenGood (world : Bool) (plan : List Bool) : Prop :=
  Good (fun _ => 1) (fun j => j = world) (hiddenResource world) 0 plan

/-- Both worlds have ample time if their state is known. An observation
which merges them cannot choose a universally authorised first job. -/
theorem individual_world_plans_not_uniform :
    (∀ w : Bool, ∃ plan, hiddenGood w plan) ∧
      ¬ Becoming.GuardHorizon.UniformPolicy (fun _ : Bool => ()) hiddenGood := by
  constructor
  · intro w
    refine ⟨[w], good_of_slots (.cons (fun _ h => nomatch h) .nil) ?_ ?_⟩
    · intro j hj
      cases hj
      exact List.Mem.head _
    · cases w <;> exact ⟨rfl, Nat.le_refl 1, trivial⟩
  · intro uniform
    obtain ⟨policy, works⟩ := uniform
    have atFalse := works false
    have atTrue := works true
    cases planEq : policy () with
    | nil =>
      rw [planEq] at atFalse
      obtain ⟨_, receipts, ran, covers⟩ := atFalse
      cases ran
      obtain ⟨_, occurred, _⟩ := covers false rfl
      exact nomatch occurred
    | cons first rest =>
      rw [planEq] at atFalse atTrue
      cases first with
      | false =>
        obtain ⟨_, _, ran, _⟩ := atTrue
        exact nomatch ran
      | true =>
        obtain ⟨_, _, ran, _⟩ := atFalse
        exact nomatch ran

end OwedResponse
