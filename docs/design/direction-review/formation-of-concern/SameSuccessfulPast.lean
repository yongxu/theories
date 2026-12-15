import UnfinishedWork

/-! The two cuts use the original seven attempts, not arbitrary initial
configurations. A failed attempt is observable only in the extension below. -/
set_option autoImplicit false
namespace Concern.Pending
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff
open Four Four.Local Shared
set_option maxRecDepth 4096

variable {G : Type*} [Group G] [DecidableEq G]

/-- Even a central observer sees every successful contact and both identities. -/
def contacts (s : State G) : Script G → Script G
  | [] => []
  | (x,y)::l => if enabled s x y then (x,y)::contacts (step s x y) l else contacts s l

/-- Includes memory functions on ALL sites, not merely the current speakers. -/
theorem replay (s : State G) (l : Script G) (v : Shared.Field G) :
    run s (contacts s l) = run s l ∧ Shared.written s v (contacts s l) = Shared.written s v l := by
  induction l generalizing s v with
  | nil => exact ⟨rfl,rfl⟩
  | cons pair l ih =>
    obtain ⟨x,y⟩ := pair
    rw [contacts]
    by_cases h : enabled s x y
    · rw [if_pos h,run,run,Shared.written,Shared.written]
      exact ih _ _
    · rw [if_neg h,run,Shared.written,show step s x y = s from if_neg h,
        show tick s v x y = v from if_neg h]
      exact ih _ _

def early : Script M := making ++ (arrange 4 5 0 5).take 6
def done : Script M := making ++ arrange 4 5 0 2
def now : State M := run source early
def added : State M := insert u now
def memory := bare source early

theorem arrangements :
    early ++ [(b,g)] = making ++ arrange 4 5 0 5 ∧
    done = early.take 13 ++ [(b,g)] ++ early.drop 13 ∧
    Live source early ∧ b ∉ run source (early.take 13) ∧ g ∈ run source (early.take 13) ∧
    contacts source early = contacts source done := by
  refine ⟨by decide,by decide,?_,by decide,by decide,by decide⟩
  change Live source (making ++ [askL 4, startPair 4, rCall 4, rCall 4, lCall 4, lCall 4])
  rw [live_append, encountered.2.1]
  exact ⟨encountered.1, by simp only [Live]; decide⟩

theorem indistinguishable :
    now = run source done ∧ memory = bare source done := by
  have e := replay source early (fun _ => fresh)
  have d := replay source done (fun _ => fresh)
  rw [arrangements.2.2.2.2.2] at e
  exact ⟨e.1.symm.trans d.1, e.2.symm.trans d.2⟩

theorem atCut : stays 4 now memory := by
  rw [indistinguishable.1,indistinguishable.2]
  exact everyOrder 4 5 (by decide : (0 : Fin 6) ≤ 2)

theorem facts : enabled now b g ∧ b*g = u ∧ u ∉ now ∧ step now b g = added := by
  decide

theorem aloneHere : active now memory (key 4) ∧ ∃! x, active now memory x :=
  ⟨⟨atCut.1.2.2,(solo atCut).1⟩, chosen atCut⟩

/-- For an onlooker using only successful encounters, both cases even
start every adaptive plan in the same state. Its internal branching does
not alter the unobserved last call. No common intermediate stock works. -/
theorem noPriorPlan {Q : Type*} (read : Script M → Q) (rule : Q → Plan M) (n : ℕ) :
    ¬ (let act := fun l => finish (run source l) n (rule (read (contacts source l)))
       b ∈ act done ∧ g ∈ act done ∧ u ∈ act done ∧ u ∈ step (act early) b g) := by
  dsimp only
  rw [← indistinguishable.1, ← arrangements.2.2.2.2.2, ← facts.2.1]
  exact conflict facts.1.2.2 _

theorem askNow :
    endsAt now now added 2 (talk false (key 4)) ∧
    step (finish now 2 (talk false (key 4))) b g = now := by
  have a := (atCut.answer aloneHere.1 false).2.1
  refine ⟨a, ?_⟩
  rw [show finish now 2 (talk false (key 4)) = added from a.2, ← facts.2.2.2, undo]

/-- Wait for the external boundary. The same responder can serve either
stock with no external state selector and the resulting states support
all later events in the original protocol. -/
theorem afterContact (events : List Event) :
    (∀ n p, sameEnd now added added n p → 2 ≤ n) ∧
    endsAt now now added 2 (talk false (key 4)) ∧
    endsAt added added added 2 (talk false (key 4)) ∧
    handlesAll now memory (.ask false :: events) ∧
    handlesAll added (tick now memory b g) (.ask false :: events) := by
  have a : stays 4 added (tick now memory b g) := by
    rw [← facts.2.2.2]
    exact atCut.change false
  have z := (a.answer ⟨a.1.2.2, (solo a).1⟩ false).2.1
  have z' : endsAt added added (insert u added) 2 (talk false (key 4)) := z
  rw [insert_eq_of_mem (show u ∈ added from mem_insert_self _ _)] at z'
  refine ⟨?_, askNow.1, z', beyond atCut _, beyond a _⟩
  intro n p ok
  rw [← facts.2.2.2] at ok
  exact two_after facts.1 ok

end Concern.Pending
