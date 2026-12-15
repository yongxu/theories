import FromFirstMeetingToLast
import HearingTheSamePairAgain

/-! Before the outstanding invitation has been used, let a second real request arrive. Either schedule gives exactly the same visible information immediately after their first contact. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

open AfterChoice

def newDecision := firstPlace (Pending.before true ++ [(b,g)])
def outstanding := crossing (now true) (marks true) b g

theorem reachable :
    (process newDecision).Reach newDecision outstanding := by
  have eq : requests source ∅ (Pending.before true) = {(b,g)} := by decide
  have walk := replay newDecision (Pending.before true) [(b,g)] source (fun _ => fresh) ∅
  rw [eq] at walk
  exact walk

theorem stillAvailable : enabled (now true) b g := by decide

theorem atTheLastDecision :
    splitAt (process newDecision) Place.stock outstanding ∧
    ¬finalAt (process newDecision) Place.stock newDecision := by
  refine ⟨atOneContact newDecision _ _ stillAvailable,?_⟩
  exact (lastSplit (D := process newDecision) termination Place.stock newDecision).mpr
    ⟨outstanding,reachable,atOneContact newDecision _ _ stillAvailable⟩

theorem mayLoseU :
    (one (now true) (marks true) b g).stock = complete ∧
    u ∈ (one (now true) (marks true) b g).stock ∧
    u ∉ (two (now true) (marks true) b g).stock := by decide

theorem differs :
    finalAt (process outstanding) Place.marks outstanding ∧
    ¬ finalAt (process outstanding) (fun w => u ∈ w.stock) outstanding := by
  have silent : (marks true b).sent = false := by decide
  refine ⟨(oneDecision stillAvailable silent).1,?_⟩
  intro fixed
  have h := (sameAnswer stillAvailable (marks true) (fun w => u ∈ w.stock)).mp fixed
  exact mayLoseU.2.2 (Eq.mp h mayLoseU.2.1)

/-- Even all original eight-state records, plus all materials
other than the disputed one, leave the question undecided. -/
theorem noPrediction :
    ¬∃ read : Field M → State M → Prop, ∀ w, finishes outstanding w →
      (u ∈ w.stock ↔ read w.marks (w.stock.erase u)) := by
  rintro ⟨read,works⟩
  have part : finalAt (process outstanding) (fun w => w.stock.erase u) outstanding := by
    apply (sameAnswer stillAvailable (marks true) (fun w => w.stock.erase u)).mpr
    exact (by decide : (one (now true) (marks true) b g).stock.erase u =
      (two (now true) (marks true) b g).stock.erase u)
  apply differs.2
  intro a b' ea eb
  have materials : a.stock.erase u = b'.stock.erase u := part _ _ ea eb
  have signals : a.marks = b'.marks := differs.1 _ _ ea eb
  apply propext
  change u ∈ a.stock ↔ u ∈ b'.stock
  rw [works a ea,works b' eb,signals,materials]

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
