import SameSuccessfulPast

/-! One post-contact attempt becomes possible if an original participant
can temporarily stand down. Return it and check the subsequent protocol. -/
set_option autoImplicit false
namespace Concern.Pending
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff
open Several Four Four.Local Shared
set_option maxRecDepth 4096

/-- A plan with at most one further contact implies a missing operand
at the cut, irrespective of how the intermediate state was reached. -/
theorem interruption {s t : State M} {n : ℕ} {p : Plan M}
    (short : n ≤ 1) (ok : sameEnd s (step s b g) t n p) : b ∉ s ∨ g ∉ s := by
  by_cases hb : b ∈ s
  · exact .inr fun hg => Nat.not_le_of_gt (two_after ⟨hb,hg,facts.1.2.2⟩ ok) short
  exact .inl hb

def shield : Call M := (f,key 4)
def gap := step added f (key 4)
def prepare := path now 2 (talk false (key 4)) ++ [shield]

theorem oneAfter :
    run now prepare = gap ∧ gap = added.erase b ∧ b ∈ added ∧
    keptDuring (now.erase b) now prepare ∧ ¬ enabled gap b g ∧
    run gap [shield] = added ∧ run (step gap b g) [shield] = added := by
  have eq : run now prepare = gap := by
    rw [prepare,Composite.append,← finish,askNow.1.2]
    rfl
  have back : run gap [shield] = added := by
    change step (step added f (key 4)) f (key 4) = added
    rw [undo]
  have off : ¬ enabled gap b g := by decide
  refine ⟨eq,by decide,by decide,?_,off,
    (common_suffix_iff gap added b g [shield]).mpr ⟨off,back⟩⟩
  change keptDuring (now.erase b) now [(key 4,u),(b,g),shield]
  simp only [keptDuring]
  decide

/-- Check the actual updates, not just the final material state.
The old attempt is either absent or suspended by b's absence. -/
theorem backAtWork (events : List Event) {l : Script M} (hs : l = [] ∨ l = [(b,g)]) :
    let route := prepare ++ l ++ [shield]
    run now route = added ∧ keptDuring (now.erase b) now route ∧
      handlesAll (run now route) (Shared.written now memory route) events := by
  have ready : stays 4 added (Shared.written now memory (prepare ++ [shield])) := by
    simp only [stays,fits,between,quiet]
    decide
  have e := oneAfter
  rcases hs with rfl|rfl
  · dsimp only
    rw [List.append_nil,Composite.append,e.1,e.2.2.2.2.2.1]
    refine ⟨rfl,?_,beyond ready _⟩
    change keptDuring (now.erase b) now [(key 4,u),(b,g),shield,shield]
    simp only [keptDuring]
    decide
  · dsimp only
    have mat : run now (prepare ++ [(b,g)] ++ [shield]) = added := by
      rw [Composite.append,Composite.append,e.1,run,run]
      exact e.2.2.2.2.2.2
    have same : Shared.written now memory (prepare ++ [(b,g)] ++ [shield]) =
        Shared.written now memory (prepare ++ [shield]) := by
      rw [List.append_assoc,Shared.sequence,Shared.sequence now memory prepare [shield],e.1]
      change Shared.written gap (Shared.written now memory prepare) ((b,g)::[shield]) = _
      rw [Shared.written,show step gap b g = gap from if_neg e.2.2.2.2.1,
        show tick gap (Shared.written now memory prepare) b g = Shared.written now memory prepare from if_neg e.2.2.2.2.1]
    rw [mat,same]
    refine ⟨rfl,?_,beyond ready _⟩
    change keptDuring (now.erase b) now [(key 4,u),(b,g),shield,(b,g),shield]
    simp only [keptDuring]
    decide

end Concern.Pending
