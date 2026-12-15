import NamingTwo

/-! Opening the two slots earlier can change the very history from
which the two-slot solution was inferred. This is a test at the
specified prefix, not a schedule forcing either party to move first. -/
namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

def justBornJ (d : Bool) : Script G := [recordAt d,(X,K)]

def shortBook (d : Bool) (i : G) :=
  readAt i [] (events old (past ++ justBornJ d))

theorem singleton_now (d : Bool) : shortBook d J = [((X,K),true)] := by
  have h : run old past = near.here := by
    rw [← recovered_past,point,same_matter]; rfl
  rw [shortBook,events_append,read_append,h]
  have a : events near.here (justBornJ d) = [(recordAt d,true),((X,K),true)] := by
    cases d <;> decide
  rw [a]
  suffices ∀ r, readAt J r [(recordAt d,true),((X,K),true)] = [((X,K),true)]
    from this _
  intro r
  cases d <;> rfl

theorem before_the_message (d : Bool) :
    let s := run old (past ++ justBornJ d)
    let p := firstPair d
    Live point.here (justBornJ d) ∧
    U ∈ s ∧ permits s (shortBook d) p ∧
    step s p.1 p.2 = s.erase U ∧ U ∉ step s p.1 p.2 := by
  have h : run old past = near.here := by
    rw [← recovered_past,point,same_matter]; rfl
  rw [append,h,recovered_past]
  dsimp only
  refine ⟨?_,?_,⟨?_,J,?_,?_⟩,?_,?_⟩
  · simp only [justBornJ,Live]; cases d <;> decide
  · cases d <;> decide
  · cases d <;> decide
  · cases d <;> decide
  · rw [singleton_now]; cases d <;> decide
  · cases d <;> decide
  · cases d <;> decide

end Composite.Possibility.Four.Echo
