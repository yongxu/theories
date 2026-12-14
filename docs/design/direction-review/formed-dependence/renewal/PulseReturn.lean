import Carried
import Freedom
import Inside
import SharedMode

namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I] {s t : Stock I K} {i j : I}

/-- This is about the response coefficients. Paid data need not
return when the response coefficients return. -/
theorem React.reverse (h : React s i j t) (ne : t ≠ s) : React t j i s := by
  obtain ⟨r,e,rfl⟩ := react_iff.mp h
  have one := e.resolve_left (fun a => ne (still r a))
  have m := restored r
  have g := (swap _ _).trans m.2.2.1
  have l := m.2.1
  have ok : Ready (step s i j) j i := ⟨r.1.symm,g,fit l g⟩
  refine react_iff.mpr ⟨ok,Or.inr l,?_⟩
  obtain ⟨a,b⟩ := returns one r.2.1
  obtain ⟨x,y⟩ := returns l g
  funext k
  by_cases p : k = j
  · subst k
    rw [source,x,source,a]
    funext n; simp [scale]
  by_cases q : k = i
  · subst k
    rw [target _ r.1.symm,y,source,target s r.1,a,b]
    funext n; simp only [scale,shift]; ring
  rw [outside _ p q,outside _ q p]

/-- A two-event history with no full stop and no change
of the final response stock can nevertheless have a complete contact
graph in its middle and a missing edge at both ends. -/
theorem Shared.repeated :
    React Shared.start Shared.middle Shared.right Shared.result ∧
    React Shared.result Shared.right Shared.middle Shared.start ∧
    (∀ i j, i ≠ j → Meets Shared.result i j) ∧
    ¬Meets Shared.start Shared.left Shared.middle := by
  have ne : Shared.result ≠ Shared.start := by
    intro e
    have m := Shared.complete Shared.left Shared.middle (by decide)
    rw [e] at m
    exact Shared.before m
  exact ⟨Shared.real,Shared.real.reverse ne,Shared.complete,Shared.before⟩

end Division.Return
