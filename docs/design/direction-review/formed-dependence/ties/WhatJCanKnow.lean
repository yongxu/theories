import RemainingEdges

/-! Whose observation? Both endpoints together have all their own
links. One more edge, or an otherwise unavailable probe, can separate
the two worlds. The allowed probe would already cause the very loss
one might want to prevent. -/
namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties Finset

def insideView (s : Site) (d : Bool) := view s (pair (firstPair d))
def wouldAdd (s : Site) (e : Call G) := child e ∉ s.here

theorem both_sides (d : Bool) :
    insideView (linked d) d = insideView (absent d) d ∧
    one (linked d) (firstPair d) = {J,traceItem d,T,K} ∧
    one (absent d) (firstPair d) = {J,traceItem d,T,K} ∧
    two (linked d) (firstPair d) = (linked d).here ∧
    two (absent d) (firstPair d) = (absent d).here ∧
    ¬ Visible (linked d) (firstPair d) ∧ Visible (absent d) (firstPair d) := by
  cases d <;> simp only [scene_eq] <;> decide

/-- Even arbitrary computations on the two endpoints' shared view
cannot tell when this call will be constructive. -/
theorem no_direct_rule (d : Bool) :
    ¬ ∃ readout : Site → Prop, ∀ s ∈ [linked d,absent d],
      readout (insideView s d) ↔ wouldAdd s (firstPair d) := by
  rintro ⟨r,w⟩
  have a := w (linked d) (by simp)
  have b := w (absent d) (by simp)
  rw [(both_sides d).1] at a
  have n : U ∉ (absent d).here := by cases d <;> decide
  have p := (b.mpr (by rw [wouldAdd,(new_pair d).1]; exact n))
  have h := a.mp p
  rw [wouldAdd,(new_pair d).1] at h
  exact h (by cases d <;> decide)

theorem two_suffice (d : Bool) (s : Site) (h : s ∈ [linked d,absent d]) :
    child (firstPair d) ∉ two s (firstPair d) ↔ wouldAdd s (firstPair d) := by
  obtain ⟨_,_,_,k,m,_⟩ := both_sides d
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · rw [k]; rfl
  · rw [m]; rfl

/-- Allow J one extra attempt with U. When it succeeds its product
was absent even from the intact inventory. In the other world it
misses. Neither scene has a call granting that attempt. -/
theorem direct_probe (d : Bool) :
    enabled (linked d).here J U ∧ J*U ∉ (linked d).here ∧
    step (linked d).here J U = insert (J*U) (linked d).here ∧
    ¬enabled (absent d).here J U ∧ step (absent d).here J U = (absent d).here ∧
    ¬Ready (linked d) (J,U) ∧ ¬Ready (absent d) (J,U) ∧
    U ∈ one (linked d) (J,K) ∧ U ∉ one (absent d) (J,K) := by
  cases d <;> decide

/-- Any nonempty internal attempt in the intact scene removes U
on its first step. It cannot first prepare a non-destructive test. -/
theorem no_safe_first (d : Bool) {e : Call G} {l : Script G}
    (h : Ties.Local (linked d) (e::l)) :
    e = firstPair d ∧ U ∉ (Ties.act (linked d) e).here := by
  have g := ready_iff.mp h.1
  rw [(first_chance d).2.2.2.2.2.1,mem_singleton] at g
  obtain ⟨_,_,_,a,b,_⟩ := new_pair d
  rw [g,a]
  exact ⟨rfl,b⟩

end Composite.Possibility.Four.Echo.Linked
