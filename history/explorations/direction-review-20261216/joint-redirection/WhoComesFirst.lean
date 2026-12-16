import OppositeDirections

/-! Let everybody offer any number of proposals. Wrong offers are allowed. A fixed priority selects one proposal before any reaction is attempted. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

open TwoWorlds

abbrev Proposal := M × Call M

/-- Only the selected proposal has to work. A proposal is issued
by a present participant, from the left or the right of the call. -/
def chosen (s : State M) (send : Proposal → Prop) (higher : Proposal → Proposal → Prop) :=
  ∃ winner : Proposal, winner.1 ∈ s ∧ send winner ∧
    (winner.1 = winner.2.1 ∨ winner.1 = winner.2.2) ∧
    winner.2 ∈ probes s v ∧
    ∀ other : Proposal, other.1 ∈ s → send other → other ≠ winner → higher winner other

theorem inEither {s : State M} {i : M} {p : Call M} (hi : i ∈ s)
    (part : i = p.1 ∨ i = p.2) (test : p ∈ probes s v) : i ∈ availableOn s v := by
  obtain ⟨x,y⟩ := p
  obtain ⟨off,⟨a,b,ne⟩,safe⟩ := tests.mp test
  refine mem_filter.mpr ⟨hi,?_⟩
  change i = x ∨ i = y at part
  rcases part with rfl|rfl
  · obtain rfl := (mem_insert.mp b).resolve_right (fun m => off ⟨hi,m,ne⟩)
    exact ⟨ne,.inl safe⟩
  obtain rfl := (mem_insert.mp a).resolve_right (fun m => off ⟨m,hi,ne⟩)
  exact ⟨ne.symm,.inr safe⟩

theorem staticPriority {higher : Proposal → Proposal → Prop}
    (priority : ∀ p q, higher p q → ¬higher q p)
    {one two : Proposal → Prop}
    (same : ∀ p : Proposal, p.1 = f ∨ p.1 = h → (one p ↔ two p))
    (l : chosen whenC one higher) (r : chosen whenA two higher) : False := by
  obtain ⟨x,xh,xs,xp,xt,xwin⟩ := l
  obtain ⟨y,yh,ys,yp,yt,ywin⟩ := r
  have xx := inEither xh xp xt
  have yy := inEither yh yp yt
  have there : x.1 ∈ whenA := by
    rw [sameOptionsToStart.1,← sameOptionsToStart.2] at xx
    exact (mem_filter.mp xx).1
  have back : y.1 ∈ whenC := by
    rw [sameOptionsToStart.2,← sameOptionsToStart.1] at yy
    exact (mem_filter.mp yy).1
  rw [sameOptionsToStart.1,mem_insert,mem_singleton] at xx
  rw [sameOptionsToStart.2,mem_insert,mem_singleton] at yy
  have diff : x ≠ y := fun e => disjoint_left.mp disjointProbes xt (e.symm ▸ yt)
  exact priority _ _ (xwin y back ((same y yy).mpr ys) diff.symm)
    (ywin x there ((same x xx).mp xs) diff)

theorem noRank {Q : Type*} (read : M → Script M → Q) (issue : Proposal → Q → Prop)
    (atF : locally f (read f)) (atH : locally h (read h))
    {higher : Proposal → Proposal → Prop} (priority : ∀ p q, higher p q → ¬higher q p) :
    ¬ (chosen whenC (fun p => issue p (read p.1 (prior ++ cFirst))) higher ∧
       chosen whenA (fun p => issue p (read p.1 (prior ++ aFirst))) higher) := by
  rintro ⟨l,r⟩
  refine staticPriority priority (fun p old => ?_) l r
  have loc : locally p.1 (read p.1) := by
    rcases old with e|e
    · rw [e];exact atF
    rw [e];exact atH
  rw [equalAtBoth old loc]

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
