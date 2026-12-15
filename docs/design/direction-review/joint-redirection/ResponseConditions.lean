import WhichOfferIsSafe

/-! Use exactly the single-command interface of LocalExecution. For the second question the default producers are a,h. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

variable {P t : State M} {vote : M → Bool} {x : M}

def care (P t : State M) (vote : M → Bool) :=
  InTime.Missing.served (withCare P t v a h) (fun _ => False) (put t vote)

def sentBy (t : State M) (vote : M → Bool) := t.filter fun y => vote y

theorem allCare : care t t vote ↔ serves t vote true := Iff.rfl

theorem onStage (y : M) :
    put t vote y = none ↔ y ∉ sentBy t vote := by simp [put,sentBy]

theorem oneCommand (good : Option M → Prop) (sole : sentBy t vote = {x}) :
    InTime.Missing.served good (fun _ => False) (put t vote) ↔ good (some x) := by
  have hx : x ∈ sentBy t vote := by rw [sole]; exact mem_singleton_self _
  have call : put t vote x = some x := if_pos (mem_filter.mp hx)
  have others : ∀ y, y ≠ x → put t vote y = none := by
    intro y ne
    rw [onStage,sole,mem_singleton]
    exact ne
  constructor
  · rintro (⟨_,no⟩ | ⟨i,j,_,sent,works,_⟩)
    · have bad := call.symm.trans (no x id)
      contradiction
    have eq : i = x := by
      by_contra ne
      have bad := sent.symm.trans (others i ne)
      contradiction
    subst i
    exact (Option.some.inj (call.symm.trans sent)).symm ▸ works
  intro works
  exact .inr ⟨x,x,id,call,works,fun y _ => others y⟩

theorem byOne (sub : P ⊆ t) (on : enabled t a h)
    (sole : sentBy t vote = {x}) :
    care P t vote ↔ v ∉ t ∨ x ∈ eligible P t v :=
  (oneCommand (withCare P t v a h) sole).trans (withCare_iff sub on (by decide))

theorem exactlyOne (sub : P ⊆ t) (on : enabled t a h) (here : v ∈ t) :
    care P t vote ↔ ∃ i ∈ eligible P t v, sentBy t vote = {i} := by
  constructor
  · intro yes
    obtain ⟨i,j,_,sent,works,others⟩ := yes.resolve_left
      (fun no => noSilence sub on (by decide) here no.1)
    unfold put at sent
    split at sent
    next q =>
      obtain rfl := Option.some.inj sent
      refine ⟨i, ((withCare_iff sub on (by decide)).mp works).resolve_left
        (not_not.mpr here),?_⟩
      ext y
      rw [mem_singleton]
      constructor
      · intro hy
        exact Classical.byContradiction fun ne => (onStage y).mp (others y id ne) hy
      rintro rfl
      exact mem_filter.mpr q
    contradiction
  rintro ⟨i,ok,eq⟩
  exact (byOne sub on eq).mpr (.inr ok)

theorem onlyOne (sub : P ⊆ t) (on : enabled t a h) (here : v ∈ t)
    (only : eligible P t v = {x}) : care P t vote ↔ sentBy t vote = {x} := by
  rw [exactlyOne sub on here,only]
  simp

theorem aloneAt (here : x ∈ t) (i : M) (one : sentBy t vote = {i}) :
    vote x = decide (x = i) := by
  have e : vote x = true ↔ x = i := by
    rw [← mem_singleton (a := i) (b := x),← one,sentBy,mem_filter]
    simp [here]
  exact Bool.eq_iff_iff.mpr (by simpa using e)

end JointDecision.Attempts.Futures.Handoff.Shared
