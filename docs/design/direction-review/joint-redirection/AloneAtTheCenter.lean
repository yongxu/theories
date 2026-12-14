import AnySender

/-! On a finite collection the only possible residue once every
noncentral contribution has participated is the initial signed sum.
For a distribution from the zero origin this also vanishes. -/
set_option autoImplicit false
namespace Division.Return.OpenContact
open Finset JointDecision.Field
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
  {r : State I K} {m : I}

theorem sumFixed (h : Hub r.rows m) (i j : I) :
    ∑ a, (meet r i j).data a = ∑ a, r.data a := by
  by_cases hit : effective r i j
  · have on := ((Amount.admissible h r.data i j).mp hit).2
    have atBoth := passes_unit r.data on.1 on.2.1
    have e : (meet r i j).data = fun a =>
        r.data a + (if a = j then r.data i else 0) - (if a = i then r.data i else 0) := by
      rw [(fire h hit).1]
      funext a
      change pass _ _ _ _ _ = _
      by_cases x : a = i
      · subst a;simp [atBoth.1,on.1]
      by_cases y : a = j
      · subst a;simp [atBoth.2,x]
      simp [pass,effect,x,y]
    simp [e,sum_sub_distrib,sum_add_distrib]
  rw [miss hit]

omit [DecidableEq I] in
theorem residue (h : Hub r.rows m) (all : ∀ i, ¬pending r i) :
    r.data m = ∑ i, r.data i ∧ ∀ i, i ≠ m → r.data i = 0 := by
  have rest : ∀ i, i ≠ m → r.data i = 0 := by
    intro i im
    by_contra nz
    exact all i ⟨h.unit _ im,nz⟩
  exact ⟨by rw [sum_eq_single m (fun i _ im => rest i im) (by simp)],rest⟩

def quiet (r : State I K) := ∀ i j, ¬effective r i j

omit [DecidableEq I] in
theorem silence (h : Hub r.rows m) (total : JointDecision.Field.balanced r.data) :
    quiet r ↔ ∀ i, ¬pending r i := by
  constructor
  · exact fun off i p => off i m ((sendTo h i).mp p)
  · intro all i j on
    obtain ⟨single,rest⟩ := residue h all
    have nz := ((Amount.admissible h r.data i j).mp on).1
    by_cases eq : i = m
    · exact nz (eq ▸ single.trans total)
    exact nz (rest i eq)

omit [DecidableEq I] in
theorem emptyIfQuiet (h : Hub r.rows m) (total : JointDecision.Field.balanced r.data) (off : quiet r) :
    ∀ i, r.data i = 0 := by
  obtain ⟨single,rest⟩ := residue h ((silence h total).mp off)
  intro i
  by_cases e : i = m
  · rw [e];exact single.trans total
  exact rest i e

end Division.Return.OpenContact
