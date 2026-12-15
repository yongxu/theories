import FromPossibilityToActualEffect

/-! A single other stored invitation breaks both directions of the timing test. It may induce a preparation at no new external attempt, or deplete the exact place where a second offer is held. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open AfterChoice

def changesWith (s : State G) (μ : Field G) (B : Notes G) (x y : G) (n : ℕ) :=
  ∃ L : Script G, L.length ≤ n ∧
    ∀ r q, finishes ⟨s,μ,insert (x,y) B,L⟩ r → finishes ⟨s,μ,B,L⟩ q → r.stock ≠ q.stock

theorem othersCanHelp (on : enabled s x y) (out : x*y ∉ s) (μ : Field G) :
    stored s (insert (x*y,x) {(x,y)}) ∧ ¬byThen s (x*y) x 0 ∧
    changesWith s μ {(x,y)} (x*y) x 0 := by
  have different : x ≠ y := fun e => on.2.2 (by rw [e])
  have other : x ≠ x*y := (Composite.different on.2.2).1
  have first : enabled (step s x y) (x*y) x := by
    rw [inserted on out]
    refine ⟨mem_insert_self ..,mem_insert_of_mem on.1,?_⟩
    intro e
    rw [mul_assoc] at e
    exact on.2.2 (mul_left_cancel e.symm)
  have wait : update s (insert (x*y,x) {(x,y)}) x y = {(x*y,x)} := by
    have ne : (x*y,x) ≠ (x,y) := fun e => different (Prod.mk.inj e).2
    ext p
    by_cases h : p = (x*y,x)
    · subst p; simp [update,on,ne,other]
    simp [update,on,h]
  refine ⟨?_,?_,[],le_rfl,?_⟩
  · constructor
    · simp [on.1,on.2.1]
    simp [different,Ne.symm different]
  · rintro ⟨L,n,can⟩
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero n)
    exact out can.1
  have yes (P : Place G → Prop) :
      ensures ⟨s,μ,insert (x*y,x) {(x,y)},[]⟩ P ↔
      P ⟨step (step s x y) (x*y) x,tick (step s x y) (tick s μ x y) (x*y) x,∅,[]⟩ := by
    rw [onlyReturn rfl (mem_insert_of_mem (mem_singleton_self _)) on ?_,use,wait]
    · rw [onlyReturn rfl (mem_singleton_self _) first (fun _ h _ => mem_singleton.mp h),
        use,consumed first,finalStop (by rw [stopped];simp)]
    intro p h ok
    rcases mem_insert.mp h with rfl|e
    · exact (out ok.1).elim
    exact mem_singleton.mp e
  have no (P : Place G → Prop) :
      ensures ⟨s,μ,{(x,y)},[]⟩ P ↔ P ⟨step s x y,tick s μ x y,∅,[]⟩ := by
    rw [onlyReturn rfl (mem_singleton_self _) on (fun _ h _ => mem_singleton.mp h),
      use,consumed on,finalStop (by rw [stopped];simp)]
  intro p q l r
  have left := (yes (fun w => w.stock = step (step s x y) (x*y) x)).mpr rfl
  have right := (no (fun w => w.stock = step s x y)).mpr rfl
  rw [left _ l,right _ r]
  exact ((forced first).mp rfl).1

theorem othersCanPrevent (on : enabled s x y) (here : x*y ∈ s) (μ : Field G) :
    stored s (insert (y,x*y) {(x,y)}) ∧ byThen s y (x*y) 0 ∧
    ∀ n, ¬changesWith s μ {(x,y)} y (x*y) n := by
  have ne : y ≠ x*y := (Composite.different on.2.2).2
  have contact : enabled s y (x*y) := by
    refine ⟨on.2.1,here,?_⟩
    intro eq
    rw [← mul_assoc] at eq
    exact on.2.2 (mul_right_cancel eq.symm)
  refine ⟨?_,⟨[],le_rfl,contact⟩,?_⟩
  · constructor
    · simp [on.2.1,here]
    simp [ne,Ne.symm ne]
  rintro n ⟨L,_,all⟩
  have gone : update s (insert (y,x*y) {(x,y)}) x y = ∅ := by
    ext p
    simp only [update,if_pos on,mem_filter,mem_erase,mem_insert,mem_singleton,notMem_empty]
    exact iff_of_false (fun h => h.1.2.elim (fun e => h.2 (by rw [e])) h.1.1) id
  let t : Place G := ⟨s,μ,insert (y,x*y) {(x,y)},L⟩
  let u : Place G := ⟨s,μ,{(x,y)},L⟩
  let v : Place G := ⟨step s x y,tick s μ x y,∅,L⟩
  have l : Next t v := by
    have h : Next t (use t x y L) := .returnOf (mem_insert_of_mem (mem_singleton_self _)) on
    simpa only [t,use,gone] using h
  have r : Next u v := by
    have h : Next u (use u x y L) := .returnOf (mem_singleton_self _) on
    simpa only [u,use,consumed on] using h
  obtain ⟨w,done⟩ := inevitable (D := process v) termination v
  have both (z : Place G) (e : Next z v) : finishes z w :=
    fromBefore (.ofStep e) ((switch v z).mp done)
  exact all w w (both t l) (both u r) rfl

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
