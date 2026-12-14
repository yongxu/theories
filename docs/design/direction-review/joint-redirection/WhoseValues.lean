import ThroughZero

/-!
Compute the amount from the distinct sites that held the packet.
No list of sites is recorded inside the relay.
-/
set_option autoImplicit false
namespace Division.Return.Amount
open Finset
variable {I K : Type} [Fintype K] [DecidableEq I]

def gathered (initial : Values I) (A : Finset I) (r : Relay I K) :=
  r.holder ∈ A ∧ value r = ∑ i ∈ A, initial i ∧
  ∀ i, i ≠ r.holder → r.data i = if i ∈ A then 0 else initial i

def met (r : Relay I K) (s : ℕ → I) : ℕ → Finset I
  | 0 => {r.holder}
  | n+1 => insert (r.run s (n+1)).holder (met r s n)

variable {r : Relay I K} {m : I} {v : Values I} {A : Finset I}

theorem collect (past : History r m) (h : gathered v A r) (i : I) :
    gathered v (insert (r.offer i).holder A) (r.offer i) := by
  by_cases ne : r.offer i ≠ r
  · obtain ⟨_,place,react,_,data⟩ := past.moves ne
    have a := react.ready
    have sum := passes_unit r.data a.1 a.2.1
    refine ⟨mem_insert_self ..,?_,?_⟩
    · rw [value,place,data,sum.2,h.2.2 i a.1.symm,show r.data r.holder = _ from h.2.1]
      by_cases old : i ∈ A
      · rw [insert_eq_of_mem old,if_pos old,zero_add]
      · rw [sum_insert old,if_neg old]
    · intro j distinct
      rw [place] at distinct ⊢
      rw [data]
      by_cases e : j = r.holder
      · subst j
        rw [sum.1,if_pos (mem_insert_of_mem h.1)]
      · rw [pass,if_neg e,effect,if_neg distinct,h.2.2 _ e]
        simp [distinct]
  · rw [not_ne_iff.mp ne,insert_eq_of_mem h.1]
    exact h

theorem reads (h : History r m) (s : ℕ → I) (n : ℕ) :
    gathered r.data (met r s n) (r.run s n) := by
  induction n with
  | zero =>
    simp [gathered,value,met,Relay.run]
    intro i e; simp [e]
  | succ n ih =>
    obtain ⟨_,past⟩ := h.reached s n
    rw [met,Relay.run]
    exact collect past ih _

theorem covered (r : Relay I K) (s : ℕ → I) (n : ℕ) (i : I) :
    i ∈ met r s n ↔ ∃ t, t ≤ n ∧ (r.run s t).holder = i := by
  induction n with
  | zero => simp [met,Relay.run,eq_comm]
  | succ n ih =>
    rw [met,mem_insert,ih]
    constructor
    · rintro (a|⟨t,le,e⟩)
      · exact ⟨_,le_rfl,a.symm⟩
      · exact ⟨t,by omega,e⟩
    · rintro ⟨t,le,e⟩
      rcases Nat.eq_or_lt_of_le le with h|h
      · subst t;exact .inl e.symm
      · exact .inr ⟨t,by omega,e⟩

end Division.Return.Amount
