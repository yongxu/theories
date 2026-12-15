import HowLongCanItHelp

/-! Distinguish adding material from moving the boundary of the
protection request. For fixed P, enlarging the known material can
never turn a positive answer into a negative one. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P Q : State G}
    {z : G} {m n : ℕ}

theorem moreCanHelp (sub : P ⊆ s) (more : s ⊆ t) (out : z ∉ t)
    (time : m ≤ n) (ok : possibleWhile P s z m) : restores P t z n := by
  obtain ⟨⟨A,short,got⟩,⟨L,cost,no,opening⟩⟩ :=
    (bothNeeded sub (fun h => out (more h))).mp ok
  apply (mayRestore (sub.trans more) out).mpr
  apply (bothNeeded (sub.trans more) out).mpr
  obtain ⟨B,_,k,eq⟩ := harvest more A
  obtain ⟨M,grow,b,e⟩ := harvest more L
  constructor
  · exact ⟨B,by omega,by rw [eq];exact (got.trans (endSub ..)).trans subset_union_right⟩
  refine ⟨M,by omega,?_,?_⟩ <;> rw [addingSeen grow,e]
  · exact fun h => (mem_union.mp h).elim out no
  exact fun h => opening (fun x mx => h _ (mem_union.mpr (.inr mx)))

theorem extendingProtection (smaller : P ⊆ s) (bigger : s ⊆ t) (out : z ∉ t)
    (all : Q ⊆ t) (ok : possibleWhile P s z n)
    (fail : ¬possibleWhile Q t z n) :
    ∃ x ∈ actsWith t z, x ∈ Q ∧ x ∉ P := by
  have yes := (moreCanHelp smaller bigger out le_rfl ok).weak
  obtain ⟨p,a,b⟩ := yes
  have goal : common t z {z} n := ⟨p,singleton_subset_iff.mpr a.1,singleton_subset_iff.mpr b.1⟩
  obtain ⟨closed,late,allQ⟩ := (lossExactly all out goal).mp fail
  have no : ¬actsWith t z ⊆ P :=
    fun h => (lossExactly (smaller.trans bigger) out goal).mpr ⟨closed,late,h⟩ ⟨p,a,b⟩
  obtain ⟨x,m,f⟩ := not_subset.mp no
  exact ⟨x,m,allQ m,f⟩

theorem sufficient (out : z ∉ s) (can : canMake s z) (k : 2 ≤ n) :
    possibleWhile s s z n ↔ ¬blockedBy s s z ∨ newContact s z n := by
  rw [← not_iff_not,atAny out can k]
  simp only [not_or,not_not]

theorem allPartnersHere (out : z ∉ s) (can : canMake s z)
    (all : ∀ x : G, x*z ≠ z*x → x ∈ s) : ¬possibleWhile s s z n := by
  intro success
  have enough := byWhatTime out (beforeLast out success)
  apply (atAny out can enough).mpr _ success
  refine ⟨fun x _ d => ⟨all _ (stillActive d).1,all _ (stillActive d).2⟩,?_⟩
  rintro ⟨L,_,_,new⟩
  exact new (fun x h => all _ (mem_filter.mp h).2)

end JointDecision.Attempts.Futures
