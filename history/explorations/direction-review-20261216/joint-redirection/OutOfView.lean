import OneDevelopingHistory

/-! Track one actual missing opportunity on the two runs of a
given policy, instead of asking only whether a policy exists. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s P : State G}
    {z x : G} {m n : ℕ} {p : Plan G}

theorem keptAt (kept : keptDuring P s (path s n p)) (time : m ≤ n) :
    P ⊆ finish s m p := by
  induction m generalizing n s p with
  | zero => exact kept.initial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases p with
      | stop => exact kept.initial
      | ask x y a b =>
        rw [path,keptDuring] at kept
        rw [finish,path,run]
        exact ih kept.2 (by omega)

theorem outsideProtection (kept : keptDuring P s (path s n p))
    (loss : disappears s n p x) : x ∉ P := by
  obtain ⟨k,b,_,after⟩ := loss
  exact fun m => after (keptAt kept (Nat.succ_le_of_lt b) m)

def opportunityLost (s : State G) (n : ℕ) (p : Plan G) (x : G) :=
  ∃ k < n, ∃ y, enabled (finish s k p) y x ∧ x ∉ finish s (k+1) p ∧
    ¬enabled (finish s (k+1) p) y x

theorem noLongerPossible (loss : disappears s n p x) : opportunityLost s n p x := by
  obtain ⟨k,b,here,gone⟩ := loss
  have way := (connected.after (s := s) p k).symm.trans (connected.after p (k+1))
  obtain ⟨y,l,r⟩ := remembered way here gone
  exact ⟨k,b,y,l,gone,r⟩

theorem whoLoses (out : z ∉ s) (conflict : ¬possibleWhile s s z n)
    (l : fulfills P s z n p) (r : fulfills P (insert z s) z n p) :
    ∃ x ∈ actsWith s z, x ∉ P ∧
      (opportunityLost s n p x ∨ opportunityLost (insert z s) n p x) := by
  obtain ⟨x,m,gone|gone⟩ := oneActuallyStops out conflict l.1 r.1
  · exact ⟨x,m,outsideProtection l.2 gone,.inl (noLongerPossible gone)⟩
  exact ⟨x,m,outsideProtection r.2 gone,.inr (noLongerPossible gone)⟩

namespace Nine
open DihedralGroup

theorem aNewcomer {p : Plan D}
    (l : fulfills seven ten goal n p) (r : fulfills seven (insert goal ten) goal n p) :
    ∃ x ∈ ({sr 2,sr 5,sr 8} : State D),
      opportunityLost ten n p x ∨ opportunityLost (insert goal ten) n p x := by
  obtain ⟨x,h,absent,loss⟩ := whoLoses eachCut.2.2.2.1 (last n) l r
  have rest : actsWith ten goal \ seven = {sr 2,sr 5,sr 8} := by decide
  exact ⟨x,by rw [← rest];exact mem_sdiff.mpr ⟨h,absent⟩,loss⟩

end Nine
end JointDecision.Attempts.Futures
