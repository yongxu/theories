import AtItsFirstAppearance

/-! The only positive request is that z be there at the end.
Neither withdrawal nor a change in the evidence is requested.
Was it necessary for some part of the old stock to disappear
even temporarily? P records what to test for this loss. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P : State G}
    {x y z : G} {p : Plan G} {n : ℕ} {L : Script G}

def keptDuring (P s : State G) : Script G → Prop
  | [] => P ⊆ s
  | (x,y)::L => P ⊆ s ∧ keptDuring P (step s x y) L

theorem keptDuring.initial (h : keptDuring P s L) : P ⊆ s := by
  cases L with
  | nil => exact h
  | cons c L => obtain ⟨x,y⟩ := c;exact h.1

def fulfills (P s : State G) (z : G) (n : ℕ) (p : Plan G) :=
  z ∈ finish s n p ∧ keptDuring P s (path s n p)

def possibleWhile (P s : State G) (z : G) (n : ℕ) :=
  ∃ p, fulfills P s z n p ∧ fulfills P (insert z s) z n p

/-- Strengthen the final request to include every old item,
even ones not protected during the process. -/
def restores (P s : State G) (z : G) (n : ℕ) :=
  ∃ p, fulfills P s z n p ∧ fulfills P (insert z s) z n p ∧
    s ⊆ finish s n p ∧ s ⊆ finish (insert z s) n p

theorem restores.weak (h : restores P s z n) : possibleWhile P s z n := by
  obtain ⟨p,l,r,_⟩ := h;exact ⟨p,l,r⟩

/-- Every immediate way to make the two histories answer
differently would toggle a protected item. -/
def blockedBy (P s : State G) (z : G) :=
  ∀ x ∈ s, x*z ≠ z*x → x*z ∈ P ∧ z*x ∈ P

/-- Before the first divergent answer there may be time to
form a new contact. The prefix may add and remove items. -/
def canExpose (P s : State G) (z : G) (n : ℕ) :=
  ∃ L : Script G, L.length + 2 ≤ n ∧ z ∉ seen s L ∧ ¬blockedBy P (seen s L) z

theorem beforeLast (out : z ∉ s) (ok : possibleWhile P s z n) :
    sooner s {z} n := by
  obtain ⟨p,l,r⟩ := ok
  rcases forcedChoice (goal := {z}) (n := n) out
    ⟨p,singleton_subset_iff.mpr l.1,singleton_subset_iff.mpr r.1⟩ with
    ⟨A,_,a,miss⟩|v
  · exact (miss ((endSub ..) (a (mem_singleton_self z)))).elim
  exact v

theorem adding.protect (h : adding s L) (sub : P ⊆ s) : keptDuring P s L := by
  induction L generalizing s with
  | nil => exact sub
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,fresh,more⟩ := h
    have inc := sub.trans (subset_insert (x*y) s)
    rw [keptDuring,inserted on fresh]
    exact ⟨sub,ih more inc⟩

theorem unprotected (on : enabled (insert z s) x y) (off : ¬enabled s x y)
    (sub : P ⊆ s) (safe : P ⊆ step (insert z s) x y) : ¬blockedBy P s z := by
  intro all
  have hit : x*y ∉ P := by
    intro m
    have hold := safe m
    rw [step,if_pos on,target] at hold
    exact hold (mem_insert_of_mem (sub m))
  obtain ⟨a,b,act⟩ := on
  rcases mem_insert.mp a with rfl|left
  · have h := (mem_insert.mp b).resolve_left (fun eq => act (by rw [eq]))
    exact hit (all _ h act.symm).2
  have eq := (mem_insert.mp b).resolve_right (fun right => off ⟨left,right,act⟩)
  subst y
  exact hit (all _ left act).1

end JointDecision.Attempts.Futures
