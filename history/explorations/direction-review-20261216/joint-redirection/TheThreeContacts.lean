import NoTimeToPrepare

/-! Extract one ordered list from the branch in which each contact misses. It must handle every admissible input, including inputs where some of those contacts never take place. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.TwoWorlds
open Several Roles
variable {a b c d : G} {r u v : Plan G} {T : State G → Prop}

def head : Plan G → Call G
  | .stop => (1,1)
  | .ask i j _ _ => (i,j)
def skip : Plan G → Plan G
  | .stop => .stop
  | .ask _ _ _ no => no

def makes (s : State G) (z a b : G) := enabled s a b ∧ a*b = z
def makeOne (s : State G) (z a b c d : G) :=
  makes s z a b ∨ (¬enabled s a b ∧ makes s z c d)

def listWorks (s : State G) (z x y a b c d : G) :=
  ¬enabled s x y ∧ makeOne s z a b c d ∧
  ((enabled (insert z s) x y ∧ x*y ∉ s) ∨
   (¬enabled (insert z s) x y ∧ commonTest s z a b))

theorem makesOnLast (out : z ∉ s) (ok : endsAt s s (insert z s) 1 p) :
    makes s z (head p).1 (head p).2 := by
  have now : z ∈ finish s 1 p := ok.2.symm ▸ mem_insert_self ..
  cases p with
  | stop => exact (out now).elim
  | ask i j _ _ =>
    change z ∈ step s i j at now
    have on : enabled s i j := Classical.byContradiction fun no =>
      out ((show step s i j = s from if_neg no) ▸ now)
    exact ⟨on,Classical.byContradiction fun e => out ((notChanged s (Ne.symm e)).mp now)⟩

theorem makeInTwo (out : z ∉ s) (ok : endsAt s s (insert z s) 2 p) :
    makeOne s z (head p).1 (head p).2 (head (skip p)).1 (head (skip p)).2 := by
  have now : z ∈ finish s 2 p := ok.2.symm ▸ mem_insert_self ..
  cases p with
  | stop => exact (out now).elim
  | ask i j yes no =>
    by_cases hit : enabled s i j
    · exact .inl ⟨hit,earlyCreation out hit ok⟩
    have later := nextEnd ok
    rw [if_neg hit,show step s i j = s from if_neg hit] at later
    exact .inr ⟨hit,makesOnLast out later⟩

theorem firstTest (out : z ∉ s) (l : endsAt s s (insert z s) 2 p)
    (r : endsAt (insert z s) (insert z s) (insert z s) 2 p) :
    commonTest s z (head p).1 (head p).2 := by
  have low : z ∈ finish s 2 p := l.2.symm ▸ mem_insert_self ..
  have high : z ∈ finish (insert z s) 2 p := r.2.symm ▸ mem_insert_self ..
  cases p with
  | stop => exact (out low).elim
  | ask i j yes no =>
    obtain ⟨off,on⟩ := firstIsAProbe out low high
    refine ⟨off,on,fun h => ?_⟩
    have keep := (nextEnd r).1.initial (mem_insert_of_mem h)
    change i*j ∈ step (insert z s) i j at keep
    rw [step,if_pos on,target] at keep
    exact keep (mem_insert_of_mem h)

theorem required (out : z ∉ s) (ok : exactBoth s z 3 p) :
    listWorks s z (head p).1 (head p).2 (head (skip p)).1 (head (skip p)).2
      (head (skip (skip p))).1 (head (skip (skip p))).2 := by
  cases p with
  | stop =>
    have bad : z ∈ finish s 3 (.stop : Plan G) := ok.1.2.symm ▸ mem_insert_self ..
    exact (out bad).elim
  | ask i j yes no =>
    have miss := mustMiss out ok
    have l := nextEnd ok.1
    rw [if_neg miss,show step s i j = s from if_neg miss] at l
    have h := nextEnd ok.2
    refine ⟨miss,makeInTwo out l,?_⟩
    by_cases hit : enabled (insert z s) i j
    · refine .inl ⟨hit,fun risk => ?_⟩
      have keep := h.1.initial (mem_insert_of_mem risk)
      change i*j ∈ step (insert z s) i j at keep
      rw [step,if_pos hit,target] at keep
      exact keep (mem_insert_of_mem risk)
    rw [if_neg hit,show step (insert z s) i j = insert z s from if_neg hit] at h
    exact .inr ⟨hit,firstTest out l h⟩

end Handoff.TwoWorlds

end JointDecision.Attempts.Futures
