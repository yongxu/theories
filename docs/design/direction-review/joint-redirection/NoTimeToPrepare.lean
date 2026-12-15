import ThreeInsteadOfTwo

/-! Three attempts, unknown presence of the target and exact cleanup. In the history without the target the first trial must miss. No auxiliary product can be made first. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.TwoWorlds
open Several Roles
variable {a b c d : G} {r u v : Plan G} {T : State G → Prop}

def exactBoth (s : State G) (z : G) (n : ℕ) (p : Plan G) :=
  endsAt s s (insert z s) n p ∧ endsAt (insert z s) (insert z s) (insert z s) n p

theorem nextEnd {t' : State G} (ok : endsAt P t t' (n+1) (.ask x y p q)) :
    endsAt P (step t x y) t' n (if enabled t x y then p else q) := by
  rw [endsAt,finish,path,run,keptDuring] at ok
  exact ⟨ok.1.2,ok.2⟩

theorem anyNew (out : z ∉ s) (plus : endsAt s s t (n+1) (.ask x y p q))
    (on : enabled s x y) (diff : x*y ≠ z) : x*y ∉ s ∧ z ∉ step s x y := by
  have keep := keptAt plus.1 (Nat.succ_le_succ (Nat.zero_le n))
  refine ⟨fun m => ?_,fun m => out ((notChanged _ diff.symm).mp m)⟩
  have safe := keep m
  change x*y ∈ step s x y at safe
  rw [step,if_pos on,target] at safe
  exact safe m

theorem needTwo (old : a ∈ s) (out : z ∉ s) (now : z ∈ t) (gone : a ∉ t)
    (end' : finish s 1 p = t) : False := by
  have eq := justAdded out (end'.symm ▸ now)
  exact gone (end' ▸ (eq.symm ▸ (mem_insert_of_mem old : a ∈ insert z s)))

theorem earlyCreation (out : z ∉ s) (on : enabled s x y)
    (ok : endsAt s s (insert z s) 2 (.ask x y p q)) : x*y = z := by
  by_contra diff
  obtain ⟨new,absent⟩ := anyNew out ok on diff
  have first := nextEnd ok
  rw [if_pos on] at first
  have extra : x*y ∈ step s x y := by rw [inserted on new];exact mem_insert_self ..
  exact needTwo extra absent (mem_insert_self ..) (by simp [diff,new]) first.2

theorem mustMiss (out : z ∉ s)
    (ok : exactBoth s z 3 (.ask x y p q)) : ¬enabled s x y := by
  intro on
  have hit := enabledMore (subset_insert z s) on
  have different : x*y ≠ z := by
    intro e
    have keep := keptAt ok.2.1 (by decide : 1 ≤ 3) (mem_insert_self z s)
    change z ∈ step (insert z s) x y at keep
    rw [step,if_pos hit,e,target] at keep
    exact keep (mem_insert_self ..)
  obtain ⟨fresh,absent⟩ := anyNew out ok.1 on different
  have l := nextEnd ok.1
  have h := nextEnd ok.2
  rw [if_pos on] at l
  rw [if_pos hit,(outOfWay out on different).1] at h
  have old : x*y ∈ step s x y := by rw [inserted on fresh];exact mem_insert_self ..
  have seen : z ∈ finish (step s x y) 2 p := l.2.symm ▸ mem_insert_self ..
  have other : z ∈ finish (insert z (step s x y)) 2 p := h.2.symm ▸ mem_insert_self ..
  cases p with
  | stop => exact absent seen
  | ask a b p q =>
    have off := (firstIsAProbe absent seen other).1
    have e := l.2
    rw [finish,path,if_neg off,run,show step (step s x y) a b = step s x y from if_neg off] at e
    exact needTwo (p := q) old absent (mem_insert_self ..) (by simp [different,fresh]) e

end Handoff.TwoWorlds

end JointDecision.Attempts.Futures
