import WhoseLossIsForced

/-! The extra item can transfer an interruption to the other
history only by itself being interrupted. This necessity holds for
any deadline at which the original conflict still persists. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s P : State G}
    {x z : G} {n : ℕ} {p : Plan G}

theorem onlyCheckLarger (sub : P ⊆ s) (out : z ∉ s) (l : z ∈ finish s n p)
    (safe : keptDuring (insert z P) (insert z s) (path (insert z s) n p)) :
    canExpose P s z n := by
  induction n generalizing p s with
  | zero => exact (out l).elim
  | succ n ih =>
    cases p with
    | stop => exact (out l).elim
    | ask a b u v =>
      rw [finish,path,run] at l
      rw [path,keptDuring] at safe
      have inc := safe.2.initial
      have holds : P ⊆ step (insert z s) a b := (subset_insert ..).trans inc
      by_cases on : enabled s a b
      · have up := enabledMore (subset_insert z s) on
        have diff : a*b ≠ z := by
          intro eq
          have here := inc (mem_insert_self z P)
          rw [(exchanges out on eq).2] at here
          exact out here
        obtain ⟨eq,fresh⟩ := outOfWay out on diff
        rw [if_pos up,eq] at safe
        rw [if_pos on] at l
        rw [eq] at holds
        have old : P ⊆ step s a b :=
          fun _ m => (mem_insert.mp (holds m)).resolve_left (fun e => out (e ▸ sub m))
        exact exposeBefore out (ih old fresh l safe.2)
      have miss : step s a b = s := if_neg on
      rw [if_neg on,miss] at l
      by_cases up : enabled (insert z s) a b
      · have t : n ≠ 0 := by rintro rfl;exact out l
        exact ⟨[],by simp;omega,out,unprotected up on sub holds⟩
      have miss' : step (insert z s) a b = insert z s := if_neg up
      rw [if_neg up,miss'] at safe
      exact exposeMore (ih sub out l safe.2)

theorem priceOfSwitch (sub : P ⊆ s) (out : z ∉ s) (cost : ¬possibleWhile P s z n)
    (l : z ∈ finish s n p) (r : fulfills P (insert z s) z n p) :
    disappears (insert z s) n p z := by
  have no : ¬keptDuring (insert z P) (insert z s) (path (insert z s) n p) := by
    intro ok
    have early := rightTime out (n := n)
      ⟨p,singleton_subset_iff.mpr l,singleton_subset_iff.mpr r.1⟩
    exact cost ((bothNeeded sub out).mpr ⟨early,onlyCheckLarger sub out l ok⟩)
  obtain ⟨x,h,loss⟩ := firstDisappearance (insert_subset (mem_insert_self ..)
    (sub.trans (subset_insert ..))) no
  have eq := (mem_insert.mp h).resolve_right (outsideProtection r.2 loss)
  exact eq ▸ loss

end JointDecision.Attempts.Futures
