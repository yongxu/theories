import WhatSwitchingCosts

/-! In two attempts a difference in the target forces a different
first answer if every possible initial difference commutes with the
target. Both states can contain other, different products. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s t a b P R H : State G}
    {x y z w r : G} {p q : Plan G} {T : State G → Prop}

def alike (z : G) (a b : State G) :=
  ∀ x, x*z ≠ z*x → (x ∈ a ↔ x ∈ b)

theorem sameStep (h : enabled a x y ↔ enabled b x y) (w : G) :
    (w ∈ step a x y ↔ w ∈ step b x y) ↔ (w ∈ a ↔ w ∈ b) := by
  by_cases eq : w = x*y
  · subst w
    rw [step,step,if_congr h rfl rfl]
    split
    · rw [target,target]; tauto
    exact Iff.rfl
  rw [notChanged _ eq,notChanged _ eq]

theorem oneLeft (same : alike z a b) (l : z ∈ finish a 1 p)
    (r : z ∈ finish b 1 p) : z ∈ a ↔ z ∈ b := by
  cases p with
  | stop => exact iff_of_true l r
  | ask x y p q =>
    by_cases eq : z = x*y
    · subst z
      have both : enabled a x y ↔ enabled b x y := by
        by_cases act : x*y ≠ y*x
        · rw [enabled,enabled,same x (parentsAct act).1,same y (parentsAct act).2]
        simp [enabled,act]
      exact (sameStep both _).mp (iff_of_true l r)
    exact iff_of_true ((notChanged _ eq).mp l) ((notChanged _ eq).mp r)

theorem firstAnswer (same : alike z a b)
    (l : z ∈ finish a 2 (.ask x y p q)) (r : z ∈ finish b 2 (.ask x y p q))
    (ans : enabled a x y ↔ enabled b x y) : z ∈ a ↔ z ∈ b := by
  rw [finish,path,run,if_congr ans rfl rfl] at l
  rw [finish,path,run] at r
  exact (sameStep ans _).mp (oneLeft (p := if enabled b x y then p else q)
    (fun i h => (sameStep ans _).mpr (same i h)) l r)

theorem cannotFillTwo (ne : z ≠ r) (mz : z ∉ s) (mr : r ∉ s)
    (l : z ∈ finish s 1 p) (h : r ∈ finish s 1 p) : False := by
  cases p with
  | stop => exact mz l
  | ask x y p q =>
    by_cases eq : z = x*y
    · exact mr ((notChanged _ (Ne.symm (eq ▸ ne : x*y ≠ r))).mp h)
    exact mz ((notChanged _ eq).mp l)

end JointDecision.Attempts.Futures.Handoff.Several
