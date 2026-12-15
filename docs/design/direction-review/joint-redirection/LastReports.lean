import WhatSurvives
import BeforeLoss

/-! Only histories with the same material present at delivery
must remain separated by the reports. This does not give the
observer an extra initial reading of the material. -/
set_option autoImplicit false
namespace JointDecision.Hidden.Delivery
open Composite Finset Attempts InTime.Missing InTime.Spread
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n f : ℕ} {W : Type v}
    {I V : Type} [Fintype I] [DecidableEq V]
    {tag result : W → Bool} {see : W → I → V}

def remains (tag result : W → Bool) (see : W → I → V) (n f : ℕ) :=
  (∀ w, cost (tag w) ≤ n) ∧ ∀ w v, tag w = tag v → result w ≠ result v →
    f < (changed (see w) (see v)).card

theorem tally : available tag result see (upTo f) n ↔ remains tag result see n f := by
  classical
  constructor
  · intro h
    refine ⟨fun w => h.1 w _ (mayHide ∅ (by simp)),?_⟩
    intro w v same diff
    by_contra! tooFew
    obtain ⟨z,live,ne⟩ := h.2 w v same diff _ (mayHide _ tooFew)
    exact live (mem_changed.mpr ne)
  rintro ⟨time,apart⟩
  refine ⟨fun w _ _ => time w,?_⟩
  rintro w v same diff _ ⟨z,b,rfl⟩
  by_contra! miss
  have all : changed (see w) (see v) ⊆ z := by
    intro k h
    by_contra lost
    exact (mem_changed.mp h) (miss k lost)
  exact (apart w v same diff).not_ge ((card_le_card all).trans b)

variable (fr : d.Free) (ne : i ≠ j)
include fr ne

theorem exactLoss (mi : i ∈ P) (mj : j ∈ P) (g : gap P i j)
    (tag result : W → Bool) (see : W → I → V) (n f : ℕ) :
    (able d P i j n tag result see (upTo f) ↔ remains tag result see n f) ∧
    (safely d P i j n tag result see (upTo f) ↔ remains tag result see n f) :=
  let h := combined fr ne mi mj g tag result see (upTo f) n
  ⟨h.1.trans tally,h.2.trans tally⟩

/-- When two deliveries coincide but call for different final
stocks, extra trials cannot substitute for early propagation. -/
theorem beforeErasure [DecidableEq I] (L : List (Contact I V)) (initial : W → I → V)
    {w v : W} (one : (changed (initial w) (initial v)).card ≤ 1)
    (same : tag w = tag v) (diff : result w ≠ result v)
    (ok : able d P i j n tag result (fun u => InTime.Spread.run L (initial u)) (upTo f)) :
    f ≤ L.length := by
  apply atLeast L initial one _ ok
  intro tree x y
  rw [same] at x
  exact diff (distinctResults fr ne (x.symm.trans y))

end JointDecision.Hidden.Delivery
