import Lines
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Countable.Defs

/-! A shared list of displacements visits every target once in
ordinary mode and arbitrarily far down the list in amplified mode.
Only the lengths of the side lines will vary. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G]

structure Catalog (G : Type*) [AddCommGroup G] where
  toSite : ℕ → G
  all : Function.Surjective toSite
  large : ∀ x N, ∃ k ≥ N, toSite k = ((k+1)^2:ℕ) • x

theorem catalog_exists (G : Type*) [AddCommGroup G] [Countable G] :
    Nonempty (Catalog G) := by
  obtain ⟨f,s⟩ := exists_surjective_nat (G × Bool)
  let label := fun k => f (Nat.unpair k).1
  let toSite := fun k : ℕ =>
    if (label k).2 then ((k+1)^2:ℕ) • (label k).1 else (label k).1
  refine ⟨⟨toSite,?_,?_⟩⟩
  · intro x
    obtain ⟨i,h⟩ := s (x,false)
    exact ⟨Nat.pair i 0,by simp [toSite,label,h]⟩
  · intro x N
    obtain ⟨i,h⟩ := s (x,true)
    exact ⟨_,Nat.right_le_pair i N,by simp [toSite,label,h]⟩

namespace Catalog
variable (C : Catalog G)

def lay (length : ℕ → ℕ) : TrackPlan G where
  jump := C.toSite
  len k := length k + 1
  positive _ := Nat.succ_pos _

def shared (p q : ℕ → ℕ) (m : ℕ) : ℕ → ℕ :=
  fun k => if k ≤ m then max (p k) (q k) else p k

theorem shared_match (p q : ℕ → ℕ) (m : ℕ) :
    ∀ k ≤ m, C.toSite k = C.toSite k ∧
      (C.lay (shared p q m)).len k = (C.lay (shared q p m)).len k := by
  intro k h
  exact ⟨rfl,by simp [lay,shared,h,max_comm]⟩

/-- A finite list of exact travel times can be included in the
common horizon. Pick one of the explicitly available routes for
each query before choosing the horizon. -/
theorem horizon (p q : ℕ → ℕ) (F : Finset G) (N : ℕ) :
    ∃ m ≥ N, ∀ x ∈ F, ∃ k ≤ m, C.toSite k = x ∧
      (C.lay (shared p q m)).length k ≤ m ∧
      (C.lay (shared q p m)).length k ≤ m := by
  choose r atSite using C.all
  let cost := fun x => r x + (max (p (r x)) (q (r x)) + 1) + 1 + r x
  let m := max N (F.sup cost)
  refine ⟨m,le_max_left _ _,?_⟩
  intro x h
  have t : cost x ≤ m := (Finset.le_sup (f := cost) h).trans (le_max_right _ _)
  have le : r x ≤ m := by unfold cost at t; omega
  refine ⟨_,le,atSite x,?_,?_⟩
  · simpa only [length,lay,shared,if_pos le] using t
  · simpa only [length,lay,shared,if_pos le,max_comm (q _) (p _)] using t

end Catalog
end
end Relay.TrackPlan
