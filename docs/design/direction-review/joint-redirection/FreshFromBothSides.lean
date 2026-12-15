import TheOrdersInTheStock

/-! The newly formed site obtains its own signal even when the same product existed and was lost earlier. No old state or role is copied into it. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared
variable {k : G}

/-- A description of the result, not the local rule. -/
def settled (μ : Field G) (x y k a : G) : Tag :=
  if a = x then send (μ x) else
  if a = y then ⟨(μ y).sent,3⟩ else
  if a = k then ⟨true,2⟩ else
  if a = k*y ∨ a = x*k then fresh else μ a

theorem wholeChange (μ : Field G) (made : x*y = k)
    (e : x*y ≠ y*x) (left : x ≠ k*y) (right : y ≠ x*k) (o : Fin 6) :
    changesBy μ ((x,y)::permute (k,y) (x,k) o) = settled μ x y k := by
  have l : k*y ≠ y*k := by rw [← made];exact (new_partners e).2
  have r : x*k ≠ k*x := by rw [← made];exact (new_partners e).1
  have ne : x ≠ y := fun h => e (by rw [h])
  have xk : x ≠ k := fun h => r (by rw [h])
  have ky : k ≠ y := fun h => l (by rw [h])
  rw [changesBy,inAnyOrder l r ne left right]
  let v₀ := exchange μ x y
  let v₁ := exchange v₀ x k
  let v₂ := exchange v₁ x k
  let v₃ := exchange v₂ k y
  have new : v₀ k = fresh := by unfold v₀;rw [← made,clearProduct μ e]
  have x₀ : v₀ x = send (μ x) := sendSide ..
  have x₁ : v₁ x = send (μ x) := by unfold v₁;rw [sendSide,x₀];rfl
  have x₂ : v₂ x = send (μ x) := by unfold v₂;rw [sendSide,x₁];rfl
  have k₂ : v₂ k = ⟨false,2⟩ := by
    unfold v₂ v₁
    rw [getSide _ r,sendSide,getSide _ r,x₀,new]
    rfl
  have k₃ : v₃ k = ⟨true,2⟩ := by unfold v₃;rw [sendSide,k₂];rfl
  change exchange v₃ k y = _
  funext a
  by_cases u : a = x
  · subst a
    rw [settled,if_pos rfl,untouched _ x xk ne left]
    unfold v₃
    rw [untouched _ x xk ne left,x₂]
  by_cases h : a = y
  · subst a
    rw [settled,if_neg ne.symm,if_pos rfl,getSide _ l,k₃]
    unfold v₃ v₂ v₁ v₀
    rw [getSide _ l,untouched _ y ne.symm ky.symm right,untouched _ y ne.symm ky.symm right,
      getSide _ e]
    change takeIn true (takeIn (v₂ k).sent (takeIn (μ x).sent (μ y))) = _
    rw [k₂]
    rfl
  by_cases w : a = k
  · subst a
    rw [settled,if_neg xk.symm,if_neg ky,if_pos rfl,sendSide,k₃]
    rfl
  unfold v₃ v₂ v₁ v₀
  simp only [settled,exchange,if_neg u,if_neg h,if_neg w,made]
  split_ifs <;> first | rfl | tauto

end Handoff.Shared

end JointDecision.Attempts.Futures
