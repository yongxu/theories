import AnUnplannedLoss

/-! Finiteness is local: no bound on the group is required.
If every immediate question endangers P, multiplying by z sends
the old partners injectively back among themselves. Every partner
then belongs to P, and each can be the one temporarily removed. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P : State G} {x y z : G}

def actsWith (s : State G) (z : G) := s.filter (fun x => x*z ≠ z*x)

omit [DecidableEq G] in
theorem stillActive (h : x*z ≠ z*x) :
    (x*z)*z ≠ z*(x*z) ∧ (z*x)*z ≠ z*(z*x) := by
  constructor
  · intro e
    rw [← mul_assoc z x z] at e
    exact h (mul_right_cancel e)
  intro e
  rw [mul_assoc z x z] at e
  exact h (mul_left_cancel e)

omit [DecidableEq G] in
theorem parentsAct (h : x*y ≠ y*x) :
    x*(x*y) ≠ (x*y)*x ∧ y*(x*y) ≠ (x*y)*y := by
  constructor
  · intro e
    rw [mul_assoc x y x] at e
    exact h (mul_left_cancel e)
  intro e
  rw [← mul_assoc y x y] at e
  exact h (mul_right_cancel e).symm

theorem atRisk (sub : P ⊆ s) (block : blockedBy P s z) :
    (actsWith s z).image (fun x => x*z) = actsWith s z := by
  have map : Function.Injective (fun x : G => x*z) := fun _ _ e => mul_right_cancel e
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ map])
  intro w m
  obtain ⟨x,mx,rfl⟩ := mem_image.mp m
  obtain ⟨h,diff⟩ := mem_filter.mp mx
  exact mem_filter.mpr ⟨sub (block x h diff).1,(stillActive diff).1⟩

theorem exactlyThese (sub : P ⊆ s) :
    blockedBy P s z ↔ blockedBy s s z ∧ actsWith s z ⊆ P := by
  constructor
  · intro all
    refine ⟨fun x h d => ⟨sub (all x h d).1,sub (all x h d).2⟩,?_⟩
    rw [← atRisk sub all]
    intro y m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    obtain ⟨here,diff⟩ := mem_filter.mp h
    exact (all x here diff).1
  rintro ⟨inside,all⟩ x h d
  exact ⟨all (mem_filter.mpr ⟨(inside x h d).1,(stillActive d).1⟩),
    all (mem_filter.mpr ⟨(inside x h d).2,(stillActive d).2⟩)⟩

/-- A contact newly made possible outside the old partners
is by itself sufficient to make a safe question available. -/
theorem opening (sub : P ⊆ s) (more : s ⊆ t) (here : x ∈ t)
    (outside : x ∉ s) (act : x*z ≠ z*x) : ¬blockedBy P t z := by
  intro bad
  exact outside (sub (((exactlyThese (sub.trans more)).mp bad).2
    (mem_filter.mpr ⟨here,act⟩)))

/-- A newly possible z which was not an immediate product
needs at least one partner not in the original material. -/
theorem opensBeforeProduct (sub : P ⊆ s) (more : s ⊆ t)
    (notYet : ¬canMake s z) (now : canMake t z) : ¬blockedBy P t z := by
  obtain ⟨x,hx,y,hy,on,rfl⟩ := now
  by_cases l : x ∈ s
  · exact opening sub more hy (fun r => notYet ⟨x,l,y,r,on,rfl⟩) (parentsAct on).2
  exact opening sub more hx l (parentsAct on).1

end JointDecision.Attempts.Futures
