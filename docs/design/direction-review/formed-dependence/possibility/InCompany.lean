import AfterTheProduct

/-! Which operations already in the surroundings make the new arrival
useful? No involution assumption on either source or on the product. -/
namespace Composite.Possibility
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {a z : G} {s : State G}

/-- If a could not leave before and interacts with z, there are exactly
two possible old partners for z to make a replaceable. -/
theorem with_partner (m : a ∈ s) (before : ¬CanLeave s a) (h : z*a ≠ a*z) :
    CanLeave (insert z s) a ↔ z⁻¹*a ∈ s ∨ a*z⁻¹ ∈ s := by
  rw [leave_by_product (mem_insert_of_mem m)]
  constructor
  · rintro ⟨x,y,⟨u,v,e⟩,p⟩
    rcases mem_insert.mp u with rfl|l <;> rcases mem_insert.mp v with rfl|r
    · exact absurd rfl e
    · exact .inl (by rw [← p,inv_mul_cancel_left]; exact r)
    · exact .inr (by rw [← p,mul_inv_cancel_right]; exact l)
    · exact (before ((leave_by_product m).mpr ⟨x,y,⟨l,r,e⟩,p⟩)).elim
  · rintro (l|r)
    · have p : z*(z⁻¹*a) = a := mul_inv_cancel_left _ _
      refine ⟨z,z⁻¹*a,⟨mem_insert_self ..,mem_insert_of_mem l,?_⟩,p⟩
      intro f
      apply h
      calc
        z*a = z*(z⁻¹*a*z) := by rw [← f,p]
        _ = a*z := by rw [← mul_assoc,p]
    · have p : a*z⁻¹*z = a := inv_mul_cancel_right _ _
      refine ⟨a*z⁻¹,z,⟨mem_insert_of_mem r,mem_insert_self ..,?_⟩,p⟩
      intro f
      apply h
      calc
        z*a = z*(a*z⁻¹*z) := by rw [p]
        _ = a*z := by rw [← mul_assoc,← f,p]

/-- With both sources initially irreplaceable in one step, which
surroundings make an actual birth confer this option on either side? -/
theorem encounter {x y : G} (e : enabled s x y) (birth : x*y ∉ s)
    (l : ¬CanLeave s x) (r : ¬CanLeave s y) :
    (CanLeave (step s x y) x ↔ y⁻¹ ∈ s ∨ x*y⁻¹*x⁻¹ ∈ s) ∧
    (CanLeave (step s x y) y ↔ y⁻¹*x⁻¹*y ∈ s ∨ x⁻¹ ∈ s) := by
  obtain ⟨u,v⟩ := new_partners e.2.2
  rw [step,if_pos e,flip,if_neg birth,with_partner e.1 l (Ne.symm u),
    with_partner e.2.1 r v,mul_inv_rev,inv_mul_cancel_right,
    ← mul_assoc x,mul_inv_cancel_left]
  exact ⟨Iff.rfl,Iff.rfl⟩

namespace Four

/-- If C is still there it can supply both products even without K. -/
theorem with_C : CanLeave (insert C later) T ∧ CanLeave (insert C later) U := by
  exact ⟨leave_iff.mpr (from_product (x := C) (y := U) (by decide) (by decide) (by decide)),
    leave_iff.mpr (from_product (x := C) (y := T) (by decide) (by decide) (by decide))⟩

theorem with_W : ¬CanLeave (insert W later) T ∧ ¬CanLeave (insert W later) U := by
  constructor <;> intro d <;> obtain ⟨x,y,e,p⟩ := (leave_by_product d.1).mp d
  · have h : ∀ f ∈ insert W later, ∀ g ∈ insert W later, enabled (insert W later) f g →
        f*g ≠ T := by decide
    exact h x e.1 y e.2.1 e p
  · have h : ∀ f ∈ insert W later, ∀ g ∈ insert W later, enabled (insert W later) f g →
        f*g ≠ U := by decide
    exact h x e.1 y e.2.1 e p

private theorem smaller {s t : State G} {a : G} (m : a ∈ s) (sub : t ⊆ s)
    (b : ¬CanLeave s a) : ¬CanLeave t a := by
  intro k
  obtain ⟨x,y,e,p⟩ := (leave_by_product k.1).mp k
  exact b ((leave_by_product m).mpr ⟨x,y,⟨sub e.1,sub e.2.1,e.2.2⟩,p⟩)

/-- Both comparisons can occur by the internal law alone. -/
theorem alternatives :
    step later U T = insert K later ∧
    enabled (insert K later) T V ∧ step (insert K later) T V = insert K (later.erase J) ∧
    enabled (insert K later) T U ∧ step (insert K later) T U = insert K (later.erase V) := by
  decide

/-- Removing just J or just V, with K present, breaks a different option. -/
theorem dependence :
    (¬CanLeave (insert K (later.erase J)) T ∧ CanLeave (insert K (later.erase J)) U) ∧
    (CanLeave (insert K (later.erase V)) T ∧ ¬CanLeave (insert K (later.erase V)) U) := by
  have t (x : G) := smaller (by decide : T ∈ later) (erase_subset x later) renewed.1
  have u (x : G) := smaller (by decide : U ∈ later) (erase_subset x later) renewed.2.1
  rw [with_partner (by decide) (t J) (by decide : K*T ≠ T*K),
    with_partner (by decide) (u J) (by decide : K*U ≠ U*K),
    with_partner (by decide) (t V) (by decide : K*T ≠ T*K),
    with_partner (by decide) (u V) (by decide : K*U ≠ U*K)]
  decide

end Four
end Composite.Possibility
