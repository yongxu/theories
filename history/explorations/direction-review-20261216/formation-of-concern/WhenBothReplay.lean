import ReversibleBelow

/-! A local criterion for the entire four-state comparison, including
overlaps between *different* producing pairs. -/
set_option autoImplicit false
namespace Concern.Arrangements.Below
open Composite Finset
variable {G : Type*} [Group G] [DecidableEq G]

omit [Group G] in
theorem matchAt (l k : Bool) (z : G) (s : Board G) :
    visible (move l k z s) = Composite.flip z (visible s) ↔
    (z ∈ visible (move l k z s) ↔ z ∉ visible s) := by
  constructor
  · intro eq
    rw [eq,target]
  · intro m
    ext i
    by_cases e : i = z
    · subst i
      rw [target]
      exact m
    · rw [other _ e,otherRead _ _ _ _ i e]

/-- If the material is already present, the old item and its new
producer both have to use the ordinary bit to clear it under both laws. -/
def compatible (mask : Call G → Bool) (s : Board G) (p : Call G) :=
  repeats (visible s) p → p.1*p.2 ∉ s.1 ∧ mask p = false

theorem one (mask : Call G → Bool) (s : Board G) (p : Call G) :
    (visible (effect mask false p s) = applyRule old (visible s) p ∧
     visible (effect mask true p s) = applyRule old (visible s) p) ↔
    compatible mask s p := by
  by_cases h : enabled (visible s) p.1 p.2
  · simp only [effect,applyRule,old,step,h,if_true, Bool.false_eq_true,and_false,
      if_false,matchAt,compatible,repeats,true_and]
    cases k : mask p <;> by_cases a : p.1*p.2 ∈ s.1 <;> by_cases b : p.1*p.2 ∈ s.2 <;>
      simp [move,visible,a,b]
  · simp [effect,applyRule,step,h,compatible,repeats]

theorem sameMove (mask : Call G → Bool) (s : Board G) (p : Call G)
    (ok : compatible mask s p) : effect mask false p s = effect mask true p s := by
  by_cases h : enabled (visible s) p.1 p.2
  · by_cases a : p.1*p.2 ∈ s.1
    · exact ((ok ⟨h,mem_union_left _ a⟩).1 a).elim
    · simp [effect,move,h,a]
  · simp [effect,h]

def check (mask : Call G → Bool) (s : Board G) : Script G → Prop
  | [] => True
  | p::ps => compatible mask s p ∧ check mask (effect mask false p s) ps

theorem replay_iff (mask : Call G → Bool) (s : Board G) (l : Script G) :
    ((scenes mask false s l).map visible = film old (visible s) l ∧
     (scenes mask true s l).map visible = film old (visible s) l) ↔ check mask s l := by
  induction l generalizing s with
  | nil => simp [film,scenes,check]
  | cons p ps ih =>
    simp only [scenes,film,check,List.map_cons,List.cons.injEq]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      have ok := (one _ _ _).mp ⟨a,c⟩
      rw [← sameMove mask s p ok] at d
      rw [← a] at b d
      exact ⟨ok,(ih _).mp ⟨b,d⟩⟩
    · rintro ⟨ok,tail⟩
      obtain ⟨a,c⟩ := (one _ _ _).mpr ok
      obtain ⟨b,d⟩ := (ih _).mpr tail
      rw [a] at b d
      rw [sameMove _ _ _ ok] at d
      exact ⟨⟨a,b⟩,⟨c,d⟩⟩

theorem sameHidden (mask : Call G → Bool) (s : Board G) (l : Script G)
    (ok : check mask s l) : scenes mask false s l = scenes mask true s l := by
  induction l generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [check] at ok
    rw [scenes,scenes,← sameMove _ _ _ ok.1,ih _ ok.2]

end Concern.Arrangements.Below
