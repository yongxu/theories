import Contact
import Mathlib.Data.Finset.Card

/-! A finite repertoire of active operations. No labels for slots, clock,
graph, readout function or addresses occur in the one-step law. -/
namespace Composite
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

abbrev State (G : Type*) := Finset G
abbrev Call (G : Type*) := G × G
abbrev Script (G : Type*) := List (Call G)

def enabled (s : State G) (x y : G) := x ∈ s ∧ y ∈ s ∧ x*y ≠ y*x

instance (s : State G) (x y : G) : Decidable (enabled s x y) := by
  unfold enabled; infer_instance

omit [DecidableEq G] in
theorem prior (s : State G) (x y : G) : enabled s x y ↔
    x ∈ s ∧ y ∈ s ∧ Contact.carry x y ≠ y := by
  simp only [enabled,ne_eq,Contact.fixed]
  rfl

def flip (z : G) (s : State G) := if z ∈ s then s.erase z else insert z s
def step (s : State G) (x y : G) := if enabled s x y then flip (x*y) s else s

variable {s t : State G} {x y z : G}

section
omit [Group G]
@[simp] theorem target (s : State G) (z : G) : z ∈ flip z s ↔ z ∉ s := by
  unfold flip; split <;> simp_all

theorem other (s : State G) (h : x ≠ z) : x ∈ flip z s ↔ x ∈ s := by
  unfold flip; split <;> simp [h]

@[simp] theorem twice (z : G) (s : State G) : flip z (flip z s) = s := by
  ext x
  by_cases e : x = z
  · subst x; simp
  · rw [other _ e,other _ e]

theorem interchange (x y : G) (s : State G) : flip x (flip y s) = flip y (flip x s) := by
  ext z
  by_cases e : z = x <;> by_cases h : z = y <;>
    simp_all [other]
end

/-- The substantive assumptions are retention, a change, and that the
only candidate is the actual composition. They force the update uniquely. -/
theorem forced (h : enabled s x y) :
    t = step s x y ↔ t ≠ s ∧ ∀ z, z ≠ x*y → (z ∈ t ↔ z ∈ s) := by
  rw [step,if_pos h]
  constructor
  · rintro rfl
    exact ⟨fun e => by have p := target s (x*y); rw [e] at p; tauto,fun _ ne => other s ne⟩
  · rintro ⟨ne,rest⟩
    have diff : ¬(x*y ∈ t ↔ x*y ∈ s) := by
      intro a
      apply ne
      ext z
      by_cases eq : z = x*y
      · exact eq.symm ▸ a
      · exact rest z eq
    ext z
    by_cases eq : z = x*y
    · subst z; rw [target]; tauto
    · rw [other _ eq]; exact rest z eq

omit [DecidableEq G] in
theorem new_partners (nc : x*y ≠ y*x) :
    x*(x*y) ≠ (x*y)*x ∧ (x*y)*y ≠ y*(x*y) := by
  constructor
  · rw [mul_assoc x y x]
    exact fun e => nc (mul_left_cancel e)
  · rw [← mul_assoc y x y]
    exact fun e => nc (mul_right_cancel e)

omit [DecidableEq G] in
theorem different (nc : x*y ≠ y*x) : x ≠ x*y ∧ y ≠ x*y := by
  have p := new_partners nc
  exact ⟨fun e => p.1 (by rw [← e]),fun e => p.2 (by rw [← e])⟩

theorem stay (h : enabled s x y) : enabled (step s x y) x y := by
  obtain ⟨a,b⟩ := different h.2.2
  rw [step,if_pos h,enabled,other _ a,other _ b]
  exact h

@[simp] theorem undo (s : State G) (x y : G) : step (step s x y) x y = s := by
  by_cases h : enabled s x y
  · rw [step,if_pos (stay h),step,if_pos h,twice]
  · simp [step,h]

theorem starts (h : enabled s x y) (absent : x*y ∉ s) :
    ¬enabled s x (x*y) ∧ enabled (step s x y) x (x*y) ∧ enabled (step s x y) (x*y) y := by
  have a := stay h
  have b : x*y ∈ step s x y := by rw [step,if_pos h,target]; exact absent
  have c := new_partners h.2.2
  exact ⟨fun e => absent e.2.1,⟨a.1,b,c.1⟩,b,a.2.1,c.2⟩

def run (s : State G) : Script G → State G
  | [] => s
  | (x,y) :: L => run (step s x y) L

def Live (s : State G) : Script G → Prop
  | [] => True
  | (x,y) :: L => enabled s x y ∧ Live (step s x y) L

@[simp] theorem append (s : State G) (l r : Script G) :
    run s (l ++ r) = run (run s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => rcases p with ⟨a,b⟩; exact ih _

theorem live_append (s : State G) (l r : Script G) :
    Live s (l ++ r) ↔ Live s l ∧ Live (run s l) r := by
  induction l generalizing s with
  | nil => simp [Live,run]
  | cons p l ih =>
    rcases p with ⟨a,b⟩; simp only [List.cons_append,Live,run,ih,and_assoc]

@[simp] theorem rewind (s : State G) (l : Script G) : run (run s l) l.reverse = s := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp only [List.reverse_cons,append,run,ih,undo]

theorem live_reverse {L : Script G} (p : Live s L) : Live (run s L) L.reverse := by
  induction L generalizing s with
  | nil => trivial
  | cons q L ih =>
    rcases q with ⟨a,b⟩
    rw [List.reverse_cons,live_append,run,rewind]
    exact ⟨ih p.2,stay p.1,trivial⟩

end Composite
