import Catalysis

/-! A fixed table with one truth value per group element exactly
reproduces every finite history, including attempts that do nothing. -/
namespace Composite
variable {G : Type*} [Group G] [DecidableEq G]

def table (s : State G) : G → Prop := fun z => z ∈ s

def allowed (p : G → Prop) (x y : G) : Prop := p x ∧ p y ∧ x*y ≠ y*x

open scoped Classical in
noncomputable def change (p : G → Prop) (x y : G) : G → Prop :=
  fun z => if allowed p x y ∧ z = x*y then ¬p z else p z

noncomputable def execute (p : G → Prop) : Script G → G → Prop
  | [] => p
  | (x,y) :: L => execute (change p x y) L

omit [DecidableEq G] in
theorem same_permission (s : State G) (x y : G) :
    allowed (table s) x y ↔ enabled s x y := Iff.rfl

theorem same_step (s : State G) (x y : G) :
    table (step s x y) = change (table s) x y := by
  funext z
  unfold change
  by_cases e : enabled s x y
  · rw [step,if_pos e]
    have a : allowed (table s) x y := e
    by_cases h : z = x*y
    · subst z; rw [if_pos ⟨a,rfl⟩]; exact propext (target _ _)
    · rw [if_neg (fun q => h q.2)]; exact propext (other _ h)
  · rw [step,if_neg e,if_neg (fun q => e q.1)]

theorem same_history (s : State G) (L : Script G) :
    table (run s L) = execute (table s) L := by
  induction L generalizing s with
  | nil => rfl
  | cons pair L ih =>
    obtain ⟨x,y⟩ := pair
    rw [run,execute,ih,same_step]

theorem same_future (s : State G) (L : Script G) (x y : G) :
    allowed (execute (table s) L) x y ↔ enabled (run s L) x y := by
  rw [← same_history]; exact same_permission _ _ _

end Composite
