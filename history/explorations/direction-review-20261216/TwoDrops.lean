import Dao.Core.LocalRegeneration

/-!
# All integer separations of two deposited lights

Two possible placements seed a persistent oscillation. At every
other separation the whole line is empty after at most two ticks.
The sites may coincide and no finite spatial box is assumed.
-/

namespace TwoDrops

open Dao.Core.LocalRegeneration

def pair (x y : Int) : State := fun i => decide (i = x ∨ i = y)
def close (x i : Int) := i-2 ≤ x ∧ x ≤ i+2 ∧ x ≠ i
def lives (x y : Int) := x-y = 1 ∨ y-x = 1 ∨ x-y = 3 ∨ y-x = 3
def dark : State := fun _ => false

private theorem twoVotes (a b c d : Bool) : fire a b c d = true ↔
    (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨ (a = true ∧ d = true) ∨
    (b = true ∧ c = true) ∨ (b = true ∧ d = true) ∨ (c = true ∧ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem lit (x y i : Int) :
    step (pair x y) i = true ↔ x ≠ y ∧ close x i ∧ close y i := by
  unfold step
  rw [twoVotes]
  simp only [pair,decide_eq_true_eq]
  unfold close
  omega

private theorem eqAt {x y : Bool} (e : x = true ↔ y = true) : x = y := by
  revert e
  cases x <;> cases y <;> decide

theorem adjacent (x : Int) : Same (step (pair x (x+1))) (pair (x-1) (x+2)) := by
  intro i
  apply eqAt
  rw [lit]
  simp only [pair,decide_eq_true_eq]
  unfold close
  omega

theorem separate (x : Int) : Same (step (pair (x-1) (x+2))) (pair x (x+1)) := by
  intro i
  apply eqAt
  rw [lit]
  simp only [pair,decide_eq_true_eq]
  unfold close
  omega

theorem swap (x y : Int) : Same (pair x y) (pair y x) := by
  intro i
  apply eqAt
  simp only [pair,decide_eq_true_eq]
  exact or_comm

private theorem persists {x y : Int} (good : lives x y) :
    Same (step (step (pair x y))) (pair x y) := by
  have near (a : Int) : Same (step (step (pair a (a+1)))) (pair a (a+1)) :=
    (adjacent a).step.trans (separate a)
  have far (a : Int) : Same (step (step (pair a (a+3)))) (pair a (a+3)) := by
    have e := (separate (a+1)).step.trans (adjacent (a+1))
    rwa [show a+1-1=a by omega,show a+1+2=a+3 by omega] at e
  rcases good with e|e|e|e
  · rw [show x=y+1 by omega]
    exact (swap _ _).step.step.trans ((near y).trans (swap _ _))
  · rw [show y=x+1 by omega]
    exact near x
  · rw [show x=y+3 by omega]
    exact (swap _ _).step.step.trans ((far y).trans (swap _ _))
  · rw [show y=x+3 by omega]
    exact far x

theorem singleDies {s : State}
    (one : ∀ i j, s i = true → s j = true → i = j) : Same (step s) dark := by
  intro i
  cases e : step s i
  · rfl
  · unfold step at e
    rw [twoVotes] at e
    rcases e with a|a|a|a|a|a <;> have := one _ _ a.1 a.2 <;> omega

theorem dies {x y : Int} (bad : ¬ lives x y) :
    Same (step (step (pair x y))) dark := by
  apply singleDies
  intro i j a b
  rw [lit] at a b
  unfold lives at bad
  unfold close at a b
  omega

theorem afterTwo (x y : Int) (n : Nat) :
    Same (evolve (pair x y) (n+4)) (evolve (pair x y) (n+2)) := by
  induction n with
  | zero =>
    by_cases e : lives x y
    · exact (persists e).step.step
    · have z := dies e
      exact z.step.step.trans z.symm
  | succ n ih => exact ih.step

theorem evenRead (x y i : Int) :
    evolve (pair x y) 2 i = true ↔ lives x y ∧ (i = x ∨ i = y) := by
  by_cases e : lives x y
  · change step (step (pair x y)) i = true ↔ _
    rw [persists e i]
    simp only [pair,decide_eq_true_eq]
    exact ⟨fun k => ⟨e,k⟩,And.right⟩
  · change step (step (pair x y)) i = true ↔ _
    rw [dies e i]
    exact ⟨fun h => False.elim (Bool.noConfusion h),fun h => False.elim (e h.1)⟩

theorem oddRead (x y i : Int) :
    evolve (pair x y) 3 i = true ↔ lives x y ∧ close x i ∧ close y i := by
  change step (step (step (pair x y))) i = true ↔ _
  by_cases e : lives x y
  · rw [(persists e).step i,lit]
    have different : x ≠ y := by unfold lives at e; omega
    exact ⟨fun h => ⟨e,h.2⟩,fun h => ⟨different,h.2⟩⟩
  · rw [(dies e).step i]
    exact ⟨fun h => False.elim (Bool.noConfusion h),fun h => False.elim (e h.1)⟩

#print axioms lit
#print axioms adjacent
#print axioms separate
#print axioms singleDies
#print axioms dies
#print axioms afterTwo
#print axioms evenRead
#print axioms oddRead

end TwoDrops
