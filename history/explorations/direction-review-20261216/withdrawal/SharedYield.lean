import NamedRecovery
import Linked

/-!
Two sources, both strictly positive, same support. Before a notice
even the complete numerical response function is independent of the
allocation. After any notice every sign is still independent of it.
-/
namespace SharedYield

open NamedRecovery (Book Notice forget remaining)
open Support (Mask present presentIff)

def pair (s : Mask) {n : Nat} (i : Fin n) : Book Bool :=
  [(false,⟨s,i.val+1,by omega⟩),(true,⟨s,n-i.val,by omega⟩)]

def share {n : Nat} (d : Notice Bool) (i : Fin n) :=
  (if d false then 0 else i.val+1) + (if d true then 0 else n-i.val)

def value (s : Mask) {n : Nat} (i : Fin n) (d : Notice Bool) (x : Mask) :=
  Support.read (remaining d (pair s i)) x

theorem amount (s : Mask) {n : Nat} (i : Fin n) (d : Notice Bool) (x : Mask) :
    value s i d x = if present s x then share d i else 0 := by
  cases a : d false <;> cases b : d true <;> cases h : present s x <;>
    simp [value,remaining,pair,forget,Support.read,Support.part,share,a,b,h]

theorem first (s : Mask) {n : Nat} (i : Fin n) (x : Mask) :
    Support.read (forget (pair s i)) x = if present s x then n+1 else 0 := by
  cases h : present s x <;> simp [forget,pair,Support.read,Support.part,h]
  omega

theorem blind (s whole : Mask) {n : Nat} (i j : Fin n) :
    NamedRecovery.learn whole (pair s i) = NamedRecovery.learn whole (pair s j) := by
  have e : Support.read (forget (pair s i)) = Support.read (forget (pair s j)) :=
    funext fun x => (first s i x).trans (first s j x).symm
  rw [NamedRecovery.learn, NamedRecovery.learn,e]

theorem signs (s : Mask) {n : Nat} (i : Fin n) (d : Notice Bool) (x : Mask) :
    0 < value s i d x ↔ s ⊆ x ∧ (d false = false ∨ d true = false) := by
  rw [amount,← presentIff,share]
  cases d false <;> cases d true <;> cases present s x <;> simp <;> omega

/-- Any allocation is sufficient to implement the same sign table,
including for a new mask and a new request. -/
theorem identical (s : Mask) {n : Nat} (i j : Fin n) (d : Notice Bool) (x : Mask) :
    (0 < value s i d x) ↔ 0 < value s j d x := by rw [signs,signs]

theorem withdrawB (s : Mask) {n : Nat} (i : Fin n) :
    value s i id s = i.val+1 := by
  have on : present s s = true := (presentIff _ _).mpr (fun _ m => m)
  rw [amount,if_pos on,share]
  simp

theorem lessNeeded {y z : Nat} (h : y ≤ z) (xs : List Linked.Bill) :
    Linked.need z 17 xs ≤ Linked.need y 17 xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Linked.need,Linked.need]
    omega

/-- Contract: every successful draw yields the surviving response,
in the same units each time, with the old learned bills held fixed. -/
def lasts (s : Mask) {n : Nat} (i : Fin n) (d : Notice Bool) (x : Mask) :=
  Linked.Lasts 96 (value s i d x)

theorem enough (y : Nat) : Linked.Lasts 96 y ↔ 26 ≤ y := by
  rw [Linked.lastsIff]
  constructor
  · exact And.left
  · intro h
    have at26 := (Linked.at26 96).mpr (Nat.le_refl _)
    exact ⟨h,Nat.le_trans (lessNeeded h _) ((Linked.lastsIff 96 26).mp at26).2⟩

def high (i : Fin 50) := decide (25 ≤ i.val)

theorem pay (s : Mask) (i : Fin 50) (d : Notice Bool) (x : Mask) :
    lasts s i d x ↔ s ⊆ x ∧ (if high i then d false else d true) = false := by
  rw [lasts,enough,amount,← presentIff,share,high]
  cases d false <;> cases d true <;> cases present s x <;>
    by_cases h : 25 ≤ i.val <;> simp [h] <;> omega

theorem twoBooks (s : Mask) :
    let i := (24 : Fin 50)
    let j := (25 : Fin 50)
    NamedRecovery.learn s (pair s i) = NamedRecovery.learn s (pair s j) ∧
    (∀ d x, (0 < value s i d x) ↔ 0 < value s j d x) ∧
    value s i id s = 25 ∧ value s j id s = 26 ∧
    ¬lasts s i id s ∧ lasts s j id s := by
  refine ⟨blind ..,identical _ _ _,withdrawB ..,withdrawB ..,?_,?_⟩
  · rw [lasts,enough,withdrawB]; decide
  · rw [lasts,enough,withdrawB]; decide

/-- The 25-unit case actually stops on the fifteenth bill. -/
theorem fifteenth (s : Mask) :
    let y := value s (24 : Fin 50) id s
    Linked.Run y (Linked.prefix.take 14) 96 20 ∧
    ¬ ∃ z, Linked.Run y (Linked.prefix.take 15) 96 z := by
  dsimp only
  rw [withdrawB]
  change Linked.Run 25 _ _ _ ∧ ¬ ∃ z, Linked.Run 25 _ _ z
  have paid := (Linked.needIff 25 20 (Linked.prefix.take 14) 96).mpr (by decide)
  obtain ⟨z,h,lo⟩ := paid
  have hi : ¬ 21 ≤ z := fun large =>
    (by decide : ¬Linked.need 25 21 (Linked.prefix.take 14) ≤ 96)
      ((Linked.needIff 25 21 (Linked.prefix.take 14) 96).mp ⟨z,h,large⟩)
  have eq : z = 20 := by omega
  subst z
  refine ⟨h,?_⟩
  rintro ⟨k,run⟩
  exact (by decide : ¬Linked.need 25 0 (Linked.prefix.take 15) ≤ 96)
    ((Linked.needIff 25 0 (Linked.prefix.take 15) 96).mp ⟨k,run,Nat.zero_le _⟩)

#print axioms fifteenth
#print axioms amount
#print axioms first
#print axioms blind
#print axioms signs
#print axioms identical
#print axioms withdrawB
#print axioms lessNeeded
#print axioms enough
#print axioms pay
#print axioms twoBooks

end SharedYield
