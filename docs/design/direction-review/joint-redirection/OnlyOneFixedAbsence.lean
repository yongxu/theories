import AChoiceOfWhomToExpose
import TheOneWhoCanAskTwice
import FiveAttempts

/-! Allow the effect of a duplicate also to depend on how many things are there. Two admissible laws then prevent concentrating all risk on any one fixed item. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

def byCount (R : Rule M) :=
  ∀ (s t : State M), s.card = t.card → ∀ (r x y : M), R s (x,y) = R t (r*x*r⁻¹,r*y*r⁻¹)

def admitted (R : Rule M) :=
  byCount R ∧ ∀ l, film R source (history l) = film old source (history l)

def doubleSwap (x : M) : Bool := decide (x*x = 1 ∧ ¬∃ i, x i = i)

theorem possibleImages (i j l m : Fin 4)
    (n₀ : i ≠ 0) (n₁ : j ≠ 1) (n₂ : l ≠ 2) (n₃ : m ≠ 3)
    (p : i = 1 → j = 0) (q : i = 2 → l = 0) (r : i = 3 → m = 0)
    (s : j = 0 → i = 1) (t : j = 2 → l = 1) (a : j = 3 → m = 1)
    (b : l = 0 → i = 2) (c : l = 1 → j = 2) (d : l = 3 → m = 2) :
    (i = 1 ∧ j = 0 ∧ l = 3 ∧ m = 2) ∨
    (i = 2 ∧ j = 3 ∧ l = 0 ∧ m = 1) ∨
    (i = 3 ∧ j = 2 ∧ l = 1 ∧ m = 0) := by omega

theorem onlyThree {x : M} (hx : doubleSwap x) : x = u ∨ x = v ∨ x = w := by
  simp only [doubleSwap,decide_eq_true_eq] at hx
  have no (i) : x i ≠ i := fun e => hx.2 ⟨i,e⟩
  have inv (i j) (h : x i = j) : x j = i := by
    rw [← h]
    change (x*x) i = i
    rw [hx.1]
    rfl
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain h|h|h := possibleImages _ _ _ _ (no 0) (no 1) (no 2) (no 3)
    (inv _ _) (inv _ _) (inv _ _) (inv _ _) (inv _ _) (inv _ _) (inv _ _) (inv _ _) (inv _ _)
  · left
    apply Equiv.ext
    intro i
    rcases cases4 i with rfl|rfl|rfl|rfl <;> simp only [h.1,h.2.1,h.2.2.1,h.2.2.2] <;> decide
  · right; left
    apply Equiv.ext
    intro i
    rcases cases4 i with rfl|rfl|rfl|rfl <;> simp only [h.1,h.2.1,h.2.2.1,h.2.2.2] <;> decide
  right; right
  apply Equiv.ext
  intro i
  rcases cases4 i with rfl|rfl|rfl|rfl <;> simp only [h.1,h.2.1,h.2.2.1,h.2.2.2] <;> decide

theorem interchangeable : abelian doubleSwap := by
  intro x y hx hy
  rcases onlyThree hx with rfl|rfl|rfl <;> rcases onlyThree hy with rfl|rfl|rfl <;> decide

def alternative : Rule M := selective bothPresent.card doubleSwap

theorem alsoPossible : admitted alternative := by
  constructor
  · intro s t size r x y
    have eq : r*x*r⁻¹*(r*y*r⁻¹) = r*(x*y)*r⁻¹ := by simp [mul_assoc]
    simp only [alternative,selective,size,eq,doubleSwap,square,fixes]
  intro l
  cases l <;> decide

theorem unchangedPossible : admitted old := ⟨fun _ _ _ _ _ _ => rfl,oldOK.2⟩

def keeping (P : State M) (n : ℕ) (p : Plan M) (judge : List Bool → Bool) :=
  ∀ R, admitted R →
    held R P bothPresent n p ∧
    (judge (reads R bothPresent n p) = true ↔ v ∈ applyRule R bothPresent (a,h))

theorem risk {P : State M} {n : ℕ} {p : Plan M} {judge : List Bool → Bool}
    (success : keeping P n p judge) :
    P.card + 2 ≤ bothPresent.card ∧ 3 ≤ n := by
  obtain ⟨⟨oa,ob⟩,l⟩ := success old unchangedPossible
  obtain ⟨⟨ha,hb⟩,r⟩ := success alternative alsoPossible
  have diff : reads old bothPresent n p ≠ reads alternative bothPresent n p := by
    intro e
    rw [e,theNextChoice] at l
    rw [theNextChoice] at r
    have impossible : old bothPresent (a,h) = true := l.mp (r.mpr (by decide))
    contradiction
  constructor
  · by_contra short
    have room : bothPresent.card ≤ P.card+1 := by omega
    exact diff (paired interchangeable room (.inl rfl) oa ha (le_of_eq (congrArg Finset.card hb)))
  by_contra small
  exact diff (lastTwo (by omega) (ob.trans hb.symm))

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
