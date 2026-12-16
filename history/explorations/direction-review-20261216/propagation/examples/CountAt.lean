import ReturnTrigger
import TurnRule

/-! One observer's record. At the j-th neutral
return, read the number of completed charged returns.
The launch itself never counts as a return. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting

variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X} {x y z : X} {i j k n : ℕ}

def CountAt (R : X → X → Prop) (Q P B : Set X) (x : X) (j n : ℕ) :=
  ∃ v, EarliestAt R Q (List.replicate j B) x v ∧
    Route R Q (List.replicate n P) x v ∧ ¬Route R Q (List.replicate (n+1) P) x v

def Record (R : X → X → Prop) (Q P B : Set X) (x : X) (j p q r : ℕ) :=
  CountAt R Q P B x j p ∧ CountAt R Q P B x (2*j) (p+q) ∧
    CountAt R Q P B x (3*j) (p+q+r)

theorem rep_le {X : Type*} {i j : ℕ} (a : X) (l : i ≤ j) :
    (List.replicate i a).Sublist (List.replicate j a) := by
  induction j, l using Nat.le_induction with
  | base => exact List.Sublist.refl _
  | succ j _ ih =>
    rw [List.replicate_succ]
    exact ih.cons a

variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

theorem CountAt.maximal (a : CountAt R Q P B x j n)
    (b : CountAt R Q P B x j k) : k ≤ n := by
  obtain ⟨_,i,_,g⟩ := a
  obtain ⟨_,l,h,_⟩ := b
  by_contra! t
  exact g (deadline (R := R) chain (forget (R := R) chain (rep_le P t) h)
    (l.2.2 _ i.1 i.2.1))

theorem CountAt.only (a : CountAt R Q P B x j n)
    (b : CountAt R Q P B x j k) : n = k :=
  le_antisymm (b.maximal (R := R) chain a) (a.maximal (R := R) chain b)

theorem Record.only {p q r a b c : ℕ} (u : Record R Q P B x j p q r)
    (v : Record R Q P B x j a b c) : p = a ∧ q = b ∧ r = c := by
  have z := u.1.only (R := R) chain v.1
  have w := u.2.1.only (R := R) chain v.2.1
  have y := u.2.2.only (R := R) chain v.2.2
  omega

end Counting
end
end Radar.Radiation.Signal
