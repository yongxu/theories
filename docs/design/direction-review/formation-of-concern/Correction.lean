import Intervention

set_option autoImplicit false

namespace Concern.Reaction
universe u v
variable {A : Type u} {B : Type v} {i j : Nat} {h t k : Trace A B}

theorem Within.append (p : Within i h t) (q : Within j t k) :
    Within (j+i) h k := by
  induction p with
  | @stay n s =>
    have pad : ∀ {x y r}, Within r (A := A) (B := B) x y → Within (r+n) x y := by
      intro x y r path
      induction path with
      | stay => exact .stay
      | more e _ ih => rw [Nat.succ_add]; exact .more e ih
    exact pad q
  | more e _ ih => exact .more e (ih q)

theorem Within.undo (p : Within i h t) : Within i t h := by
  induction p with
  | stay => exact .stay
  | more e _ ih =>
    have rev : ∀ {x y : Trace A B}, Exchange x y → Exchange y x := by
      rintro x y ⟨first,last⟩
      exact .step last first
    rw [Nat.add_comm]
    exact ih.append (.more (rev e) (.stay (n := 0)))

variable (a c : A) (b d : B) [DecidableEq A] [DecidableEq B] (ac : a ≠ c) (bd : b ≠ d)
include ac bd

/-- Losing all weight of the matched difference. At zero the pre-existing
    activity determines the outcome on both routings. -/
theorem neutral_cost (n k : Nat) :
    (∃ t, Within k (opposed a c b d n) t ∧ diff (evoke a b d t) = 0) ↔ n ≤ k := by
  obtain ⟨start,_,neg⟩ := stocks a c b d ac bd n
  constructor
  · rintro ⟨t,path,eq⟩
    have bound := budget a b d path
    rw [neg] at bound
    have low : diff (Pulses.mk 1 (2*n+1)) = -(2 * (n : Int)) := by
      simp only [diff]; omega
    omega
  · intro le
    have path := (fork a c b d n).2.undo
    have padded := path.append (.stay (n := k-n))
    rw [Nat.sub_add_cancel le] at padded
    refine ⟨_,padded,?_⟩
    rw [start]
    simp [diff]

end Concern.Reaction
