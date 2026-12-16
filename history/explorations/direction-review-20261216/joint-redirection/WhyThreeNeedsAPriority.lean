import EvenOnBothSides

/-! A successful program with at most three slots must receive competing offers on the law that keeps both products. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

namespace Necessity

inductive Alone : Trio → Trio → Prop where
  | same (x y : Tag) : Alone ⟨x,some y,some fresh⟩ ⟨x,some y,some fresh⟩
  | away (x y : Tag) : Alone ⟨x,some y,none⟩ ⟨x,some y,some fresh⟩

variable {l r : Trio}

theorem stillAlone (h : Alone l r) (s : Slot) (no : choose s r ≠ .other) :
    Alone (act toggleU l (choose s l)) (act hold r (choose s r)) := by
  rw [select] at no
  rw [select,select]
  cases h with
  | same x y =>
    split
    · exact .away ..
    split
    · simp_all
    exact .same ..
  | away x y =>
    change Alone
      (act _ _ (if s.first ⟨x,some y,some fresh⟩ then .first
        else if s.offerU x || false then .other else .idle))
      (act _ _ (if s.first ⟨x,some y,some fresh⟩ then .first else _))
    split
    · exact .same ..
    split
    · simp_all [Slot.other]
    split
    · simp_all
    exact .away ..

theorem noU (h : Alone l r) (p : List Slot)
    (n : number .other r p = 0)
    (back : (finalView toggleU l (withFirst p)).far.isSome) :
    finalView toggleU l (withFirst p) = finalView hold r (withFirst p) := by
  induction p generalizing l r with
  | nil =>
    change l.far.isSome = true at back
    cases h with
    | same => rfl
    | away => contradiction
  | cons s p ih =>
    rw [number] at n
    have k : choose s r ≠ .other := by intro e;rw [e] at n;simp at n
    simp only [Nat.add_eq_zero_iff] at n
    exact ih (stillAlone h s k) n.1 back

theorem noD (r : Trio) (p : List Slot) (n : number .first r p = 0) :
    finalView toggleU r (withFirst p) = finalView hold r (withFirst p) := by
  induction p generalizing r with
  | nil => rfl
  | cons s p ih =>
    rw [number] at n
    have k : choose s r ≠ .first := by intro e;rw [e] at n;simp at n
    have eq : act toggleU r (choose s r) = act hold r (choose s r) := by
      cases t : choose s r <;> first | rfl | exact False.elim (k t)
    change finalView toggleU (act toggleU r (choose s r)) (withFirst p) =
      finalView hold (act hold r (choose s r)) (withFirst p)
    rw [eq]
    exact ih _ (by omega)

theorem twiceEach (p : List Slot) (ok : separate start p)
    (uIn : (finalView toggleU start (withFirst p)).far.isSome)
    (dIn : (finalView toggleD start (withOther p)).near.isSome)
    (different : finalView toggleU start (withFirst p) ≠ finalView hold start (withFirst p)) :
    2 ≤ number .first start p ∧ 2 ≤ number .other start p ∧ 4 ≤ p.length := by
  have dPos : number .first start p ≠ 0 := fun k => different (noD start p k)
  have uPos : number .other start p ≠ 0 := fun k => different (noU (.same ..) p k uIn)
  have dEven : number .first start p % 2 = 0 := fromD (r := start) (.same ..) p uIn
  have uEven : number .other start p % 2 = 0 := fromU (.same ..) p ok dIn
  have := atMost start p
  omega

end Necessity

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
