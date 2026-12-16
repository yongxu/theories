import SixPossibleOrders

/-! On the new product, receiving leaves the outgoing bit unchanged, and sending leaves the incoming count unchanged. When the operands stay available the two contacts commute on the entire field. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared
variable {k : G}

def changesBy (μ : Field G) : Script G → Field G
  | [] => μ
  | (x,y)::L => changesBy (exchange μ x y) L

theorem allHit (μ : Field G) (ok : Live s L) : written s μ L = changesBy μ L := by
  induction L generalizing s μ with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    rw [written,changesBy,ih _ ok.2,tick,if_pos ok.1]

theorem twoSides (on : k*y ≠ y*k) (on' : x*k ≠ k*x) (ne : x ≠ y)
    (left : x ≠ k*y) (right : y ≠ x*k) (μ : Field G) :
    exchange (exchange μ k y) x k = exchange (exchange μ x k) k y := by
  have xk : x ≠ k := fun e => on' (by rw [e])
  have ky : k ≠ y := fun e => on (by rw [e])
  funext a
  by_cases e : a = k
  · subst a
    rw [sendSide,getSide _ on',sendSide,untouched μ x xk ne left,getSide _ on']
    rfl
  by_cases q : a = x
  · subst a
    rw [sendSide,untouched μ x xk ne left,untouched _ x xk ne left,sendSide]
  by_cases u : a = y
  · subst a
    rw [untouched _ y ne.symm ky.symm right,getSide _ on,getSide _ on,getSide _ on',
      untouched μ y ne.symm ky.symm right]
    rfl
  simp only [exchange,if_neg e,if_neg q,if_neg u]
  split_ifs <;> rfl

theorem inAnyOrder (on : k*y ≠ y*k) (on' : x*k ≠ k*x) (ne : x ≠ y)
    (left : x ≠ k*y) (right : y ≠ x*k) (μ : Field G) (o : Fin 6) :
    changesBy μ (permute (k,y) (x,k) o) =
      changesBy μ [(x,k),(x,k),(k,y),(k,y)] := by
  have commute := twoSides on on' ne left right
  fin_cases o <;> simp [permute,changesBy,commute]

end Handoff.Shared

end JointDecision.Attempts.Futures
