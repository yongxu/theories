import WhatOneCanAsk

/-! What can the surroundings do with an equally informative difference?
Neither the withdrawal nor the criterion picks a reader of the trace. -/
namespace Composite.Possibility.Four.Echo
open Finset

/-- A first encounter that needs V, produces a fresh item, and leaves J
open for independent formation. No list of candidate products is supplied. -/
def candidate (x y : G) :=
  enabled (initial true) x y ∧ (x = V ∨ y = V) ∧
  x*y ∉ initial true ∧ x*y ≠ J

def N := V*X
def D := K*V

theorem possibilities :
    ∀ x ∈ initial true, ∀ y ∈ initial true, candidate x y ↔
      (x = X ∧ y = V) ∨ (x = V ∧ y = X) ∨ (x = U ∧ y = V) ∨
      (x = V ∧ y = U) ∨ (x = K ∧ y = V) ∨ (x = V ∧ y = T) := by
  unfold candidate
  decide

/-- J is made independently, X leaves. V leaves if present. Both
histories can get here using actual encounters alone. -/
def laterOn (s : Scene) := step (step s X K) U K
def retire (s : Scene) := (laterOn s).erase V
def base : Scene := {T,U,K,J}

theorem equally_informative {x y : G} (h : candidate x y) :
    let on := step (initial true) x y
    let off := step (initial false) x y
    off = initial false ∧ laterOn off = base ∧ retire off = base ∧
    enabled (laterOn on) T U ∧ step (laterOn on) T U = retire on ∧
    retire on = insert (x*y) base ∧ x*y ∉ base ∧
    (∀ v, x*y ∈ retire (step (initial v) x y) ↔ v = true) := by
  have e := (possibilities x h.1.1 y h.1.2.1).mp h
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    decide

/-- Each flag concerns a separate possible loss. The tests range over
all remaining pairs, including pairs that do not use the product. -/
def outcome (s : Scene) (z : G) (u j self : Bool) :=
  (Repairs s U ↔ u = true) ∧ (Repairs s J ↔ j = true) ∧ (Repairs s z ↔ self = true)

theorem distribution :
    (¬Repairs base U ∧ ¬Repairs base J) ∧
    outcome (insert M base) M true true false ∧
    outcome (insert N base) N true true false ∧
    outcome (insert C base) C true false false ∧
    outcome (insert W base) W false false true ∧
    outcome (insert D base) D false false true := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [outcome,criterion,removable] <;> decide

/-- Exhaustive trade-off in this family. The proof never commands
a particular pair to read the trace. -/
theorem who_can_return {x y : G} (h : candidate x y) :
    let t := retire (step (initial true) x y)
    (Repairs t U ↔ x = X ∨ y = X ∨ (x = V ∧ y = U)) ∧
    (Repairs t J ↔ x = X ∨ y = X) ∧
    (Repairs t (x*y) ↔ ¬Repairs t U) := by
  dsimp only
  rw [(equally_informative h).2.2.2.2.2.1]
  obtain ⟨_,m,n,c,w,d⟩ := distribution
  have e := (possibilities x h.1.1 y h.1.2.1).mp h
  have uv : U*V = W := by decide
  have vu : V*U = C := by decide
  have vt : V*T = D := by decide
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show X*V = M from rfl,m.1,m.2.1,m.2.2]; decide
  · rw [show V*X = N from rfl,n.1,n.2.1,n.2.2]; decide
  · rw [uv,w.1,w.2.1,w.2.2]; decide
  · rw [vu,c.1,c.2.1,c.2.2]; decide
  · rw [show K*V = D from rfl,d.1,d.2.1,d.2.2]; decide
  · rw [vt,d.1,d.2.1,d.2.2]; decide

/-- The material trace of the earlier scheduled restoration actually
reaches the same comparison, with no external loss operation. -/
theorem after_restoration (v : Bool) :
    let s := run (initial v) commonFinish
    step (step s U K) T U = retire (step (initial v) X V) := by
  rw [(restoration v).1]
  cases v <;> decide

end Composite.Possibility.Four.Echo
