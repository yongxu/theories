import BothEarlier

/- Waiting need not matter to the supplier at all. Taking something may
   completely change what can happen next. With two successive takes to
   be made there is then an exact boundary determined by time weights. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Timing
open Inquiry

variable {W X : Type} [DecidableEq X] {t : Test W X} {s : W} {x y : X}
  {d : Nat → Nat}

/-- No exogenous advance during an idle step, including no hidden change
    in opportunity. The remaining horizon in the objective does shrink. -/
def still (t : Test W X) : Prop := ∀ w, t.advance w none = w

theorem skipWait (fixed : still t) (s : W) (used : List X) (q : Plan X) :
    legal t s used (none::q) ↔ legal t s used q := by
  rw [legal_cons,fixed]
  simp [available]

theorem exactWhenStill (fixed : still t) (early : earlierBetter d)
    (actual : can t s (target x y)) (unavailable : y ∉ t.offer s) :
    (∃ u, wins d u t s (target x y)) ↔ d 2 * d 2 < d 3 * d 1 := by
  have ok := (skipWait fixed _ _ _).mp actual
  obtain ⟨firstX,tail⟩ := legal_cons.mp ok
  have h : Observation t s x y := ⟨actual,
    (List.mem_filter.mp (firstX x rfl)).1,unavailable,by rw [fixed]; exact unavailable⟩
  have together : can t s (bothEarly x y) :=
    legal_cons.mpr ⟨firstX,legal_cons.mpr ⟨(legal_cons.mp tail).1,idle _ _ _ 1⟩⟩
  have cannot : ¬ can t s (skipped y) := by
    intro route
    have later' := (skipWait fixed _ _ _).mp ((skipWait fixed _ _ _).mp route)
    exact unavailable (List.mem_filter.mp ((legal_cons.mp later').1 y rfl)).1
  rw [exact early h]
  simp [question,boundary,together,cannot]

/-- A static sequence of dependencies, with no date input. The sole
    remaining offer is the head of the queue. -/
def queue (X : Type) : Test (List X) X where
  offer q := q.head?.toList
  advance q a := if a.isSome then q.tail else q

theorem stationary (X : Type) : still (queue X) := fun _ => rfl

theorem twoInLine (ne : x ≠ y) (early : earlierBetter d) :
    (∃ u, wins d u (queue X) [x,y] (target x y)) ↔ d 2 * d 2 < d 3 * d 1 := by
  apply exactWhenStill (stationary X) early
  · rw [can,target,legal_cons,legal_cons,legal_cons]
    simp [available,free,queue,Ne.symm ne]
    exact trivial
  · simp [queue,Ne.symm ne]

#print axioms exactWhenStill
#print axioms twoInLine
end OrbitAudit.Stock.Dates.Timing
