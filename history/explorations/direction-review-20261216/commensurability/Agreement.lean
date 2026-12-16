import Lean

/-!
Two participants give only their own rankings. At round k each admits a
plan if fewer than k plans in this menu are strictly better for them.
Stop at the first intersection. The example uses strict rankings, no
duplicate plans and no tie break.
-/
namespace Agreement

inductive Plan where
  | a | b | c | d | e
  deriving DecidableEq

open Plan

def output : Plan → Nat × Nat
  | a => (8,2)
  | b => (4,4)
  | c => (2,8)
  | d => (9,1)
  | e => (10,0)

def before := [a,b,c]
def after := [a,b,c,d,e]

def ahead (m : List Plan) (read : Nat × Nat → Nat) (x : Plan) : Nat :=
  (m.filter fun y => decide (read (output x) < read (output y))).length

def overlap (m : List Plan) (k : Nat) : List Plan :=
  m.filter fun x => decide (ahead m Prod.fst x < k ∧ ahead m Prod.snd x < k)

theorem rounds :
    overlap before 1 = [] ∧ overlap before 2 = [b] ∧
    overlap after 1 = [] ∧ overlap after 2 = [] ∧ overlap after 3 = [a] := by
  decide

/-- Even the first winner cannot be made uniquely best by fixed
natural-number weights on the two original output counts. -/
theorem noLinearNat (p q : Nat) :
    ¬ (8*p + 2*q < 4*p + 4*q ∧ 2*p + 8*q < 4*p + 4*q) := by omega

/-- A fixed strict ordering over the plans cannot explain both sole
winners. An additional menu-dependent tie break changes the claim. -/
theorem noFixedOrder (beats : Plan → Plan → Prop)
    (asym : ∀ x y, beats x y → ¬ beats y x) :
    ¬ ∀ (m : List Plan) (k : Nat) (x : Plan),
      (m = before ∧ k = 2 ∨ m = after ∧ k = 3) →
      overlap m k = [x] → ∀ y ∈ m, y ≠ x → beats x y := by
  intro h
  have ba := h before 2 b (Or.inl ⟨rfl,rfl⟩) rounds.2.1 a (by decide) (by decide)
  have ab := h after 3 a (Or.inr ⟨rfl,rfl⟩) rounds.2.2.2.2 b (by decide) (by decide)
  exact asym b a ba ab

end Agreement
