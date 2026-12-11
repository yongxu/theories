import Dao.Core.Witnesses

/-!
Scratch check C (round 1, arch): the unit "situation + law + instance as a term", on the fishery.
Truth checks here use `omega` / `decide` / `rintro` (scratch only; not Core style).
-/

namespace ScratchUnit

open Dao.Core.Observation Dao.Core.Witnesses

universe u v

/-- The situation the P1 obstruction needs, with its domain `D` as part of the situation. -/
structure SplitIn {S : Type u} {Q : Type v} (D : S → Prop) (q : S → Q) (P : S → Prop) where
  good : S
  bad : S
  goodIn : D good
  badIn : D bad
  merged : q good = q bad
  holds : P good
  fails : ¬ P bad

/-- The law, stated over the situation. Core style, no axioms. -/
theorem SplitIn.noExactReadOff {S : Type u} {Q : Type v} {D : S → Prop} {q : S → Q} {P : S → Prop}
    (w : SplitIn D q P) : ¬ ∃ d : Q → Prop, ∀ s, D s → (P s ↔ d (q s)) :=
  fun ⟨d, hd⟩ =>
    w.fails ((hd w.bad w.badIn).mpr
      (Eq.subst (motive := fun k => d k) w.merged ((hd w.good w.goodIn).mp w.holds)))

/-- The library's fishery split is a term of the situation only when the domain is "everything". -/
def fisheryUnrestricted :
    SplitIn (fun _ => True) (fun o : FisheryPlace → Nat => o .store) (fun o => 2 ≤ o .source) :=
  ⟨fisheryKept, fisheryBad, trivial, trivial, rfl, Nat.le_refl 2, Nat.not_succ_le_zero 1⟩

/-- An instance is an application: the statement is the law's statement at the term. -/
theorem fisheryUnrestrictedBlind :
    ¬ ∃ d : Nat → Prop, ∀ o : FisheryPlace → Nat, True → (2 ≤ o .source ↔ d (o .store)) :=
  fisheryUnrestricted.noExactReadOff

/-- On the domain the optimisation runs on (`source + store = 3`) the situation has no term. -/
theorem fisheryFeasibleHasNoSplit
    (w : SplitIn fisherySplit (fun o : FisheryPlace → Nat => o .store) (fun o => 2 ≤ o .source)) :
    False := by
  have h1 : w.good .source + w.good .store = 3 := w.goodIn
  have h2 : w.bad .source + w.bad .store = 3 := w.badIn
  have h3 : w.good .store = w.bad .store := w.merged
  have h4 : 2 ≤ w.good .source := w.holds
  have h5 : ¬ 2 ≤ w.bad .source := w.fails
  omega

/-- and there the store alone decides survival exactly. -/
theorem fisheryFeasibleDecoder (o : FisheryPlace → Nat) (h : fisherySplit o) :
    2 ≤ o .source ↔ o .store ≤ 1 := by
  unfold fisherySplit at h
  omega

/-- The same fact as a typing statement: on the feasible subtype `FiberSplit` is refutable. -/
theorem fisheryFeasibleNoFiberSplit :
    ¬ FiberSplit (fun o : {o : FisheryPlace → Nat // fisherySplit o} => o.1 .store)
        (fun o => 2 ≤ o.1 .source) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hEq, h1, h2⟩
  have hx' : x .source + x .store = 3 := hx
  have hy' : y .source + y .store = 3 := hy
  have hEq' : x .store = y .store := hEq
  have h1' : 2 ≤ x .source := h1
  have h2' : ¬ 2 ≤ y .source := h2
  omega

end ScratchUnit

#print axioms ScratchUnit.SplitIn.noExactReadOff
#print axioms ScratchUnit.fisheryUnrestrictedBlind
#print axioms ScratchUnit.fisheryFeasibleHasNoSplit
