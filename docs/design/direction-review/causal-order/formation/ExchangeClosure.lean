import Substitution
import OpenInputs

/-!
# ExchangeClosure: Least Tree-Level Support Forced by Diagram Feasibility and Single-Hole Equivalence

Given an unfolding `a : M → Tree P` of a diagram `A : Diagram P M` and two trees
`x y : Tree P` required to be single-hole contextually equivalent (`Equiv`),
`ExchangeClosure a x y` is the least tree predicate closed under exactly four
operations:

1. `seed`: every node unfolding `a m` of `A` (`m : M`);
2. `child`: passing from a node `.node k f` to any immediate child `f i`
   (`Hereditary` downward closure);
3. `forward`: replacing `x` by `y` inside any single-hole path context
   `c : List (Frame P)` (`plug c x` to `plug c y`);
4. `backward`: replacing `y` by `x` inside any single-hole path context
   `c : List (Frame P)` (`plug c y` to `plug c x`).

Exact scope and quantifiers:

- `Diagram.feasible_literal_iff_all` holds for any unfolding diagram
  `A : Diagram P M` (`ha : A.Unfolds a`) and any hereditary `L : Tree P → Prop`,
  without assuming `A.Rooted`, finiteness, or decidability.
- `exchangeClosure_iff` shows that `ExchangeClosure a x y t` holds if and only
  if `Possible R t` holds for **every** carrier `V : Type u` and **every**
  formation law `R : Law P V` satisfying `Equiv (Possible R) x y` and
  `A.Feasible R`.
- Sufficiency is witnessed by the full-history upper-bound law
  `literal (ExchangeClosure a x y)` on `Tree P`; this characterizes only the
  minimal tree-level support forced across all realizing laws and does not
  claim the existence of a real reader or minimal physical carrier.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M : Type u} {P : S → Type u}

/-- Least tree predicate containing every node unfolding `a m`, closed downward
to immediate children (`child`), and closed under forward and backward
single-hole path-context replacement between `x` and `y` (`forward`, `backward`). -/
inductive ExchangeClosure (a : M → Tree P) (x y : Tree P) : Tree P → Prop where
  | seed (m : M) : ExchangeClosure a x y (a m)
  | child {k : S} {f : P k → Tree P} :
      ExchangeClosure a x y (.node k f) → ∀ i, ExchangeClosure a x y (f i)
  | forward (c : List (Frame P)) :
      ExchangeClosure a x y (plug c x) → ExchangeClosure a x y (plug c y)
  | backward (c : List (Frame P)) :
      ExchangeClosure a x y (plug c y) → ExchangeClosure a x y (plug c x)

/-- `ExchangeClosure a x y` is hereditary by its `child` closure clause. -/
theorem ExchangeClosure.hereditary (a : M → Tree P) (x y : Tree P) :
    Hereditary (ExchangeClosure a x y) :=
  fun _ _ h i => ExchangeClosure.child h i

/-- `x` and `y` are single-hole contextually equivalent with respect to
`ExchangeClosure a x y`, by its `forward` and `backward` closure clauses. -/
theorem ExchangeClosure.equiv (a : M → Tree P) (x y : Tree P) :
    Equiv (ExchangeClosure a x y) x y :=
  fun c => ⟨ExchangeClosure.forward c, ExchangeClosure.backward c⟩

/-- Minimality: any hereditary tree predicate `L` that agrees on `x` and `y` in
every single-hole path context and contains every `a m` contains all of
`ExchangeClosure a x y`. -/
theorem ExchangeClosure.least {a : M → Tree P} {x y : Tree P} {L : Tree P → Prop}
    (hL : Hereditary L) (heq : Equiv L x y) (hl : ∀ m, L (a m))
    {t : Tree P} (h : ExchangeClosure a x y t) : L t := by
  induction h with
  | seed m => exact hl m
  | child _ i ih => exact hL ih i
  | forward c _ ih => exact (heq c).mp ih
  | backward c _ ih => exact (heq c).mpr ih

/-- On any unfolding diagram `A` (without `Rooted`), feasibility under the
literal law of a hereditary predicate `L` holds if and only if `L` holds at
every node's unfolding `a m`. -/
theorem Diagram.feasible_literal_iff_all (A : Diagram P M) {a : M → Tree P} (ha : A.Unfolds a)
    {L : Tree P → Prop} (hL : Hereditary L) :
    A.Feasible (literal L) ↔ ∀ m, L (a m) :=
  (feasible_iff_all_possible A ha (determinate_literal L)).trans
    ⟨fun h m => (possible_literal hL (a m)).mp (h m),
     fun h m => (possible_literal hL (a m)).mpr (h m)⟩

/-- Exact characterization of the minimal tree-level support: `ExchangeClosure a x y t`
holds if and only if `Possible R t` holds for all `V : Type u` and all `R : Law P V`
such that `Equiv (Possible R) x y` and `A.Feasible R`. This uses the full-history
literal law for sufficiency and makes no claim about a real reader. -/
theorem exchangeClosure_iff (A : Diagram P M) {a : M → Tree P} (ha : A.Unfolds a)
    (x y t : Tree P) :
    ExchangeClosure a x y t ↔
      ∀ (V : Type u) (R : Law P V), Equiv (Possible R) x y → A.Feasible R → Possible R t := by
  constructor
  · intro h V R heq ⟨v, hv⟩
    exact ExchangeClosure.least (hereditary_possible R) heq
      (fun m => ⟨v m, A.runs_builds ha hv m⟩) h
  · intro hall
    have hH : Hereditary (ExchangeClosure a x y) := ExchangeClosure.hereditary a x y
    have heqLit : Equiv (Possible (literal (ExchangeClosure a x y))) x y :=
      fun c =>
        (possible_literal hH (plug c x)).trans
          ((ExchangeClosure.equiv a x y c).trans
            (possible_literal hH (plug c y)).symm)
    have hfeasLit : A.Feasible (literal (ExchangeClosure a x y)) :=
      (A.feasible_literal_iff_all ha hH).mpr (fun m => ExchangeClosure.seed m)
    exact (possible_literal hH t).mp
      (hall (Tree P) (literal (ExchangeClosure a x y)) heqLit hfeasLit)

end Intrinsic.Formation
