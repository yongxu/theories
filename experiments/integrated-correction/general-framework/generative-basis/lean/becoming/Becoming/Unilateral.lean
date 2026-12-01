/-!
# Unilateral improvement (`Becoming.Unilateral`)

The vocabulary of `Becoming.Equilibria`, set below `Becoming.Training` so that Training's local
search can be read as its case.

A game is read relationally: profiles `P`, members `I`, for each member the profiles it can reach
from a profile by changing only its own part (`dev i p q`), and for each member its own order
(`better i q p`: `q` is better for `i` than `p`).

* `Improves dev better p q`: some member can move from `p` to `q` alone, and `q` is better for it.
* `Equilibrium dev better p`: no member can move alone from `p` to something better for it.
* `byUtility pay`: each member's order read from its utility in `Nat`.
* `BetterResponse dev better next`: a rule that stays or moves to an improvement, and moves wherever
  an improvement exists.

**A better-response rule rests exactly at the equilibria** (`rests_iff_equilibrium`). No potential is
needed. `Training.LocalSearch.rests_iff` is its case with one member
(`Training.LocalSearch.betterResponse`).

The names live in the namespace `Becoming.Equilibria`, where the rest of the theory of equilibria
stands. Nothing else is here.
-/

namespace Becoming.Equilibria

section Games

variable {I P : Type}

/-- `q` improves on `p`: some member can move from `p` to `q` alone, and `q` is better for it. -/
def Improves (dev : I → P → P → Prop) (better : I → P → P → Prop) (p q : P) : Prop :=
  ∃ i, dev i p q ∧ better i q p

/-- No member can move alone from `p` to something better for it. -/
def Equilibrium (dev : I → P → P → Prop) (better : I → P → P → Prop) (p : P) : Prop :=
  ∀ i q, dev i p q → ¬ better i q p

/-- Each member's order read from its utility: `q` is better for `i` than `p` where `i`'s utility is
greater at `q`. -/
abbrev byUtility (pay : I → P → Nat) : I → P → P → Prop := fun i q p => pay i p < pay i q

/-- A better-response rule: from each profile it stays or moves to an improvement, and it moves
wherever an improvement exists. -/
def BetterResponse (dev : I → P → P → Prop) (better : I → P → P → Prop) (next : P → P) : Prop :=
  (∀ p, next p = p ∨ Improves dev better p (next p)) ∧ ∀ p q, Improves dev better p q → next p ≠ p

variable {dev : I → P → P → Prop} {better : I → P → P → Prop}

/-- **A better-response rule rests exactly at the equilibria.** No potential is needed. -/
theorem rests_iff_equilibrium {next : P → P} (br : BetterResponse dev better next) {p : P} :
    next p = p ↔ Equilibrium dev better p :=
  ⟨fun rests i q d up => br.2 p q ⟨i, d, up⟩ rests,
   fun eq => match br.1 p with
    | .inl same => same
    | .inr ⟨i, d, up⟩ => absurd up (eq i (next p) d)⟩

end Games

end Becoming.Equilibria
