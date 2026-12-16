import AfterSwitch

/-!
# ChangingThePast: Whole-Diagram Refitting Does Not Imply Fixed-Past Survival

This module constructs a counterexample showing that universal whole-diagram
feasibility under a new source value `w` does not, in general across all laws `R`,
imply `Survives R X w` (continuation without altering an already fixed past).
The construction refutes the universal implication for arbitrary `X` containing
some `x` and excluding `w`, without generalizing beyond that refutation.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Handoff

open Intrinsic.Formation

universe u

private inductive Side : Type u where
  | left
  | right

private inductive Op : Type u where
  | supply
  | test

private def ports : Op.{u} → Type u
  | .supply => PEmpty.{u+1}
  | .test => Side.{u}

private def check {M : Type u} (w : M) : Law ports.{u} M
  | .supply, _, _ => True
  | .test, f, _ => f Side.left = w ∨ f Side.right ≠ w

private theorem const_ok {M : Type u} (w : M) :
    ∀ (op : Option Op.{u}), pin (check w) w op (fun _ => w) w
  | none => rfl
  | some .supply => True.intro
  | some .test => Or.inl rfl

private inductive Node : Type u where
  | old
  | given
  | join

private def witnessOp : Node.{u} → Option Op.{u}
  | .old => some .supply
  | .given => none
  | .join => some .test

private def witnessSrc : ∀ n : Node.{u}, OpenPorts ports.{u} (witnessOp.{u} n) → Node.{u}
  | .old, i => nomatch i
  | .given, i => nomatch i
  | .join, Side.left => .old
  | .join, Side.right => .given

private def witness : Diagram (OpenPorts ports.{u}) Node.{u} where
  root := .join
  op := witnessOp.{u}
  src := witnessSrc.{u}

private theorem witness_wf : WellFounded witness.{u}.Earlier := by
  have hold : Acc witness.{u}.Earlier Node.old :=
    Acc.intro Node.old fun _ h => by
      rcases h with ⟨i, _⟩
      exact nomatch i
  have hgiven : Acc witness.{u}.Earlier Node.given :=
    Acc.intro Node.given fun _ h => by
      rcases h with ⟨i, _⟩
      exact nomatch i
  have hjoin : Acc witness.{u}.Earlier Node.join :=
    Acc.intro Node.join fun _ h => by
      rcases h with ⟨i, rfl⟩
      match i with
      | Side.left => exact hold
      | Side.right => exact hgiven
  refine WellFounded.intro fun n => ?_
  cases n with
  | old => exact hold
  | given => exact hgiven
  | join => exact hjoin

/-- Refutes the universal claim that whole-diagram feasibility under `pin R w`
implies `Survives R X w` for every law `R`: whenever `X` contains some `x` and
excludes `w`, there exists a signature and law `R` where every open diagram is
feasible under `pin R w`, yet `Survives R X w` fails because continuing at `w`
forces rewriting an already fixed `old` node. -/
theorem refitting_not_enough {M : Type u} (X : M → Prop) {x w : M} (hx : X x) (hw : ¬ X w) :
    ∃ (S : Type u) (P : S → Type u) (R : Law P M),
      (∀ (N : Type u) (D : Diagram (OpenPorts P) N), D.Feasible (pin R w)) ∧
      ¬ Survives R X w := by
  refine ⟨Op.{u}, ports.{u}, check w, ?_, ?_⟩
  · intro N D
    exact ⟨fun _ => w, fun n => const_ok w (D.op n)⟩
  · intro hsurv
    let A : Node.{u} → Prop := fun n => n = Node.old
    let a : Node.{u} → M := fun _ => x
    have hpend : PendingInput witness.{u} A := by
      refine ⟨fun n hn i => ?_, fun n hn hnone => ?_⟩
      · subst hn
        exact nomatch i
      · subst hn
        change some Op.supply = none at hnone
        cases hnone
    have hcont : ∀ m, X m → Continues (check w) witness.{u} A a m := by
      intro m hm
      let g : Node.{u} → M := fun
        | .old => x
        | .given => m
        | .join => x
      refine ⟨g, fun n => ?_, fun n hn => ?_⟩
      · cases n with
        | old => exact True.intro
        | given => rfl
        | join => exact Or.inr (fun hmw => hw (hmw ▸ hm))
      · subst hn
        rfl
    rcases hsurv Node.{u} witness.{u} witness_wf A a hpend hcont with ⟨g, hrun, hkeep⟩
    have hgold : g Node.old = x := hkeep Node.old rfl
    have hggiven : g Node.given = w := hrun Node.given
    have hgjoin : g Node.old = w ∨ g Node.given ≠ w := hrun Node.join
    cases hgjoin with
    | inl h =>
      rw [hgold] at h
      exact hw (h ▸ hx)
    | inr h =>
      exact h hggiven

end Intrinsic.Repair.Handoff
