import ConsumedInput

/-!
# AlreadyRead: Same-Law Separation Between Relabeling and Post-Consumption Continuation

This module constructs a single value-agnostic partial determinate law `agree`
(a single two-input operation accepting equal inputs and outputting their common
value) showing that global relabeling `Relabels R x w` does not in general imply
`AfterUse R x w`, and that universal compatibility across all determinate
receivers (`AllReceivers x w`) holds if and only if `x = w`.

The construction only refutes the general implication from `Relabels` to
`AfterUse` and characterizes universal quantification over all determinate
receivers; it does not claim that every individual receiver requires `x = w`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Handoff

open Intrinsic.Formation

universe u

private inductive Face : Type u where
  | left
  | right

private def agreePorts : PUnit.{u+1} → Type u :=
  fun _ => Face.{u}

private def agree (M : Type u) : Law agreePorts.{u} M :=
  fun _ f m => f Face.left = f Face.right ∧ m = f Face.left

private theorem agree_determinate (M : Type u) : Determinate (agree M) :=
  fun _ _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm

private theorem agree_const_ok {M : Type u} (w : M) :
    ∀ (op : Option PUnit.{u+1}), pin (agree M) w op (fun _ => w) w
  | none => rfl
  | some _ => ⟨rfl, rfl⟩

private inductive Node : Type u where
  | old
  | fresh
  | join

private def compareOp : Node.{u} → Option (Option PUnit.{u+1})
  | .old => some none
  | .fresh => none
  | .join => some (some PUnit.unit)

private def compareSrc :
    ∀ n : Node.{u}, OpenPorts (OpenPorts agreePorts.{u}) (compareOp.{u} n) → Node.{u}
  | .old, i => nomatch i
  | .fresh, i => nomatch i
  | .join, Face.left => .old
  | .join, Face.right => .fresh

private def compare : Diagram (OpenPorts (OpenPorts agreePorts.{u})) Node.{u} where
  root := .join
  op := compareOp.{u}
  src := compareSrc.{u}

private theorem compare_wf : WellFounded compare.{u}.Earlier := by
  have hold : Acc compare.{u}.Earlier Node.old :=
    Acc.intro Node.old fun _ h => by
      rcases h with ⟨i, _⟩
      exact nomatch i
  have hfresh : Acc compare.{u}.Earlier Node.fresh :=
    Acc.intro Node.fresh fun _ h => by
      rcases h with ⟨i, _⟩
      exact nomatch i
  have hjoin : Acc compare.{u}.Earlier Node.join :=
    Acc.intro Node.join fun _ h => by
      rcases h with ⟨i, rfl⟩
      match i with
      | Face.left => exact hold
      | Face.right => exact hfresh
  refine WellFounded.intro fun n => ?_
  cases n with
  | old => exact hold
  | fresh => exact hfresh
  | join => exact hjoin

variable {M : Type u}

/-- Switching from `x` to `w` survives post-consumption continuation under every
determinate receiver law on `M`. -/
def AllReceivers (x w : M) : Prop :=
  ∀ (S : Type u) (P : S → Type u) (R : Law P M), Determinate R → AfterUse R x w

/-- A single value-agnostic partial determinate law separates `Relabels` from
`AfterUse`: every `x` relabels to every `w` globally, yet `AfterUse R x w`
holds if and only if `x = w`. This refutes the general implication from
`Relabels` to `AfterUse` without claiming that every receiver requires equality. -/
theorem same_law_separates (M : Type u) :
    ∃ (S : Type u) (P : S → Type u) (R : Law P M), Determinate R ∧
      (∀ x w, Relabels R x w) ∧ (∀ x w, AfterUse R x w ↔ x = w) := by
  refine ⟨PUnit.{u+1}, agreePorts.{u}, agree M, agree_determinate M, ?_, ?_⟩
  · intro x w
    exact (relabels_iff (agree M) x w).mpr fun _ D _ _ =>
      ⟨fun _ => w, fun n => agree_const_ok w (D.op n)⟩
  · intro x w
    constructor
    · intro ha
      have hrel : Relabels (pin (agree M) x) x w :=
        (determinate_after_use (agree_determinate M) x w).mp ha
      have hfeasx : compare.{u}.Feasible (pin (pin (agree M) x) x) := by
        refine ⟨fun _ => x, fun n => ?_⟩
        cases n with
        | old => rfl
        | fresh => rfl
        | join => exact ⟨rfl, rfl⟩
      rcases (relabels_iff (pin (agree M) x) x w).mp hrel
        Node.{u} compare.{u} compare_wf hfeasx with ⟨g, hrun⟩
      have hgold : g Node.old = x := hrun Node.old
      have hgfresh : g Node.fresh = w := hrun Node.fresh
      have hgjoin : g Node.old = g Node.fresh ∧ g Node.join = g Node.old := hrun Node.join
      exact hgold.symm.trans (hgjoin.1.trans hgfresh)
    · intro h
      subst h
      exact after_use_refl (agree M) x

/-- Universal post-consumption continuation across all determinate receivers
holds if and only if `x = w`. -/
theorem all_receivers_iff (x w : M) : AllReceivers x w ↔ x = w := by
  constructor
  · intro hall
    rcases same_law_separates M with ⟨S, P, R, hd, _, ha⟩
    exact (ha x w).mp (hall S P R hd)
  · intro h
    subst h
    intro _ _ R _
    exact after_use_refl R x

end Intrinsic.Repair.Handoff
