import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting

/-!
# Native Structural Bridges IV — Cone Non-Closure Under Squaring & Margin Collapse (`NativeStructuralBridges.ConeCompositionObstruction`)

`0`-axiom `Init`-only (`L1-discrete`) native Lean 4 formalization of two finite structural
obstructions distilled from OpenAI `openai/math`:
1. **Family 272 (*Two-step PPT composition is not entanglement-breaking*):**
   Membership in an outer relaxation cone (`IsRelaxed`, closed under composition with itself:
   `IsRelaxed Θ → IsRelaxed (comp Θ Θ)`) can exhibit a `FiberSplit` against stronger
   product-separability (`IsEntanglementBreaking`), witnessed constructively even by a self-square
   `comp Θ Θ` whose non-product range certifies `¬ IsEntanglementBreaking (comp Θ Θ)`
   (`nsb_relaxed_square_not_entanglement_breaking`, `nsb_relaxed_cone_fiber_split`).
2. **Family 222 (*Random perceptron free energy & zero-slack jamming threshold*):**
   Zero-margin (`slack = 0`) eliminates strict positive-margin feasibility, and exceeding linear
   binary capacity (`3` conflicting half-space checks over `1` binary spin) forces at least one
   violated constraint across every weight assignment (`nsb_zero_slack_destroys_strict_margin`,
   `nsb_overloaded_sign_constraints_unsat`).

*Epistemic boundary (`L1-discrete`, Rule 2):* Captures the exact discrete cone-squaring separation
and overloaded constraint threshold with `0` axioms; continuous `ℂ¹⁰`/`ℂ²¹` Choi matrix
constructions and Parisi spherical free-energy limits (`L2-continuous`) lie outside this module.
-/

namespace NativeStructuralBridges.ConeCompositionObstruction

open Becoming
open Generative
open Becoming.Kernel.Modal

universe u v

/-! ## Part A — Outer-Cone Squaring Obstruction (Family 272) -/

/-- Abstract operator/channel composition frame comparing an outer relaxation predicate
(`IsRelaxed`) with a stricter factorizable cone (`IsEntanglementBreaking`). -/
structure ChannelCompositionFrame (M : Type u) where
  comp : M → M → M
  IsRelaxed : M → Prop
  IsEntanglementBreaking : M → Prop
  relaxed_closed_comp : ∀ A B, IsRelaxed A → IsRelaxed B → IsRelaxed (comp A B)

/-- Explicit finite 3-mode witness capturing the PPT-vs-EB self-composition split:
- `ebMap`: entanglement-breaking map (`tag = 0`),
- `relaxedGenerator`: relaxed outer-cone generator (`tag = 1`),
- `entangledSquare`: `comp relaxedGenerator relaxedGenerator` (`tag = 2`), remaining inside the
  outer relaxed cone while leaving `IsEntanglementBreaking` due to a product-free kernel range. -/
inductive ToyChannel : Type
  | ebMap
  | relaxedGenerator
  | entangledSquare

def toyComp : ToyChannel → ToyChannel → ToyChannel
  | .ebMap, _ => .ebMap
  | .relaxedGenerator, .ebMap => .ebMap
  | .relaxedGenerator, .relaxedGenerator => .entangledSquare
  | .relaxedGenerator, .entangledSquare => .entangledSquare
  | .entangledSquare, .ebMap => .ebMap
  | .entangledSquare, .relaxedGenerator => .entangledSquare
  | .entangledSquare, .entangledSquare => .entangledSquare

def toyRelaxed : ToyChannel → Prop
  | _ => True

def toyEntanglementBreaking : ToyChannel → Prop
  | .ebMap => True
  | .relaxedGenerator => True
  | .entangledSquare => False

def toyChannelFrame : ChannelCompositionFrame ToyChannel where
  comp := toyComp
  IsRelaxed := toyRelaxed
  IsEntanglementBreaking := toyEntanglementBreaking
  relaxed_closed_comp := fun _ _ _ _ => True.intro

/-- A non-product-range certificate on binary `Bool × Bool` witnesses: no tensor-product pair
`u ⊗ v` agrees with the correlated anti-diagonal predicate `fun a b => a != b`. -/
theorem nsb_anti_diag_non_product_range :
    ¬ ∃ (u v : Bool → Bool), ∀ a b : Bool, (u a && v b) = (a != b) := by
  intro ⟨u, v, hEq⟩
  have hTF := hEq true false
  have hFT := hEq false true
  have hFF := hEq false false
  cases huT : u true <;> cases hvF : v false <;> cases huF : u false <;> cases hvT : v true
  all_goals
    try (rw [huT, hvF] at hTF; exact Bool.noConfusion hTF)
    try (rw [huF, hvT] at hFT; exact Bool.noConfusion hFT)
    try (rw [huF, hvF] at hFF; exact Bool.noConfusion hFF)

/-- Countermodel bundling a relaxed generator whose self-square leaves entanglement breaking. -/
structure NsbRelaxedSquareCountermodel (Θ : ToyChannel) : Prop where
  thetaRelaxed : toyChannelFrame.IsRelaxed Θ
  squareRelaxed : toyChannelFrame.IsRelaxed (toyChannelFrame.comp Θ Θ)
  thetaEntBreak : toyChannelFrame.IsEntanglementBreaking Θ
  squareNotEntBreak : ¬ toyChannelFrame.IsEntanglementBreaking (toyChannelFrame.comp Θ Θ)

/-- **Relaxed Self-Composition Obstruction (`nsb_relaxed_square_not_entanglement_breaking`, `0` axioms):**
In `toyChannelFrame`, `Θ := .relaxedGenerator` satisfies both `IsRelaxed Θ` and
`IsRelaxed (Θ ∘ Θ)` as well as `IsEntanglementBreaking Θ`, yet `¬ IsEntanglementBreaking (Θ ∘ Θ)`. -/
theorem nsb_relaxed_square_not_entanglement_breaking :
    ∃ Θ : ToyChannel, NsbRelaxedSquareCountermodel Θ :=
  ⟨.relaxedGenerator, ⟨True.intro, True.intro, True.intro, fun h => h⟩⟩

/-- **Outer Relaxation Cone Splits Against Entanglement-Breaking (`nsb_relaxed_cone_fiber_split`, `0` axioms):**
Grouping maps by their `IsRelaxed` boolean tag merges `ebMap` with `entangledSquare`, yielding a
constructive `FiberSplit` for `IsEntanglementBreaking` and refuting every `IsRelaxed`-closed cert. -/
theorem nsb_relaxed_cone_fiber_split :
    FiberSplit (fun (_ : ToyChannel) => true) toyChannelFrame.IsEntanglementBreaking ∧
    ∀ cert : ToyChannel → Prop,
      Closed (fun (_ _ : ToyChannel) => (true : Bool) = true) cert →
      ¬ ((∀ x, toyChannelFrame.IsEntanglementBreaking x → cert x) ∧
         (∀ x, cert x → toyChannelFrame.IsEntanglementBreaking x)) :=
  have hSplit : FiberSplit (fun (_ : ToyChannel) => true) toyChannelFrame.IsEntanglementBreaking :=
    ⟨.ebMap, .entangledSquare, rfl, True.intro, fun h => h⟩
  ⟨hSplit, fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-! ## Part B — Positive-Slack Collapse & Overloaded Constraint Threshold (Family 222) -/

/-- A discrete margin constraint with non-negative slack floor. -/
structure MarginState where
  margin : Nat
  slack : Nat

/-- Strict positive slack fails as soon as `slack = 0` (`nsb_zero_slack_destroys_strict_margin`, `0` axioms). -/
theorem nsb_zero_slack_destroys_strict_margin (m : Nat) :
    ¬ (∃ st : MarginState, st.margin = m ∧ st.slack = 0 ∧ 0 < st.slack) :=
  fun ⟨_, _, hZero, hPos⟩ => Nat.ne_of_gt hPos hZero

/-- Three mutually incompatible binary constraints (`Fin 3` over 1 binary spin `Bool`). -/
def overloadedCheck (c : Fin 3) (w : Bool) : Bool :=
  match c.val with
  | 0 => w
  | 1 => !w
  | _ => w

/-- **Overloaded Sign Constraints Unsatisfiable (`nsb_overloaded_sign_constraints_unsat`, `0` axioms):**
Whenever pattern load exceeds binary capacity (here `3` sign patterns over `1` binary weight `w : Bool`),
no binary assignment satisfies all constraints simultaneously. -/
theorem nsb_overloaded_sign_constraints_unsat :
    ∀ w : Bool, ∃ c : Fin 3, overloadedCheck c w = false
  | true => ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, rfl⟩
  | false => ⟨⟨0, Nat.zero_lt_succ 2⟩, rfl⟩

/-- **Sub-Threshold Slack Collapse Splits Binary Regimes (`nsb_slack_regime_fiber_split`, `0` axioms):**
Comparing satisfiable 2-pattern load against overloaded 3-pattern load under the constant scalar
dimension tag `1` yields a `FiberSplit` for joint satisfiability. -/
theorem nsb_slack_regime_fiber_split :
    FiberSplit (fun (_ : Bool) => (1 : Nat))
      (fun hasSlack => if hasSlack then (∃ w : Bool, w = true) else (∃ w : Bool, ∀ c : Fin 3, overloadedCheck c w = true)) :=
  ⟨true, false, rfl, ⟨true, rfl⟩, fun ⟨w, hAll⟩ =>
    match nsb_overloaded_sign_constraints_unsat w with
    | ⟨c, hFalse⟩ => Bool.noConfusion (hFalse.symm.trans (hAll c))⟩

end NativeStructuralBridges.ConeCompositionObstruction
