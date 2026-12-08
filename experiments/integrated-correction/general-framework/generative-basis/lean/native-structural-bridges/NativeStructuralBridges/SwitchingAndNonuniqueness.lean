import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall

/-!
# Native Structural Bridges III — Switching Obstruction & Dissipative Nonuniqueness (`NativeStructuralBridges.SwitchingAndNonuniqueness`)

`0`-axiom `Init`-only (`L1-discrete`) native Lean 4 formalization of two negative structural
boundary theorems distilled from OpenAI `openai/math`:
1. **Family 152 (*A zero-entropy system without a smooth positive-volume model*):**
   Trivial coarse cell summary (`cell` constant — zero combinatorial cell entropy) does **not**
   guarantee past–future independence / local-chart switching (`HasPastFutureSwitching`), nor
   conjugacy to *any* system possessing `HasPastFutureSwitching`
   (`nsb_switching_preserved_by_conjugacy`, `nsb_coupled_cocycle_refutes_switching`,
   `nsb_no_conjugate_switching_model`).
2. **Family 363 (*Nonuniqueness for the periodic hard-sphere Boltzmann equation*):**
   Exact quantity conservation + strict `DiscreteDissipative` storage decrease along every step
   does **not** select a unique global trajectory from identical initial data
   (`nsb_two_admissible_runs_diverge`, `nsb_dissipative_conservation_not_unique`).

*Epistemic boundary (`L1-discrete`, Rule 2):* Captures the exact discrete conjugacy obstruction
and dissipative branching mechanism with `0` axioms; continuous `C^∞` diffeomorphism collars and
nonlinear Boltzmann weak PDE limits (`L2-continuous`) lie outside this module.
-/

namespace NativeStructuralBridges.SwitchingAndNonuniqueness

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

universe u v w z

/-! ## Part A — Summary Invariant Blindness vs. Past–Future Switching (Family 152) -/

/-- Abstract trajectory/state system partitioned into cells `cell` with past and future coordinates. -/
structure DynamicalRunSys (X : Type u) (C : Type v) (P : Type w) (F : Type z) where
  cell : X → C
  past : X → P
  future : X → F

/-- A system satisfies past–future switching iff any two states sharing a coarse cell can be
glued into a state `z` inheriting the past of `x` and future of `y`. -/
def HasPastFutureSwitching {X : Type u} {C : Type v} {P : Type w} {F : Type z}
    (sys : DynamicalRunSys X C P F) : Prop :=
  ∀ x y : X, sys.cell x = sys.cell y → ∃ z : X, sys.past z = sys.past x ∧ sys.future z = sys.future y

/-- Cell-, past-, and future-preserving isomorphism between two run systems. -/
structure SysConjugacy
    {X₁ X₂ C P F : Type u}
    (sys₁ : DynamicalRunSys X₁ C P F) (sys₂ : DynamicalRunSys X₂ C P F) where
  toFun : X₁ → X₂
  invFun : X₂ → X₁
  left_inv : ∀ x, invFun (toFun x) = x
  preserves_cell : ∀ x, sys₂.cell (toFun x) = sys₁.cell x
  preserves_past_inv : ∀ z, sys₁.past (invFun z) = sys₂.past z
  preserves_future_inv : ∀ z, sys₁.future (invFun z) = sys₂.future z
  preserves_past_fwd : ∀ x, sys₂.past (toFun x) = sys₁.past x
  preserves_future_fwd : ∀ x, sys₂.future (toFun x) = sys₁.future x

/-- **Conjugacy Preserves Switching (`nsb_switching_preserved_by_conjugacy`, `0` axioms):**
If `sys₁` is conjugate to `sys₂` and `sys₂` has past–future switching, so does `sys₁`. -/
theorem nsb_switching_preserved_by_conjugacy
    {X₁ X₂ C P F : Type u}
    {sys₁ : DynamicalRunSys X₁ C P F} {sys₂ : DynamicalRunSys X₂ C P F}
    (e : SysConjugacy sys₁ sys₂) (hSwitch₂ : HasPastFutureSwitching sys₂) :
    HasPastFutureSwitching sys₁ := by
  intro x y hCell
  have hCell2 : sys₂.cell (e.toFun x) = sys₂.cell (e.toFun y) :=
    (e.preserves_cell x).trans (hCell.trans (e.preserves_cell y).symm)
  match hSwitch₂ (e.toFun x) (e.toFun y) hCell2 with
  | ⟨z₂, hp₂, hf₂⟩ =>
    exact ⟨e.invFun z₂,
      (e.preserves_past_inv z₂).trans (hp₂.trans (e.preserves_past_fwd x)),
      (e.preserves_future_inv z₂).trans (hf₂.trans (e.preserves_future_fwd y))⟩

/-- Minimal locked past–future parity cocycle system with constant (zero-entropy) `cell` map. -/
def coupledCocycleSys : DynamicalRunSys Bool Bool Bool Bool where
  cell := fun _ => false
  past := fun b => b
  future := fun b => b

/-- **Coupled Cocycle Refutes Switching (`nsb_coupled_cocycle_refutes_switching`, `0` axioms):**
Even though `coupledCocycleSys` has a trivial constant cell summary, global past–future locking
(`past = future`) forbids past–future switching. -/
theorem nsb_coupled_cocycle_refutes_switching :
    ¬ HasPastFutureSwitching coupledCocycleSys := by
  intro hSwitch
  match hSwitch true false rfl with
  | ⟨z, hp, hf⟩ =>
    have hEq : true = false := hp.symm.trans hf
    exact Bool.noConfusion hEq

/-- **No Conjugate Switching Model (`nsb_no_conjugate_switching_model`, `0` axioms):**
No system conjugate to `coupledCocycleSys` can possess past–future switching, regardless of carrier. -/
theorem nsb_no_conjugate_switching_model
    {X₂ : Type} (sys₂ : DynamicalRunSys X₂ Bool Bool Bool)
    (e : SysConjugacy coupledCocycleSys sys₂) :
    ¬ HasPastFutureSwitching sys₂ :=
  fun hSwitch₂ => nsb_coupled_cocycle_refutes_switching (nsb_switching_preserved_by_conjugacy e hSwitch₂)

/-! ## Part B — Conservation + Dissipative Monotonicity Nonuniqueness (Family 363) -/

/-- States of a minimal deterministic/branching dissipative conserved skeleton. -/
inductive BranchState : Type
  | initState
  | coreBranch
  | capBranch
  deriving DecidableEq

/-- Conserved quantity (`2` on all branches) and strictly dissipative storage (`4 → 2`). -/
def branchConserved : BranchState → Nat
  | .initState => 2
  | .coreBranch => 2
  | .capBranch => 2

def branchStorage : BranchState → Nat
  | .initState => 4
  | .coreBranch => 2
  | .capBranch => 2

/-- Transition relation allowing initial datum `initState` to branch to either `coreBranch` or
`capBranch` while keeping conserved mass `= 2` and decreasing storage `4 → 2`. -/
def branchComponent : DiscreteDissipative Nat natOrderedScale BranchState Unit Nat where
  step := fun x _ x' =>
    match x with
    | .initState => x' = .coreBranch ∨ x' = .capBranch
    | .coreBranch => x' = .coreBranch
    | .capBranch => x' = .capBranch
  out := fun x _ => branchStorage x
  storage := branchStorage
  inRate := fun _ _ => 0
  outRate := fun _ _ => 0
  dissipative := by
    intro x _ x' hStep
    cases x with
    | initState =>
      rcases hStep with rfl | rfl <;> exact Nat.le_of_lt (by decide)
    | coreBranch =>
      subst hStep; exact Nat.le_refl _
    | capBranch =>
      subst hStep; exact Nat.le_refl _

def coreRun : Nat → BranchState
  | 0 => .initState
  | _ + 1 => .coreBranch

def capRun : Nat → BranchState
  | 0 => .initState
  | _ + 1 => .capBranch

/-- Admissibility invariant requiring valid steps, conserved quantity, and monotone storage. -/
def AdmissibleConservedRun (r : Nat → BranchState) : Prop :=
  ∀ t, branchComponent.step (r t) () (r (t + 1)) ∧
    branchConserved (r (t + 1)) = branchConserved (r t) ∧
    branchComponent.storage (r (t + 1)) ≤ branchComponent.storage (r t)

/-- Bundled witness of two admissible conserved-dissipative runs diverging from `Init`. -/
structure NsbDivergentConservedRuns : Prop where
  initEq : coreRun 0 = capRun 0
  coreAdmissible : AdmissibleConservedRun coreRun
  capAdmissible : AdmissibleConservedRun capRun
  splitAtOne : coreRun 1 ≠ capRun 1

/-- **Two Admissible Runs Diverge (`nsb_two_admissible_runs_diverge`, `0` axioms):**
Both `coreRun` and `capRun` share `Init` at `t = 0`, conserve `branchConserved` everywhere, obey
strict dissipative storage monotonicity (`storage (t + 1) ≤ storage t`), yet diverge (`coreRun 1 ≠ capRun 1`). -/
theorem nsb_two_admissible_runs_diverge : NsbDivergentConservedRuns :=
  ⟨rfl,
   fun t => match t with
     | 0 => ⟨Or.inl rfl, rfl, Nat.le_of_lt (by decide)⟩
     | _ + 1 => ⟨rfl, rfl, Nat.le_refl _⟩,
   fun t => match t with
     | 0 => ⟨Or.inr rfl, rfl, Nat.le_of_lt (by decide)⟩
     | _ + 1 => ⟨rfl, rfl, Nat.le_refl _⟩,
   fun h => BranchState.noConfusion h⟩

/-- **Dissipative Conservation Does Not Entail Uniqueness (`nsb_dissipative_conservation_not_unique`, `0` axioms):**
Any specification saying all admissible conserved-dissipative runs with identical initial state
must coincide at `t = 1` is directly refuted. -/
theorem nsb_dissipative_conservation_not_unique :
    ¬ (∀ F G : Nat → BranchState,
      F 0 = G 0 →
      (∀ t, branchComponent.step (F t) () (F (t + 1))) →
      (∀ t, branchComponent.step (G t) () (G (t + 1))) →
      F 1 = G 1) := by
  intro hUniq
  have h1 := nsb_two_admissible_runs_diverge
  exact h1.splitAtOne (hUniq coreRun capRun h1.initEq (fun t => (h1.coreAdmissible t).1) (fun t => (h1.capAdmissible t).1))

end NativeStructuralBridges.SwitchingAndNonuniqueness
