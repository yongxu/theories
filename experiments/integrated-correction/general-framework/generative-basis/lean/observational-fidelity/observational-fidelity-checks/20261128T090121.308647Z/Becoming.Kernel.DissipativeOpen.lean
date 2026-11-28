import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal

/-!
# Core Kernel I — `0`-Axiom Discrete Ordered-Monoid Dissipative Open Systems (`Becoming.Kernel.DissipativeOpen`)

AI-written (Core Kernel I, 28 November 2026). Pure `0`-axiom, `Init`-only discrete dissipative
open-systems engine depending only on `Becoming.Prelude`, `Becoming.CoreHelpers`, `GenerativeCore`,
and `Becoming.Kernel.Modal` (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorry`, `0` warnings).

Formalizes:
1. **Carrier-Polymorphic Ordered Additive Scales (`OrderedScale`, `natOrderedScale`, `RightCancellative`):**
   Matches `Becoming.Viability.OrderedScale` field-for-field so `L0` (`Nat`) and `L2/L3` (`ℝ`, `NNReal`)
   share one additive order nucleus without requiring subtraction or negatives.
2. **Paired-Additive Discrete Dissipative Components (`DiscreteDissipative`):**
   Relational transition `step : X → U → X → Prop`, output `out : X → U → Y`, `storage : X → V`,
   `draw : U → Y → V`, and `supply : U → Y → V` obeying
   `M.le (M.add (storage x') (supply u (out x u))) (M.add (storage x) (draw u (out x u)))`.
   Under neutrality `draw ≤ supply` and right cancellation (`neutral_pair_invariant`), sublevels
   `{x | M.le (storage x) R}` are closed under allowed steps (`Modal.Closed`), yield `0`-axiom
   `Modal.Gfp` viability certificates (`neutral_pair_gfp_viability`), preserve storage monotonically
   along traces (`storage_trace_le`), and telescope over stretches (`nat_stretch_balance`).
3. **2-Component Discrete Cyclic Interconnection (`coupledPair`, `weightedCoupledPair`,
   `cyclic_pair_dissipative_invariant`):**
   Composes two `Nat` dissipative components under an arbitrary cyclic feedback coupling predicate
   `Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop`: whenever `draw₁ + draw₂ ≤ supply₁ + supply₂` on
   `Allowed` pairs, `storage₁ + storage₂ ≤ R` is `Modal.Closed`, certifies eternal `Modal.Gfp`
   viability, and persists across every finite trace, accompanied by a non-vacuous alternating-load
   feedback witness (`cyclic_pair_nonvacuous_witness`).
-/

namespace Becoming.Kernel.DissipativeOpen

open Becoming
open Generative
open Becoming.Kernel.Modal

universe u v w z v₂ w₂ z₂

/-! ## 1. Preordered Additive Scales -/

/-- Preordered additive scale (`0` axioms; instantiated by `Nat` in `L0` and `ℝ`/`NNReal` in `L2/L3`). -/
structure OrderedScale (V : Type u) where
  zero : V
  add : V → V → V
  le : V → V → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c : V}, le a b → le b c → le a c
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_le_add : ∀ {a b c d : V}, le a b → le c d → le (add a c) (add b d)

/-- Canonical `Nat` ordered additive scale (`0` axioms). -/
def natOrderedScale : OrderedScale Nat where
  zero := 0
  add := Nat.add
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := @Nat.le_trans
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_le_add := @Nat.add_le_add

/-- Right order-cancellation on an `OrderedScale` (avoids needing subtraction or negatives). -/
def RightCancellative {V : Type u} (M : OrderedScale V) : Prop :=
  ∀ {a b c : V}, M.le (M.add a c) (M.add b c) → M.le a b

/-- `natOrderedScale` is right-cancellative (`0` axioms via `Becoming.le_of_add_le_add_right`). -/
theorem natOrderedScale_rightCancellative : RightCancellative natOrderedScale :=
  fun {_ _ c} h => le_of_add_le_add_right c h

/-! ## 2. Discrete Ordered-Monoid Dissipative Open Systems -/

/-- Discrete-time relational dissipative open system over an `OrderedScale V` in paired-additive
form (requiring neither subtraction nor negative numbers). -/
structure DiscreteDissipative (V : Type u) (M : OrderedScale V)
    (X : Type v) (U : Type w) (Y : Type z) where
  step : X → U → X → Prop
  out : X → U → Y
  storage : X → V
  draw : U → Y → V
  supply : U → Y → V
  dissipative : ∀ x u x', step x u x' →
    M.le (M.add (storage x') (supply u (out x u))) (M.add (storage x) (draw u (out x u)))

/-- Build a `DiscreteDissipative` component from a deterministic state transition `next : X → U → X`. -/
def DiscreteDissipative.ofDet {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (next : X → U → X) (out : X → U → Y)
    (storage : X → V) (draw supply : U → Y → V)
    (hDiss : ∀ x u, M.le (M.add (storage (next x u)) (supply u (out x u)))
      (M.add (storage x) (draw u (out x u)))) :
    DiscreteDissipative V M X U Y where
  step := fun x u x' => x' = next x u
  out := out
  storage := storage
  draw := draw
  supply := supply
  dissipative := fun x u x' hStep => by
    subst hStep
    exact hDiss x u

/-- Process obtained by restricting a dissipative component to an allowed state-input coupling `Allowed`. -/
def DiscreteDissipative.toProcess {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop) : Process X U :=
  ⟨fun x u x' => Allowed x u ∧ D.step x u x'⟩

/-- Unlabeled step relation of `D.toProcess Allowed`. -/
def DiscreteDissipative.allowedStepRel {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop) : X → X → Prop :=
  procStepRel (D.toProcess Allowed)

/-- Storage sublevel `{x | M.le (D.storage x) R}`. -/
def DiscreteDissipative.sublevel {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (R : V) (x : X) : Prop :=
  M.le (D.storage x) R

/-- Single-step storage non-increase under paired neutrality (`draw ≤ supply`) and right cancellation. -/
theorem DiscreteDissipative.storage_step_le {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop}
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.draw u (D.out x u)) (D.supply u (D.out x u)))
    {x x' : X} {u : U} (hStep : (D.toProcess Allowed).step x u x') :
    M.le (D.storage x') (D.storage x) :=
  hCancel (M.le_trans (D.dissipative x u x' hStep.2)
    (M.add_le_add (M.le_refl (D.storage x)) (hNeutral x u hStep.1)))

/-- Multi-step storage non-increase along any finite `Generative.Trace` under paired neutrality. -/
theorem DiscreteDissipative.storage_trace_le {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop}
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.draw u (D.out x u)) (D.supply u (D.out x u))) :
    ∀ {x x' : X} {us : List U},
      Trace (D.toProcess Allowed) x us x' → M.le (D.storage x') (D.storage x)
  | _, _, [], .nil _ => M.le_refl _
  | _, _, _ :: _, .cons hStep rest =>
    M.le_trans (D.storage_trace_le hCancel hNeutral rest)
      (D.storage_step_le hCancel hNeutral hStep)

/-- **Neutral-Pair Sublevel Closure (`neutral_pair_invariant`, `0` axioms):**
Whenever every allowed input obeys `draw ≤ supply` over a right-cancellative `OrderedScale`, every
sublevel `{x | M.le (D.storage x) R}` is `Modal.Closed` under allowed steps. -/
theorem neutral_pair_invariant {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop} (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.draw u (D.out x u)) (D.supply u (D.out x u))) :
    Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
  fun _ hx _ ⟨_, hStep⟩ => M.le_trans (D.storage_step_le hCancel hNeutral hStep) hx

/-- Under paired neutrality, any sublevel lying inside `guard` is a `Modal.PostFixed` certificate
for `guardBoxOp (D.allowedStepRel Allowed) guard`. -/
theorem neutral_pair_postFixed {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop}
    {guard : X → Prop} (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.draw u (D.out x u)) (D.supply u (D.out x u)))
    (hSound : ∀ x, D.sublevel R x → guard x) :
    PostFixed (guardBoxOp (D.allowedStepRel Allowed) guard) (D.sublevel R) :=
  (postFixed_guardBoxOp_iff (D.allowedStepRel Allowed) guard (D.sublevel R)).mpr
    ⟨hSound, neutral_pair_invariant D R hCancel hNeutral⟩

/-- **Neutral-Pair `Gfp` Viability Certificate (`neutral_pair_gfp_viability`, `0` axioms):**
Every initial state in `{x | M.le (D.storage x) R}` belongs to `Modal.Gfp` for `guard`, and hence
every reachable state along `D.toProcess Allowed` satisfies `guard`. -/
theorem neutral_pair_gfp_viability {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop}
    {guard : X → Prop} (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.draw u (D.out x u)) (D.supply u (D.out x u)))
    (hSound : ∀ x, D.sublevel R x → guard x)
    {x : X} (hx : D.sublevel R x) :
    Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x ∧
    (∀ x', (∃ us, Trace (D.toProcess Allowed) x us x') → guard x') :=
  have hGfp : Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x :=
    gfp_greatest (neutral_pair_postFixed D R hCancel hNeutral hSound) x hx
  ⟨hGfp, (gfp_step_viability (D.toProcess Allowed) guard x).mp hGfp⟩

/-- `Nat`-specialized neutral-pair invariance (discharges cancellation via `natOrderedScale_rightCancellative`). -/
theorem nat_neutral_pair_invariant {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y) {Allowed : X → U → Prop} (R : Nat)
    (hNeutral : ∀ x u, Allowed x u → D.draw u (D.out x u) ≤ D.supply u (D.out x u)) :
    Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
  neutral_pair_invariant D R natOrderedScale_rightCancellative hNeutral

/-- `Nat`-specialized stretch balance along any trajectory (`0`-axiom corollary of `Becoming.le_over_stretch`). -/
theorem nat_stretch_balance {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (x : Nat → X) (u : Nat → U)
    (hRun : ∀ t, D.step (x t) (u t) (x (t + 1))) (S n : Nat) :
    D.storage (x (S + n)) + total (steps S n) (fun t => D.supply (u t) (D.out (x t) (u t))) ≤
      D.storage (x S) + total (steps S n) (fun t => D.draw (u t) (D.out (x t) (u t))) :=
  le_over_stretch (q := fun t => D.storage (x t))
    (x := fun t => D.supply (u t) (D.out (x t) (u t)))
    (y := fun t => D.draw (u t) (D.out (x t) (u t)))
    (fun t => D.dissipative (x t) (u t) (x (t + 1)) (hRun t)) S n

/-! ## 3. Two-Component Discrete Cyclic Interconnection on `Nat` -/

/-- Parallel/cyclic composition of two `Nat` discrete dissipative open components with summed storage,
draw, and supply rates. Feedback wiring enters via `Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop`. -/
def coupledPair {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂) :
    DiscreteDissipative Nat natOrderedScale (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) where
  step p u p' := D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
  out p u := (D₁.out p.1 u.1, D₂.out p.2 u.2)
  storage p := D₁.storage p.1 + D₂.storage p.2
  draw u y := D₁.draw u.1 y.1 + D₂.draw u.2 y.2
  supply u y := D₁.supply u.1 y.1 + D₂.supply u.2 y.2
  dissipative p u p' hStep :=
    have h1 := D₁.dissipative p.1 u.1 p'.1 hStep.1
    have h2 := D₂.dissipative p.2 u.2 p'.2 hStep.2
    Nat.le_trans
      (Nat.le_of_eq (Nat.add_add_add_comm (D₁.storage p'.1) (D₂.storage p'.2)
        (D₁.supply u.1 (D₁.out p.1 u.1)) (D₂.supply u.2 (D₂.out p.2 u.2))))
      (Nat.le_trans (Nat.add_le_add h1 h2)
        (Nat.le_of_eq (Nat.add_add_add_comm (D₁.storage p.1) (D₁.draw u.1 (D₁.out p.1 u.1))
          (D₂.storage p.2) (D₂.draw u.2 (D₂.out p.2 u.2)))))

/-- Weighted two-component discrete dissipative composition on `Nat` with non-negative weights `w₁, w₂`. -/
def weightedCoupledPair {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (w₁ w₂ : Nat)
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂) :
    DiscreteDissipative Nat natOrderedScale (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) where
  step p u p' := D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
  out p u := (D₁.out p.1 u.1, D₂.out p.2 u.2)
  storage p := w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2
  draw u y := w₁ * D₁.draw u.1 y.1 + w₂ * D₂.draw u.2 y.2
  supply u y := w₁ * D₁.supply u.1 y.1 + w₂ * D₂.supply u.2 y.2
  dissipative p u p' hStep :=
    have h1 := Nat.mul_le_mul_left w₁ (D₁.dissipative p.1 u.1 p'.1 hStep.1)
    have h2 := Nat.mul_le_mul_left w₂ (D₂.dissipative p.2 u.2 p'.2 hStep.2)
    have h1' : w₁ * D₁.storage p'.1 + w₁ * D₁.supply u.1 (D₁.out p.1 u.1) ≤
        w₁ * D₁.storage p.1 + w₁ * D₁.draw u.1 (D₁.out p.1 u.1) :=
      CoreHelpers.mul_add_nat w₁ _ _ ▸ CoreHelpers.mul_add_nat w₁ _ _ ▸ h1
    have h2' : w₂ * D₂.storage p'.2 + w₂ * D₂.supply u.2 (D₂.out p.2 u.2) ≤
        w₂ * D₂.storage p.2 + w₂ * D₂.draw u.2 (D₂.out p.2 u.2) :=
      CoreHelpers.mul_add_nat w₂ _ _ ▸ CoreHelpers.mul_add_nat w₂ _ _ ▸ h2
    Nat.le_trans
      (Nat.le_of_eq (Nat.add_add_add_comm (w₁ * D₁.storage p'.1) (w₂ * D₂.storage p'.2)
        (w₁ * D₁.supply u.1 (D₁.out p.1 u.1)) (w₂ * D₂.supply u.2 (D₂.out p.2 u.2))))
      (Nat.le_trans (Nat.add_le_add h1' h2')
        (Nat.le_of_eq (Nat.add_add_add_comm (w₁ * D₁.storage p.1) (w₁ * D₁.draw u.1 (D₁.out p.1 u.1))
          (w₂ * D₂.storage p.2) (w₂ * D₂.draw u.2 (D₂.out p.2 u.2)))))

/-- **2-Component Discrete Cyclic Interconnection Invariance (`cyclic_pair_dissipative_invariant`, `0` axioms):**
Under any cyclic coupling `Allowed` whose aggregate draw never exceeds aggregate supply
(`draw₁ + draw₂ ≤ supply₁ + supply₂`), the joint storage sublevel `storage₁ + storage₂ ≤ R` is
(1) `Modal.Closed` under joint steps, (2) certified by `Modal.Gfp` for every initial pair inside the
sublevel, and (3) preserved along every finite joint `Generative.Trace`. -/
theorem cyclic_pair_dissipative_invariant {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      D₁.draw u₁ (D₁.out x₁ u₁) + D₂.draw u₂ (D₂.out x₂ u₂) ≤
      D₁.supply u₁ (D₁.out x₁ u₁) + D₂.supply u₂ (D₂.out x₂ u₂)) :
    Closed ((coupledPair D₁ D₂).allowedStepRel Allowed) (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R) ∧
    (∀ x₁ x₂, D₁.storage x₁ + D₂.storage x₂ ≤ R →
      Gfp (guardBoxOp ((coupledPair D₁ D₂).allowedStepRel Allowed)
            (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R)) (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, D₁.storage x₁ + D₂.storage x₂ ≤ R →
      Trace ((coupledPair D₁ D₂).toProcess Allowed) (x₁, x₂) us (x₁', x₂') →
      D₁.storage x₁' + D₂.storage x₂' ≤ R) :=
  have hNeu : ∀ p u, Allowed p u →
      (coupledPair D₁ D₂).draw u ((coupledPair D₁ D₂).out p u) ≤
      (coupledPair D₁ D₂).supply u ((coupledPair D₁ D₂).out p u) :=
    fun p u hAllow => hCyclicNeutral p.1 p.2 u.1 u.2 hAllow
  ⟨nat_neutral_pair_invariant (coupledPair D₁ D₂) R hNeu,
   fun x₁ x₂ hSub =>
     (neutral_pair_gfp_viability (coupledPair D₁ D₂) R natOrderedScale_rightCancellative
       hNeu (fun _ h => h) (x := (x₁, x₂)) hSub).1,
   fun x₁ x₂ x₁' x₂' us hSub hTr =>
     (neutral_pair_gfp_viability (coupledPair D₁ D₂) R natOrderedScale_rightCancellative
       hNeu (fun _ h => h) (x := (x₁, x₂)) hSub).2 (x₁', x₂') ⟨us, hTr⟩⟩

/-- Weighted 2-component cyclic interconnection invariance on `Nat` (`0` axioms). -/
theorem weighted_cyclic_pair_dissipative_invariant {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (w₁ w₂ : Nat)
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      w₁ * D₁.draw u₁ (D₁.out x₁ u₁) + w₂ * D₂.draw u₂ (D₂.out x₂ u₂) ≤
      w₁ * D₁.supply u₁ (D₁.out x₁ u₁) + w₂ * D₂.supply u₂ (D₂.out x₂ u₂)) :
    Closed ((weightedCoupledPair w₁ w₂ D₁ D₂).allowedStepRel Allowed)
      (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R) :=
  nat_neutral_pair_invariant (weightedCoupledPair w₁ w₂ D₁ D₂) R
    (fun p u hAllow => hCyclicNeutral p.1 p.2 u.1 u.2 hAllow)

/-! ## 4. Non-Vacuous Symmetric Feedback Witness -/

/-- Simple unit-buffer component: input `(inflow, outflow)` updates `x` to `x + inflow - outflow`
when `outflow ≤ x + inflow`, obeying exact paired-additive dissipativity. -/
def natBufferComponent : DiscreteDissipative Nat natOrderedScale Nat (Nat × Nat) Nat where
  step x u x' := x' + u.2 = x + u.1
  out x _ := x
  storage x := x
  draw u _ := u.1
  supply u _ := u.2
  dissipative _ _ _ hStep := Nat.le_of_eq hStep

/-- Symmetric transfer coupling: component 1 sends `k` units to component 2 while component 2 sends
`m` units to component 1 (`u₁ = (m, k)`, `u₂ = (k, m)`): when `m ≠ k`, exactly one component
violates the one-sided condition `draw ≤ supply`, yet the cyclic pair satisfies exact neutrality
`draw₁ + draw₂ ≤ supply₁ + supply₂`. -/
def symmetricTransferAllowed : (Nat × Nat) → ((Nat × Nat) × (Nat × Nat)) → Prop :=
  fun _ u => u.1.1 = u.2.2 ∧ u.1.2 = u.2.1

/-- Non-vacuous witness: under `symmetricTransferAllowed`, a single step can strictly raise one
component's storage (so component 1 alone is NOT neutral), yet `cyclic_pair_dissipative_invariant`
certifies eternal `Gfp` invariance of `x₁ + x₂ ≤ R` with an explicit reachable nontrivial step. -/
theorem cyclic_pair_nonvacuous_witness (R : Nat) :
    let P := (coupledPair natBufferComponent natBufferComponent).toProcess symmetricTransferAllowed
    (∃ u, symmetricTransferAllowed (0, 1) u ∧
      natBufferComponent.supply u.1 (natBufferComponent.out 0 u.1) <
      natBufferComponent.draw u.1 (natBufferComponent.out 0 u.1)) ∧
    P.step (0, 1) ((1, 0), (0, 1)) (1, 0) ∧
    (∀ x₁ x₂, x₁ + x₂ ≤ R →
      Gfp (guardBoxOp ((coupledPair natBufferComponent natBufferComponent).allowedStepRel symmetricTransferAllowed)
            (fun p => p.1 + p.2 ≤ R)) (x₁, x₂)) :=
  have hNeutral : ∀ x₁ x₂ u₁ u₂, symmetricTransferAllowed (x₁, x₂) (u₁, u₂) →
      natBufferComponent.draw u₁ (natBufferComponent.out x₁ u₁) +
        natBufferComponent.draw u₂ (natBufferComponent.out x₂ u₂) ≤
      natBufferComponent.supply u₁ (natBufferComponent.out x₁ u₁) +
        natBufferComponent.supply u₂ (natBufferComponent.out x₂ u₂) :=
    fun _ _ _ _ ⟨h1, h2⟩ =>
      Nat.le_of_eq ((Naturals.add_congr h1 h2.symm).trans (Nat.add_comm _ _))
  ⟨⟨((1, 0), (0, 1)), ⟨rfl, rfl⟩, Nat.zero_lt_one⟩,
   ⟨⟨rfl, rfl⟩, rfl, rfl⟩,
   (cyclic_pair_dissipative_invariant natBufferComponent natBufferComponent
      symmetricTransferAllowed R hNeutral).2.1⟩

end Becoming.Kernel.DissipativeOpen
