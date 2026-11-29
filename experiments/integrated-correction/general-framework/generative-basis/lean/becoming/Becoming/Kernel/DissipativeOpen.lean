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
   `Becoming.Viability.OrderedScale` abbreviates this structure, so `L0` (`Nat`) and `L2/L3` (`ℝ`, `NNReal`)
   share one additive order nucleus without requiring subtraction or negatives.
2. **Paired-Additive Discrete Dissipative Components (`DiscreteDissipative`):**
   Relational transition `step : X → U → X → Prop`, output `out : X → U → Y`, `storage : X → V`,
   `draw : U → Y → V`, and `supply : U → Y → V` obeying
   `M.le (M.add (storage x') (supply u (out x u))) (M.add (storage x) (draw u (out x u)))`.
   Under neutrality `draw ≤ supply` and right cancellation (`neutral_pair_invariant`), sublevels
   `{x | M.le (storage x) R}` are closed under allowed steps (`Modal.Closed`), yield `0`-axiom
   `Modal.Gfp` viability certificates (`neutral_pair_gfp_viability`), preserve storage monotonically
   along traces (`storage_trace_le`), and telescope over stretches (`nat_stretch_balance`).
   Over a scale with four-term interchange (`Interchange`), any trace pools its paired
   inequalities: the storage at the end with the pooled lower supplies is at most the storage at
   the start with the pooled upper draws (`DiscreteDissipative.trace_paired_le`, no cancellation);
   `Becoming.Stock.trace_balance` is its case on `natEqScale` and `Becoming.Stock.trace_falls` its
   case on `natOrderedScale`. A weight (`Weight`, a monotone additive self-map) rescales a
   component to a component (`DiscreteDissipative.weighted`).
3. **Networks (`Network`, `Network.pooled_le`, `Network.pooled`, `Network.neutral_of_links`):**
   A list of nodes each keeping its own paired inequality across a joint step pools, over an
   interchange scale, to one paired inequality (`Network.pooled_le`, by
   `OrderedScale.sum_paired_le`), so a network is one dissipative component (`Network.pooled`)
   and every law of section 2 applies to it. Where each node draws at most what its image under a
   permutation of the nodes supplies, the pool is neutral (`Network.neutral_of_links`).
4. **2-Component Discrete Cyclic Interconnection (`coupledPair`, `weightedCoupledPair`,
   `cyclic_pair_dissipative_invariant`):**
   `coupledPair`'s dissipativity is the two-node case of `Network.pooled_le` (`pairNetwork`,
   `coupledPair_le`), and `weightedCoupledPair` is `coupledPair` of components rescaled by
   `natWeight`.
   Composes two `Nat` dissipative components under an arbitrary cyclic feedback coupling predicate
   `Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop`: whenever `draw₁ + draw₂ ≤ supply₁ + supply₂` on
   `Allowed` pairs, `storage₁ + storage₂ ≤ R` is `Modal.Closed`, certifies eternal `Modal.Gfp`
   viability, and persists across every finite trace, accompanied by a non-vacuous alternating-load
   feedback witness (`cyclic_pair_nonvacuous_witness`, its neutrality from
   `Network.neutral_of_links` at the swap on `Bool`). A three-node ring of unit buffers with weights
   `1, 2, 4` (`ring_network_witness`) has a node that draws more than it supplies, a weighted pool
   that stays or falls, an unweighted sublevel that is not closed, and a `Gfp` certificate from
   the pooled component.
-/

namespace Becoming.Kernel.DissipativeOpen

open Becoming
open Generative
open Becoming.Kernel.Modal

universe u v w z v₂ w₂ z₂ q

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

/-- Four-term interchange of the scale's `add`. With the two unit laws it gives associativity and
commutativity. A property, not a field: `OrderedScale` keeps its fields. -/
def Interchange {V : Type u} (M : OrderedScale V) : Prop :=
  ∀ a b c d : V, M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d)

theorem natOrderedScale_interchange : Interchange natOrderedScale := Nat.add_add_add_comm

theorem OrderedScale.le_of_eq {V : Type u} (M : OrderedScale V) {a b : V} (h : a = b) : M.le a b :=
  Eq.subst (motive := fun x => M.le a x) h (M.le_refl a)

theorem OrderedScale.add_assoc_of_interchange {V : Type u} (M : OrderedScale V)
    (hI : Interchange M) (a b c : V) : M.add (M.add a b) c = M.add a (M.add b c) :=
  (congrArg (M.add (M.add a b)) (M.zero_add c).symm).trans
    ((hI a b M.zero c).trans (congrArg (fun t => M.add t (M.add b c)) (M.add_zero a)))

theorem OrderedScale.add_left_comm_of_interchange {V : Type u} (M : OrderedScale V)
    (hI : Interchange M) (a b c : V) : M.add a (M.add b c) = M.add b (M.add a c) :=
  (congrArg (fun t => M.add t (M.add b c)) (M.zero_add a).symm).trans
    ((hI M.zero a b c).trans (congrArg (fun t => M.add t (M.add a c)) (M.zero_add b)))

/-- `Nat` with equality as its order: an exact balance is the paired inequality over this scale. -/
def natEqScale : OrderedScale Nat where
  zero := 0
  add := Nat.add
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun h₁ h₂ => h₁.trans h₂
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_le_add := fun h₁ h₂ => Naturals.add_congr h₁ h₂

theorem natEqScale_interchange : Interchange natEqScale := natOrderedScale_interchange

/-! ### Pools over a list of nodes -/

/-- The pool of `f` over a list of nodes, by the scale's `zero` and `add`. -/
def OrderedScale.sum {V : Type u} (M : OrderedScale V) {ι : Type q} : List ι → (ι → V) → V
  | [], _ => M.zero
  | j :: l, f => M.add (f j) (OrderedScale.sum M l f)

/-- Pools keep the order node by node. -/
theorem OrderedScale.sum_le {V : Type u} (M : OrderedScale V) {ι : Type q} (a b : ι → V) :
    ∀ l : List ι, (∀ j, j ∈ l → M.le (a j) (b j)) → M.le (M.sum l a) (M.sum l b)
  | [], _ => M.le_refl M.zero
  | j :: l, h => M.add_le_add (h j (.head l)) (M.sum_le a b l fun k mem => h k (.tail j mem))

/-- Over an interchange scale, the pool of a node-wise sum is the sum of the pools. -/
theorem OrderedScale.sum_add {V : Type u} (M : OrderedScale V) (hI : Interchange M) {ι : Type q}
    (a b : ι → V) :
    ∀ l : List ι, M.sum l (fun j => M.add (a j) (b j)) = M.add (M.sum l a) (M.sum l b)
  | [] => (M.zero_add M.zero).symm
  | j :: l => (congrArg (M.add (M.add (a j) (b j))) (M.sum_add hI a b l)).trans
      (hI (a j) (b j) (M.sum l a) (M.sum l b))

/-- If every node of a list satisfies `a j + b j ≤ c j + d j`, so do the pools. Uses interchange;
no cancellation, any list. -/
theorem OrderedScale.sum_paired_le {V : Type u} (M : OrderedScale V) (hI : Interchange M)
    {ι : Type q} (a b c d : ι → V) (l : List ι)
    (h : ∀ j, j ∈ l → M.le (M.add (a j) (b j)) (M.add (c j) (d j))) :
    M.le (M.add (M.sum l a) (M.sum l b)) (M.add (M.sum l c) (M.sum l d)) :=
  M.le_trans (M.le_of_eq (M.sum_add hI a b l).symm)
    (M.le_trans (M.sum_le (fun j => M.add (a j) (b j)) (fun j => M.add (c j) (d j)) l h)
      (M.le_of_eq (M.sum_add hI c d l)))

/-- On `Nat`, a scale with `0` and `+` pools as the Prelude's `total`. -/
theorem OrderedScale.sum_eq_total (M : OrderedScale Nat) (hz : M.zero = 0)
    (ha : ∀ a b : Nat, M.add a b = a + b) {α : Type} (q : α → Nat) :
    ∀ l : List α, M.sum l q = total l q
  | [] => hz
  | j :: l => (ha (q j) (M.sum l q)).trans (congrArg (q j + ·) (M.sum_eq_total hz ha q l))

/-- Pooling over a mapped list is pooling the composed function. -/
theorem OrderedScale.sum_map {V : Type u} (M : OrderedScale V) {ι : Type q} (σ : ι → ι)
    (f : ι → V) : ∀ l : List ι, M.sum (l.map σ) f = M.sum l (fun j => f (σ j))
  | [] => rfl
  | j :: l => congrArg (M.add (f (σ j))) (M.sum_map σ f l)

/-- Over an interchange scale, pools over permuted lists agree. -/
theorem OrderedScale.sum_perm {V : Type u} (M : OrderedScale V) (hI : Interchange M) {ι : Type q}
    (f : ι → V) : ∀ {l₁ l₂ : List ι}, l₁.Perm l₂ → M.sum l₁ f = M.sum l₂ f
  | _, _, .nil => rfl
  | _, _, .cons x h => congrArg (M.add (f x)) (M.sum_perm hI f h)
  | _, _, .swap x y l => M.add_left_comm_of_interchange hI (f y) (f x) (M.sum l f)
  | _, _, .trans h₁ h₂ => (M.sum_perm hI f h₁).trans (M.sum_perm hI f h₂)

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

/-- A weight on a scale: a monotone additive self-map. No multiplication on `V` is assumed. -/
structure Weight {V : Type u} (M : OrderedScale V) where
  map : V → V
  mono : ∀ {a b : V}, M.le a b → M.le (map a) (map b)
  map_add : ∀ a b : V, map (M.add a b) = M.add (map a) (map b)

/-- A component with storage, draw and supply rescaled by a weight is again dissipative. -/
def DiscreteDissipative.weighted {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (φ : Weight M) : DiscreteDissipative V M X U Y where
  step := D.step
  out := D.out
  storage := fun x => φ.map (D.storage x)
  draw := fun u y => φ.map (D.draw u y)
  supply := fun u y => φ.map (D.supply u y)
  dissipative := fun x u x' h =>
    M.le_trans (M.le_of_eq (φ.map_add _ _).symm)
      (M.le_trans (φ.mono (D.dissipative x u x' h)) (M.le_of_eq (φ.map_add _ _)))

/-- Multiplication by a whole number as a weight on `natOrderedScale`. -/
def natWeight (w : Nat) : Weight natOrderedScale where
  map := fun a => w * a
  mono := fun h => Nat.mul_le_mul_left w h
  map_add := fun a b => CoreHelpers.mul_add_nat w a b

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

/-- Along any trace whose steps are steps of `D`, with `s u` at most the supply and the draw at
most `d u` at each step: the storage at the end with the pooled `s` is at most the storage at the
start with the pooled `d`. Uses interchange; no cancellation. -/
theorem DiscreteDissipative.trace_paired_le {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : Interchange M) {P : Process X U} (s d : U → V)
    (hStep : ∀ x u x', P.step x u x' → D.step x u x')
    (hs : ∀ x u x', P.step x u x' → M.le (s u) (D.supply u (D.out x u)))
    (hd : ∀ x u x', P.step x u x' → M.le (D.draw u (D.out x u)) (d u)) :
    ∀ {x x' : X} {us : List U}, Trace P x us x' →
      M.le (M.add (D.storage x') (M.sum us s)) (M.add (D.storage x) (M.sum us d))
  | _, _, [], .nil _ => M.le_refl _
  | x, x', u :: us, @Trace.cons _ _ _ _ m _ _ _ st rest =>
    have e1 : M.le (M.add (D.storage m) (s u)) (M.add (D.storage x) (d u)) :=
      M.le_trans (M.add_le_add (M.le_refl _) (hs x u m st))
        (M.le_trans (D.dissipative x u m (hStep x u m st))
          (M.add_le_add (M.le_refl _) (hd x u m st)))
    have ih := D.trace_paired_le hI s d hStep hs hd rest
    M.le_trans (M.le_of_eq (M.add_left_comm_of_interchange hI (D.storage x') (s u) (M.sum us s)))
      (M.le_trans (M.add_le_add (M.le_refl (s u)) ih)
        (M.le_trans
          (M.le_of_eq ((M.add_left_comm_of_interchange hI (s u) (D.storage m) (M.sum us d)).trans
            (M.add_assoc_of_interchange hI (D.storage m) (s u) (M.sum us d)).symm))
          (M.le_trans (M.add_le_add e1 (M.le_refl (M.sum us d)))
            (M.le_of_eq (M.add_assoc_of_interchange hI (D.storage x) (d u) (M.sum us d))))))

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

/-! ## 3. Networks of components -/

/-- A joint step relation in which each listed node keeps its own paired inequality, read off the
joint state. Node state types are not indexed by `ι`. -/
structure Network (V : Type u) (M : OrderedScale V) (ι : Type q) (X : Type v) (U : Type w) where
  nodes : List ι
  step : X → U → X → Prop
  storage : ι → X → V
  draw : ι → X → U → V
  supply : ι → X → U → V
  dissipative : ∀ j, j ∈ nodes → ∀ x u x', step x u x' →
    M.le (M.add (storage j x') (supply j x u)) (M.add (storage j x) (draw j x u))

/-- The nodes' paired inequalities pool: over an interchange scale, the pooled storage after a joint
step with the pooled supply is at most the pooled storage before with the pooled draw. -/
theorem Network.pooled_le {V : Type u} {M : OrderedScale V} {ι : Type q} {X : Type v} {U : Type w}
    (N : Network V M ι X U) (hI : Interchange M) {x x' : X} {u : U} (h : N.step x u x') :
    M.le (M.add (M.sum N.nodes (fun j => N.storage j x')) (M.sum N.nodes (fun j => N.supply j x u)))
      (M.add (M.sum N.nodes (fun j => N.storage j x)) (M.sum N.nodes (fun j => N.draw j x u))) :=
  M.sum_paired_le hI (fun j => N.storage j x') (fun j => N.supply j x u)
    (fun j => N.storage j x) (fun j => N.draw j x u) N.nodes
    (fun j mem => N.dissipative j mem x u x' h)

/-- A network over an interchange scale is one dissipative component with pooled storage, draw and
supply; its output is the joint state. Every theorem of section 2 applies to it. -/
def Network.pooled {V : Type u} {M : OrderedScale V} {ι : Type q} {X : Type v} {U : Type w}
    (N : Network V M ι X U) (hI : Interchange M) : DiscreteDissipative V M X U X where
  step := N.step
  out := fun x _ => x
  storage := fun x => M.sum N.nodes (fun j => N.storage j x)
  draw := fun u x => M.sum N.nodes (fun j => N.draw j x u)
  supply := fun u x => M.sum N.nodes (fun j => N.supply j x u)
  dissipative := fun _ _ _ h => N.pooled_le hI h

/-- The network of a family of components, each rescaled by its weight; all nodes step together. -/
def Network.ofFamily {V : Type u} {M : OrderedScale V} {ι : Type q}
    {X : ι → Type v} {U : ι → Type w} {Y : ι → Type z}
    (nodes : List ι) (comp : ∀ j, DiscreteDissipative V M (X j) (U j) (Y j))
    (weight : ι → Weight M) :
    Network V M ι (∀ j, X j) (∀ j, U j) where
  nodes := nodes
  step := fun x u x' => ∀ j, (comp j).step (x j) (u j) (x' j)
  storage := fun j x => (weight j).map ((comp j).storage (x j))
  draw := fun j x u => (weight j).map ((comp j).draw (u j) ((comp j).out (x j) (u j)))
  supply := fun j x u => (weight j).map ((comp j).supply (u j) ((comp j).out (x j) (u j)))
  dissipative := fun j _ x u x' h =>
    ((comp j).weighted (weight j)).dissipative (x j) (u j) (x' j) (h j)

/-- If on every allowed joint step each node draws at most what the node `σ j` supplies, and `σ`
permutes the node list, the pooled draw is at most the pooled supply (over an interchange
scale). -/
theorem Network.neutral_of_links {V : Type u} {M : OrderedScale V} {ι : Type q} {X : Type v}
    {U : Type w} (N : Network V M ι X U) (hI : Interchange M) (σ : ι → ι)
    (hσ : (N.nodes.map σ).Perm N.nodes) {Allowed : X → U → Prop}
    (hLink : ∀ x u, Allowed x u → ∀ j, j ∈ N.nodes → M.le (N.draw j x u) (N.supply (σ j) x u)) :
    ∀ x u, Allowed x u →
      M.le (M.sum N.nodes (fun j => N.draw j x u)) (M.sum N.nodes (fun j => N.supply j x u)) :=
  fun x u hA =>
    M.le_trans
      (M.sum_le (fun j => N.draw j x u) (fun j => N.supply (σ j) x u) N.nodes (hLink x u hA))
      (M.le_of_eq ((M.sum_map σ (fun j => N.supply j x u) N.nodes).symm.trans
        (M.sum_perm hI (fun j => N.supply j x u) hσ)))

/-! ## 4. Two-Component Discrete Cyclic Interconnection on `Nat` -/

/-- Two components as a network on `Bool`, over any scale. -/
def pairNetwork {V : Type u} {M : OrderedScale V}
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z} {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁) (D₂ : DiscreteDissipative V M X₂ U₂ Y₂) :
    Network V M Bool (X₁ × X₂) (U₁ × U₂) where
  nodes := [false, true]
  step := fun p u p' => D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
  storage := fun b p => match b with
    | false => D₁.storage p.1
    | true => D₂.storage p.2
  draw := fun b p u => match b with
    | false => D₁.draw u.1 (D₁.out p.1 u.1)
    | true => D₂.draw u.2 (D₂.out p.2 u.2)
  supply := fun b p u => match b with
    | false => D₁.supply u.1 (D₁.out p.1 u.1)
    | true => D₂.supply u.2 (D₂.out p.2 u.2)
  dissipative := fun b _ => match b with
    | false => fun p u p' h => D₁.dissipative p.1 u.1 p'.1 h.1
    | true => fun p u p' h => D₂.dissipative p.2 u.2 p'.2 h.2

/-- The two-node case of `Network.pooled_le` on `Nat`. -/
theorem coupledPair_le {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    {p p' : X₁ × X₂} {u : U₁ × U₂} (h : D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2) :
    D₁.storage p'.1 + D₂.storage p'.2 +
        (D₁.supply u.1 (D₁.out p.1 u.1) + D₂.supply u.2 (D₂.out p.2 u.2)) ≤
      D₁.storage p.1 + D₂.storage p.2 +
        (D₁.draw u.1 (D₁.out p.1 u.1) + D₂.draw u.2 (D₂.out p.2 u.2)) :=
  (pairNetwork D₁ D₂).pooled_le natOrderedScale_interchange (x := p) (x' := p') (u := u) h

/-- Parallel/cyclic composition of two `Nat` discrete dissipative open components with summed storage,
draw, and supply rates. Feedback wiring enters via `Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop`.
Its dissipativity is the two-node case of `Network.pooled_le` (`coupledPair_le`). -/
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
  dissipative _ _ _ hStep := coupledPair_le D₁ D₂ hStep

/-- Weighted two-component discrete dissipative composition on `Nat` with non-negative weights `w₁, w₂`:
`coupledPair` of the two components rescaled by `natWeight w₁` and `natWeight w₂`. -/
def weightedCoupledPair {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (w₁ w₂ : Nat)
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂) :
    DiscreteDissipative Nat natOrderedScale (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) :=
  coupledPair (D₁.weighted (natWeight w₁)) (D₂.weighted (natWeight w₂))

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
  (cyclic_pair_dissipative_invariant (D₁.weighted (natWeight w₁)) (D₂.weighted (natWeight w₂))
    Allowed R hCyclicNeutral).1

/-! ## 5. Non-Vacuous Feedback Witnesses -/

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
    fun x₁ x₂ u₁ u₂ hA =>
      (pairNetwork natBufferComponent natBufferComponent).neutral_of_links
        natOrderedScale_interchange not (.swap false true []) (Allowed := symmetricTransferAllowed)
        (fun _ _ h j _ => match j with
          | false => Nat.le_of_eq h.1
          | true => Nat.le_of_eq h.2.symm)
        (x₁, x₂) (u₁, u₂) hA
  ⟨⟨((1, 0), (0, 1)), ⟨rfl, rfl⟩, Nat.zero_lt_one⟩,
   ⟨⟨rfl, rfl⟩, rfl, rfl⟩,
   (cyclic_pair_dissipative_invariant natBufferComponent natBufferComponent
      symmetricTransferAllowed R hNeutral).2.1⟩

/-- Three nodes. -/
inductive RingNode
  | a
  | b
  | c

/-- The value at each of the three nodes. -/
def RingNode.pick {α : Type} (x y z : α) : RingNode → α
  | .a => x
  | .b => y
  | .c => z

/-- The predecessor on the ring `a → b → c → a`. -/
def RingNode.pred : RingNode → RingNode
  | .a => .c
  | .b => .a
  | .c => .b

/-- The weights `1, 2, 4` of the ring's nodes. -/
def ringWeight : RingNode → Nat
  | .a => 1
  | .b => 2
  | .c => 4

/-- Three unit buffers on a ring, rescaled by `ringWeight`. -/
def ringNetwork : Network Nat natOrderedScale RingNode (RingNode → Nat) (RingNode → Nat × Nat) :=
  Network.ofFamily [.a, .b, .c] (fun _ => natBufferComponent) (fun j => natWeight (ringWeight j))

/-- Each link delivers at most the value sent, in units 1, 2, 4: a to b, b to c, c to a. -/
def ringAllowed (_ : RingNode → Nat) (u : RingNode → Nat × Nat) : Prop :=
  2 * (u .b).1 ≤ 1 * (u .a).2 ∧ 4 * (u .c).1 ≤ 2 * (u .b).2 ∧ 1 * (u .a).1 ≤ 4 * (u .c).2

/-- A three-node ring of unit buffers with weights `1, 2, 4` under `ringAllowed`, as the pooled
component of `ringNetwork`: from `(0, 0, 1)` one allowed step reaches `(4, 0, 0)` and another
`(3, 0, 0)`; at the first, node `a` supplies `0` and draws `4`; the weighted pool is `4`, `4` and
`3`; the unweighted sublevel `≤ 1` is not closed; and every state with weighted pool at most `R`
is in the `Gfp` of the per-node guard `1·a ≤ R`, `2·b ≤ R`, `4·c ≤ R`, with neutrality from
`Network.neutral_of_links` at the predecessor permutation. -/
theorem ring_network_witness :
    let D := ringNetwork.pooled natOrderedScale_interchange
    let P := D.toProcess ringAllowed
    let wsum : (RingNode → Nat) → Nat := fun y => 1 * y .a + (2 * y .b + 4 * y .c)
    let s₀ : RingNode → Nat := RingNode.pick 0 0 1
    let uA : RingNode → Nat × Nat := RingNode.pick (4, 0) (0, 0) (0, 1)
    let uB : RingNode → Nat × Nat := RingNode.pick (3, 0) (0, 0) (0, 1)
    P.step s₀ uA (RingNode.pick 4 0 0) ∧
    P.step s₀ uB (RingNode.pick 3 0 0) ∧
    natBufferComponent.supply (uA .a) (s₀ .a) < natBufferComponent.draw (uA .a) (s₀ .a) ∧
    (wsum s₀ = 4 ∧ wsum (RingNode.pick 4 0 0) = 4 ∧ wsum (RingNode.pick 3 0 0) = 3) ∧
    ¬ Closed (D.allowedStepRel ringAllowed) (fun y => y .a + y .b + y .c ≤ 1) ∧
    (∀ R x, wsum x ≤ R →
      Gfp (guardBoxOp (D.allowedStepRel ringAllowed)
        (fun y => 1 * y .a ≤ R ∧ 2 * y .b ≤ R ∧ 4 * y .c ≤ R)) x) :=
  have stepA : ((ringNetwork.pooled natOrderedScale_interchange).toProcess ringAllowed).step
      (RingNode.pick 0 0 1) (RingNode.pick (4, 0) (0, 0) (0, 1)) (RingNode.pick 4 0 0) :=
    ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, fun j => match j with
      | .a => rfl
      | .b => rfl
      | .c => rfl⟩
  have stepB : ((ringNetwork.pooled natOrderedScale_interchange).toProcess ringAllowed).step
      (RingNode.pick 0 0 1) (RingNode.pick (3, 0) (0, 0) (0, 1)) (RingNode.pick 3 0 0) :=
    ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_succ 3⟩, fun j => match j with
      | .a => rfl
      | .b => rfl
      | .c => rfl⟩
  have hNeu : ∀ x u, ringAllowed x u →
      natOrderedScale.le
        ((ringNetwork.pooled natOrderedScale_interchange).draw u
          ((ringNetwork.pooled natOrderedScale_interchange).out x u))
        ((ringNetwork.pooled natOrderedScale_interchange).supply u
          ((ringNetwork.pooled natOrderedScale_interchange).out x u)) :=
    ringNetwork.neutral_of_links natOrderedScale_interchange RingNode.pred
      (List.Perm.trans (List.Perm.swap RingNode.a RingNode.c [RingNode.b])
        (List.Perm.cons RingNode.a (List.Perm.swap RingNode.b RingNode.c [])))
      (Allowed := ringAllowed)
      (fun _ _ hA j _ => match j with
        | .a => hA.2.2
        | .b => hA.1
        | .c => hA.2.1)
  ⟨stepA, stepB, Nat.succ_pos 3, ⟨rfl, rfl, rfl⟩,
   fun hC => Nat.not_succ_le_zero 2
     (Nat.le_of_succ_le_succ (hC (RingNode.pick 0 0 1) (Nat.le_refl 1) (RingNode.pick 4 0 0)
       ⟨RingNode.pick (4, 0) (0, 0) (0, 1), stepA⟩)),
   fun R x hx =>
     (neutral_pair_gfp_viability (ringNetwork.pooled natOrderedScale_interchange) R
       natOrderedScale_rightCancellative hNeu
       (guard := fun y => 1 * y .a ≤ R ∧ 2 * y .b ≤ R ∧ 4 * y .c ≤ R)
       (fun y hy =>
         have h : 1 * y .a + (2 * y .b + 4 * y .c) ≤ R := hy
         ⟨Nat.le_trans (Nat.le_add_right (1 * y .a) _) h,
          Nat.le_trans (Nat.le_trans (Nat.le_add_right (2 * y .b) (4 * y .c))
            (Nat.le_add_left _ (1 * y .a))) h,
          Nat.le_trans (Nat.le_trans (Nat.le_add_left (4 * y .c) (2 * y .b))
            (Nat.le_add_left _ (1 * y .a))) h⟩)
       (x := x) hx).1⟩

end Becoming.Kernel.DissipativeOpen
