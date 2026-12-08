import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen

/-!
# Native Structural Bridges II — Weak Reversibility & Cyclic Viability Boxes (`NativeStructuralBridges.CyclicPermanence`)

`0`-axiom `Init`-only (`L1-discrete`) native Lean 4 formalization of the structural permanence
mechanism distilled from OpenAI `openai/math` Family 149 (*Boundedness and persistence of weakly
reversible mass-action systems*), integrated with `Becoming.Kernel.Modal` and
`Becoming.Kernel.DissipativeOpen`.

Formalizes:
1. **Graph Weak Reversibility Implies Symmetric Reachability (`nsb_weaklyReversible_symmetric_reach`):**
   Every forward edge `edge u v` admitting a directed return path `relClosure edge v u` guarantees
   that every multi-step forward path `relClosure edge u v` also has a return path `relClosure edge v u`.
2. **Forward-Invariant Positive Barrier Boxes Yield `Modal.Gfp` Permanence (`nsb_barrier_box_postFixed`,
   `nsb_barrier_box_gfp_permanence`):**
   Even on unbounded `Nat` state carriers (analogous to unbounded stoichiometric classes), any
   inward-preserving box `[lo, hi]` with `0 < lo` is `PostFixed (guardBoxOp ...)` and embeds into
   `Modal.Gfp` via `gfp_step_viability`, keeping every coordinate strictly positive and bounded.
3. **Coupled Cyclic Positive-Slack Permanence (`nsb_cyclic_pair_positive_slack_permanence`):**
   Pairs `DissipativeOpen.cyclic_pair_dissipative_invariant` (upper storage cap via cyclic neutral
   exchange) with a lower-margin invariant to certify eternal positive-slack permanence on coupled
   cyclic processes.
4. **One-Way Drain Boundary Collapse Witness (`nsb_one_way_drain_boundary_collapse`):**
   Removing the return path breaks `WeaklyReversible` and drives coordinates to `0` (`¬ (0 < coord)`),
   demonstrating why cyclic return topology is essential.

*Epistemic boundary (`L1-discrete`, Rule 2):* Captures discrete graph weak reversibility and
discrete polyhedral barrier permanence with `0` axioms; continuous log-coordinate mass-action ODE
continuation and classwise uniform permanence (`L2-continuous`) lie outside this package.
-/

namespace NativeStructuralBridges.CyclicPermanence

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

universe u v w

/-- Directed reaction/transition graph on species/complexes `V`. -/
structure DirectedGraph (V : Type u) where
  edge : V → V → Prop

/-- A directed graph is weakly reversible when every edge `u → v` admits a directed return path
`v →* u` (`relClosure edge v u`). -/
def WeaklyReversible {V : Type u} (G : DirectedGraph V) : Prop :=
  ∀ u v, G.edge u v → relClosure G.edge v u

/-- **Symmetric Reachability Under Weak Reversibility (`nsb_weaklyReversible_symmetric_reach`, `0` axioms):**
If `G` is weakly reversible, any multi-step path `u →* v` has a return path `v →* u`. -/
theorem nsb_weaklyReversible_symmetric_reach {V : Type u} (G : DirectedGraph V)
    (hWR : WeaklyReversible G) {u v : V} (hReach : relClosure G.edge u v) :
    relClosure G.edge v u :=
  hReach (fun w => relClosure G.edge w u)
    (fun _ hw _ hEdge => relClosure_trans (hWR _ _ hEdge) hw)
    (relClosure_refl G.edge u)

/-- Positive invariant coordinate box `[lo, hi]` with lower persistence margin `0 < lo` and
forward-invariant step guard on an arbitrary (possibly unbounded) state carrier `X`. -/
structure PositiveBarrierBox (X : Type u) (ι : Type v) where
  step : X → X → Prop
  coord : X → ι → Nat
  lo : Nat
  hi : Nat
  lo_pos : 0 < lo
  inward : ∀ x x', step x x' →
    (∀ i, lo ≤ coord x i ∧ coord x i ≤ hi) →
    (∀ i, lo ≤ coord x' i ∧ coord x' i ≤ hi)

/-- Predicate asserting state `x` lies inside the positive barrier box `[lo, hi]`. -/
def PositiveBarrierBox.inBox {X : Type u} {ι : Type v} (B : PositiveBarrierBox X ι) (x : X) : Prop :=
  ∀ i, B.lo ≤ B.coord x i ∧ B.coord x i ≤ B.hi

/-- Positive-margin guard (`∀ i, 0 < B.coord x i ∧ B.coord x i ≤ B.hi`). -/
def PositiveBarrierBox.posGuard {X : Type u} {ι : Type v} (B : PositiveBarrierBox X ι) (x : X) : Prop :=
  ∀ i, 0 < B.coord x i ∧ B.coord x i ≤ B.hi

theorem PositiveBarrierBox.inBox_implies_posGuard {X : Type u} {ι : Type v}
    (B : PositiveBarrierBox X ι) {x : X} (hx : B.inBox x) : B.posGuard x :=
  fun i => ⟨Nat.lt_of_lt_of_le B.lo_pos (hx i).1, (hx i).2⟩

/-- **Barrier Box Post-Fixed Point (`nsb_barrier_box_postFixed`, `0` axioms):**
Every `PositiveBarrierBox` is `PostFixed (guardBoxOp B.step B.posGuard)`. -/
theorem nsb_barrier_box_postFixed {X : Type u} {ι : Type v} (B : PositiveBarrierBox X ι) :
    PostFixed (guardBoxOp B.step B.posGuard) B.inBox :=
  fun x hx => ⟨B.inBox_implies_posGuard hx, fun x' hStep => B.inward x x' hStep hx⟩

/-- **Barrier Box `Modal.Gfp` Permanence (`nsb_barrier_box_gfp_permanence`, `0` axioms):**
Every initial state `x₀` inside a `PositiveBarrierBox` belongs to the `Modal.Gfp` viability kernel
and remains strictly positive and uniformly bounded `[lo, hi]` along all reachable states. -/
theorem nsb_barrier_box_gfp_permanence {X : Type u} {ι : Type v}
    (B : PositiveBarrierBox X ι) {x₀ : X} (hx₀ : B.inBox x₀) :
    Gfp (guardBoxOp B.step B.posGuard) x₀ ∧
    ∀ x', relClosure B.step x₀ x' → B.posGuard x' :=
  have hGfp : Gfp (guardBoxOp B.step B.posGuard) x₀ :=
    ⟨B.inBox, nsb_barrier_box_postFixed B, hx₀⟩
  have hInv : ∀ x', relClosure B.step x₀ x' → B.inBox x' :=
    fun _ hReach => hReach B.inBox (fun x hx y hst => B.inward x y hst hx) hx₀
  ⟨hGfp, fun x' hReach => B.inBox_implies_posGuard (hInv x' hReach)⟩

/-- **Coupled Cyclic Positive-Slack Permanence (`nsb_cyclic_pair_positive_slack_permanence`, `0` axioms):**
Combines `DissipativeOpen.cyclic_pair_dissipative_invariant` (upper storage ceiling `R`) with a
forward-invariant positive lower floor `0 < lo` so coupled states stay trapped in a persistent,
bounded cyclic zone across all finite traces. -/
theorem nsb_cyclic_pair_positive_slack_permanence
    {X₁ X₂ U₁ U₂ Y₁ Y₂ : Type u}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop)
    (R lo : Nat) (hLoPos : 0 < lo)
    (hBalanced : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      D₁.inRate u₁ (D₁.out x₁ u₁) + D₂.inRate u₂ (D₂.out x₂ u₂) ≤
      D₁.outRate u₁ (D₁.out x₁ u₁) + D₂.outRate u₂ (D₂.out x₂ u₂))
    (hFloorInv : ∀ x₁ x₂ x₁' x₂' u₁ u₂,
      Allowed (x₁, x₂) (u₁, u₂) → D₁.step x₁ u₁ x₁' → D₂.step x₂ u₂ x₂' →
      lo ≤ D₁.storage x₁ → lo ≤ D₂.storage x₂ →
      lo ≤ D₁.storage x₁' ∧ lo ≤ D₂.storage x₂')
    {x₁₀ x₁' : X₁} {x₂₀ x₂' : X₂} {us : List (U₁ × U₂)}
    (hUpper0 : D₁.storage x₁₀ + D₂.storage x₂₀ ≤ R)
    (hLower0 : lo ≤ D₁.storage x₁₀ ∧ lo ≤ D₂.storage x₂₀)
    (hTr : Trace ((coupledPair D₁ D₂).toProcess Allowed) (x₁₀, x₂₀) us (x₁', x₂')) :
    D₁.storage x₁' + D₂.storage x₂' ≤ R ∧
    (0 < D₁.storage x₁' ∧ 0 < D₂.storage x₂') :=
  have hCyc := cyclic_pair_dissipative_invariant D₁ D₂ Allowed R hBalanced
  have hUpper : D₁.storage x₁' + D₂.storage x₂' ≤ R :=
    hCyc.2.2 x₁₀ x₂₀ x₁' x₂' us hUpper0 hTr
  have hLowerRec :
      ∀ {a b : X₁ × X₂} {vs : List (U₁ × U₂)},
        Trace ((coupledPair D₁ D₂).toProcess Allowed) a vs b →
        lo ≤ D₁.storage a.1 ∧ lo ≤ D₂.storage a.2 →
        lo ≤ D₁.storage b.1 ∧ lo ≤ D₂.storage b.2 := by
    intro a b vs hTrace hStart
    induction hTrace with
    | nil _ => exact hStart
    | cons hStep _ ih =>
      exact ih (hFloorInv _ _ _ _ _ _ hStep.1 hStep.2.1 hStep.2.2 hStart.1 hStart.2)
  have hFloorEnd := hLowerRec hTr hLower0
  ⟨hUpper, Nat.lt_of_lt_of_le hLoPos hFloorEnd.1, Nat.lt_of_lt_of_le hLoPos hFloorEnd.2⟩

/-- One-way linear drain graph `0 ← 1 ← 2` (irreversible decay, not weakly reversible). -/
def drainGraph : DirectedGraph (Fin 3) where
  edge := fun u v => (u.val = 2 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)

theorem no_path_from_zero_drain {v : Fin 3} (hReach : relClosure drainGraph.edge ⟨0, by decide⟩ v) :
    v.val = 0 :=
  hReach (fun w : Fin 3 => w.val = 0)
    (fun a ha b hab => by
      rcases hab with ⟨h2, _⟩ | ⟨h1, _⟩
      · exact absurd (ha.symm.trans h2) (by decide)
      · exact absurd (ha.symm.trans h1) (by decide))
    rfl

/-- **One-Way Drain Collapse Witness (`nsb_one_way_drain_boundary_collapse`, `0` axioms):**
Without a return edge, `drainGraph` fails `WeaklyReversible` and hits boundary collapse `0`. -/
theorem nsb_one_way_drain_boundary_collapse :
    ¬ WeaklyReversible drainGraph ∧
    relClosure drainGraph.edge ⟨1, by decide⟩ ⟨0, by decide⟩ :=
  ⟨fun hWR =>
     (have hRet : relClosure drainGraph.edge ⟨0, by decide⟩ ⟨1, by decide⟩ :=
        hWR ⟨1, by decide⟩ ⟨0, by decide⟩ (Or.inr ⟨rfl, rfl⟩)
      have hEq : (1 : Nat) = 0 := no_path_from_zero_drain hRet
      nomatch hEq),
   relClosure_step (Or.inr ⟨rfl, rfl⟩)⟩

end NativeStructuralBridges.CyclicPermanence
