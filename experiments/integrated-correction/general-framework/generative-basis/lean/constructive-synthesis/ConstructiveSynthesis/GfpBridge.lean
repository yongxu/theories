import Becoming.Kernel.Modal
import ConstructiveSynthesis.APSSelfGeneration
import ConstructiveSynthesis.PartialObsSynthesis
import Mathlib.Order.FixedPoints

/-!
# Mathlib's greatest fixed point is the kernel's (`ConstructiveSynthesis.GfpBridge`)

AI-written (Round A, lane c2-gfp-bridge, 29 November 2026).

The kernel defines an axiom-free greatest fixed point of a predicate transformer,
`Becoming.Kernel.Modal.Gfp F x := ∃ K, PostFixed F K ∧ K x`. The synthesis pillars use Mathlib's
`OrderHom.gfp` on the complete lattice `Set α`. This file proves they are one object.

* **The bridge (`gfp_eq_modalGfp`).** For every monotone `f : Set α →o Set α`, read as the
  predicate transformer `predOp f K x := x ∈ f {y | K y}`, the transformer is monotone in the
  kernel's sense (`predOp_monotoneOp`) and `OrderHom.gfp f = {x | Modal.Gfp (predOp f) x}`.
  One inclusion is the kernel's coinduction `Modal.gfp_greatest` applied to Mathlib's fixed point
  (`OrderHom.map_gfp`); the other is Mathlib's coinduction `OrderHom.le_gfp` applied to the
  kernel's post-fixed point (`Modal.gfp_postfixed`). Neither side's Knaster–Tarski is re-proved.
* **Unfold and coinduction through the kernel (`gfp_unfold_via_modal`, `le_gfp_via_modal`).**
  Mathlib's `map_gfp` and `le_gfp` become calls of `Modal.gfp_fixed` and `Modal.gfp_greatest`.
* **Cases.** APS's greatest self-generating set `SelfGenSet G k`
  (`selfGenSet_eq_modalGfp`, with its unfold `selfGenSet_unfold_via_modal` and coinduction
  `aps_self_generation_via_modal`), and the partial-observation winning beliefs `WinningBelief G`
  (`winningBelief_eq_modalGfp`).

No universe lift is needed: `Modal.Gfp` is universe-polymorphic in its state type, and
`Set α : Type u` for `α : Type u` (so `Set (Set X)` sits at `X`'s universe).
-/

namespace ConstructiveSynthesis.GfpBridge

open Becoming.Kernel

universe u

/-- A monotone map on `Set α`, read as a predicate transformer on `α → Prop`. -/
def predOp {α : Type u} (f : Set α →o Set α) : (α → Prop) → (α → Prop) :=
  fun K x => x ∈ f {y | K y}

/-- The read-off transformer is monotone in the kernel's sense. -/
theorem predOp_monotoneOp {α : Type u} (f : Set α →o Set α) : Modal.MonotoneOp (predOp f) :=
  fun _ _ h _ hx => f.monotone (fun y hy => h y hy) hx

/-- **Bridge: Mathlib's greatest fixed point is the kernel's `Modal.Gfp`.** -/
theorem gfp_eq_modalGfp {α : Type u} (f : Set α →o Set α) :
    OrderHom.gfp f = {x | Modal.Gfp (predOp f) x} := by
  apply Set.Subset.antisymm
  · -- Mathlib's gfp is a post-fixed point of `predOp f`; the kernel's coinduction takes it in.
    exact Modal.gfp_greatest (F := predOp f) (K := fun y => y ∈ OrderHom.gfp f)
      (fun _ hx => (OrderHom.map_gfp f).ge hx)
  · -- The kernel's gfp is a post-fixed point of `f`; Mathlib's coinduction takes it in.
    exact OrderHom.le_gfp f (fun x hx => Modal.gfp_postfixed (predOp_monotoneOp f) x hx)

/-- Pointwise form of the bridge. -/
theorem mem_gfp_iff_modalGfp {α : Type u} (f : Set α →o Set α) (x : α) :
    x ∈ OrderHom.gfp f ↔ Modal.Gfp (predOp f) x := by
  rw [gfp_eq_modalGfp f]
  exact Iff.rfl

/-- Mathlib's unfolding `gfp f = f (gfp f)`, obtained from the kernel's `Modal.gfp_fixed`. -/
theorem gfp_unfold_via_modal {α : Type u} (f : Set α →o Set α) :
    OrderHom.gfp f = f (OrderHom.gfp f) := by
  have hfix := Modal.gfp_fixed (predOp_monotoneOp f)
  rw [gfp_eq_modalGfp f]
  ext x
  exact hfix x

/-- Mathlib's coinduction `W ⊆ f W → W ⊆ gfp f`, obtained from the kernel's `Modal.gfp_greatest`. -/
theorem le_gfp_via_modal {α : Type u} (f : Set α →o Set α) {W : Set α} (hW : W ⊆ f W) :
    W ⊆ OrderHom.gfp f := by
  rw [gfp_eq_modalGfp f]
  exact Modal.gfp_greatest (F := predOp f) (K := fun y => y ∈ W) (fun x hx => hW hx)

/-! ## Case: APS greatest self-generating set -/

section APS

open ConstructiveSynthesis.APS

variable {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]

/-- `SelfGenSet G k` is the kernel's greatest fixed point of the APS operator. -/
theorem selfGenSet_eq_modalGfp (G : PublicGame n A Y) (k : ℕ) :
    SelfGenSet G k = {v | Modal.Gfp (predOp (apsOrderHom G k)) v} :=
  gfp_eq_modalGfp (apsOrderHom G k)

/-- APS unfold `SelfGenSet G k = apsOp G k (SelfGenSet G k)`, through `Modal.gfp_fixed`. -/
theorem selfGenSet_unfold_via_modal (G : PublicGame n A Y) (k : ℕ) :
    SelfGenSet G k = apsOp G k (SelfGenSet G k) :=
  gfp_unfold_via_modal (apsOrderHom G k)

/-- APS self-generation `W ⊆ apsOp G k W → W ⊆ SelfGenSet G k`, through `Modal.gfp_greatest`. -/
theorem aps_self_generation_via_modal (G : PublicGame n A Y) (k : ℕ)
    {W : Set (BoxVec n G.bound)} (hW : W ⊆ apsOp G k W) : W ⊆ SelfGenSet G k :=
  le_gfp_via_modal (apsOrderHom G k) hW

end APS

/-! ## Case: partial-observation winning beliefs -/

section PartialObs

open ConstructiveSynthesis.PartialObs

/-- `WinningBelief G` is the kernel's greatest fixed point of the knowledge-game safety operator. -/
theorem winningBelief_eq_modalGfp {X : Type u} {Act : Type*} {Obs : Type*}
    (G : POGame X Act Obs) :
    WinningBelief G = {B | Modal.Gfp (predOp (safetyOrderHom G)) B} :=
  gfp_eq_modalGfp (safetyOrderHom G)

end PartialObs

end ConstructiveSynthesis.GfpBridge
