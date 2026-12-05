import Becoming.CatalyticBlockViability
import Becoming.OpenLaxComposition
import Becoming.DissipativeOpenWitnesses

/-!
# Coupled Open-Component Stride ≥ 2 Catalytic Composition (`Becoming.CatalyticOpenComposition`)

Pure (`0` axioms), `Init`-only compositional catalytic viability over a shared substrate and
two (or `N` via `OpenComposition.ListCarrier` / `Network.pooled` / `listPortProcess`) open
components whose individual 1-step draws may exceed 1-step supply mid-block (`0` axioms,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` warnings).

Formalizes:
1. **Coupled Open-Component Catalytic Block Return & `Gfp` Viability:**
   - `StrideGeTwo`, `strideGeTwo_strict`, `strideTwo_ge_two`
   - `coupledScalePair`, `coupledOpenNetwork`, `listDissipative`, `listOpenNetwork`
   - `coupled_open_catalytic_block_return`, `coupled_open_catalytic_block_excursion`
   - `coupled_open_catalytic_gfp_viability`, `coupled_open_catalytic_stride_ge_two_gfp_viability`
   - `list_open_catalytic_gfp_viability`
   Over any interchange, right-cancellative `OrderedScale V`, pooled block-boundary return
   (`M.sum w d ≤ M.sum w s`) plus an in-block borrow bound `B` certifies `Modal.Closed`, eternal
   `Modal.Gfp`, and `Viability.Kernel` over arbitrary strict schedules `σ` (`Strict σ` allows
   stride `1` as well as every stride-`≥ 2` schedule `StrideGeTwo σ`, `∀ k, 2 ≤ σ (k + 1) - σ k`)
   via `CatalyticBlockViability.network_catalytic_block_gfp_viability`.
2. **Bridge to `PathLaxSim` / `LaxSim` (`catalytic_to_pathLaxSim`, `catalytic_macro_epoch_live`,
   `coupled_catalytic_to_pathLaxSim`, `coupled_catalytic_path_kernel`,
   `coupled_catalytic_to_laxSim`, `coupled_catalytic_lax_kernel`,
   `list_catalytic_to_pathLaxSim`, `list_catalytic_path_kernel`):**
   Constructs a genuine `PathLaxSim` (and `LaxSim`) over any strict schedule `σ` (including
   stride `≥ 2`) onto any block-boundary macro
   process `R_macro` (including `closedMacroProcess RX (listPortProcess R head tail) drawQ` and
   `staticNatProcess`) over `SlackDist.pullback storQ SlackDist.rise` with an explicit start
   witness `∃ q₀, EpochQ 0 q₀` guarding against vacuous `EpochQ := fun _ _ => False`, and
   certifies `Viability.Kernel` directly via `path_lax_kernel_of_certificate` /
   `lax_kernel_of_certificate`.
3. **Strict Coupled Unit-Stride Separation Witness (`coupled_open_stride_two_strict_separation`):**
   A concrete coupled pair of open buffers (`catBuf B`, `catBuf B`) coupled to a shared substrate
   (`natBufferComponent`) under cyclic feedback `coupledCatAllowed B` at block stride `2` proves:
   (1) 1-step neutrality fails on the coupled system,
   (2) NO pooled storage sublevel is 1-step closed,
   (3) NO autonomous (time-free storage-only `Epoch`) unit-stride `LaxSim` onto a non-increasing
       `Nat` macro absorbs at any `Δ`, and
   (4) stride-2 catalytic open composition certifies `Modal.Closed`, eternal `Modal.Gfp`,
       `coupledCat_stride_two_symmetric_kernel` (using the **exact same** symmetric
       `SlackDist.nat`, time-free storage-only `Epoch := fun _ _ => True`, and `staticNatProcess`
       as Clause 3, isolating stride `1` vs. stride `2` alone), `coupled_catalytic_path_kernel`
       (with inhabited `EpochQ := fun _ q => q ≤ R` and live self-loop on `staticNatProcess`), and
       the live infinite oscillating run `coupledOscRun R B`.
-/

namespace Becoming.CatalyticOpenComposition

open Becoming
open Generative
open Becoming.Kernel
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.CatalyticBlockViability
open Becoming.PolyComposition

universe u v w z q v₀ w₀ z₀ v₁ w₁ z₁ v₂ w₂ z₂

/-! ## 1. Stride-≥ 2 Schedules & Coupled Open-Component Networks over Shared Substrates -/

/-- Sampling schedules whose block stride is at least `2` at every block (`2 ≤ σ (k + 1) - σ k`). -/
def StrideGeTwo (σ : Nat → Nat) : Prop :=
  ∀ k, 2 ≤ σ (k + 1) - σ k

/-- Every stride-`≥ 2` schedule is `Becoming.Strict`. -/
theorem strideGeTwo_strict {σ : Nat → Nat} (hStride : StrideGeTwo σ) : Strict σ :=
  fun k => Nat.lt_of_not_le fun hle =>
    absurd (sub_eq_zero_of_le hle ▸ hStride k) (Nat.not_succ_le_zero 1)

theorem strideTwo_ge_two : StrideGeTwo strideTwo :=
  fun k => by
    unfold strideTwo
    rw [Nat.mul_succ, Naturals.add_sub_cancel_left]
    exact Nat.le_refl 2

/-- Carrier-polymorphic two-component dissipative composition over any interchange `OrderedScale`. -/
def coupledScalePair {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M)
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂) :
    DiscreteDissipative V M (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) where
  step p u p' := D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
  out p u := (D₁.out p.1 u.1, D₂.out p.2 u.2)
  storage p := M.add (D₁.storage p.1) (D₂.storage p.2)
  inRate u y := M.add (D₁.inRate u.1 y.1) (D₂.inRate u.2 y.2)
  outRate u y := M.add (D₁.outRate u.1 y.1) (D₂.outRate u.2 y.2)
  dissipative p u p' hStep :=
    M.le_trans
      (M.le_of_eq (hI (D₁.storage p'.1) (D₂.storage p'.2)
        (D₁.outRate u.1 (D₁.out p.1 u.1)) (D₂.outRate u.2 (D₂.out p.2 u.2))))
      (M.le_trans
        (M.add_le_add (D₁.dissipative p.1 u.1 p'.1 hStep.1)
          (D₂.dissipative p.2 u.2 p'.2 hStep.2))
        (M.le_of_eq (hI (D₁.storage p.1) (D₁.inRate u.1 (D₁.out p.1 u.1))
          (D₂.storage p.2) (D₂.inRate u.2 (D₂.out p.2 u.2)))))

/-- Network pairing a shared substrate `DX` (`none`) with two open components `D₁` (`some false`)
and `D₂` (`some true`). -/
def coupledOpenNetwork {V : Type u} {M : DissipativeOpen.OrderedScale V}
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂) :
    Network V M (Option Bool) (X₀ × (X₁ × X₂)) (U₀ × (U₁ × U₂)) where
  nodes := [none, some false, some true]
  step p u p' := DX.step p.1 u.1 p'.1 ∧ D₁.step p.2.1 u.2.1 p'.2.1 ∧ D₂.step p.2.2 u.2.2 p'.2.2
  storage j p := match j with
    | none => DX.storage p.1
    | some false => D₁.storage p.2.1
    | some true => D₂.storage p.2.2
  inRate j p u := match j with
    | none => DX.inRate u.1 (DX.out p.1 u.1)
    | some false => D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1)
    | some true => D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2)
  outRate j p u := match j with
    | none => DX.outRate u.1 (DX.out p.1 u.1)
    | some false => D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1)
    | some true => D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2)
  dissipative j _ p u p' h := match j with
    | none => DX.dissipative p.1 u.1 p'.1 h.1
    | some false => D₁.dissipative p.2.1 u.2.1 p'.2.1 h.2.1
    | some true => D₂.dissipative p.2.2 u.2.2 p'.2.2 h.2.2

/-- Simplifies a 3-node pool sum by dropping the trailing `M.zero`. -/
theorem sum_three_eq {V : Type u} {M : DissipativeOpen.OrderedScale V} {ι : Type q}
    (a b c : ι) (f : ι → V) :
    M.sum [a, b, c] f = M.add (f a) (M.add (f b) (f c)) :=
  congrArg (fun t => M.add (f a) (M.add (f b) t)) (M.add_zero (f c))

/-- Simplifies a 2-node pool sum by dropping the trailing `M.zero`. -/
theorem sum_two_eq {V : Type u} {M : DissipativeOpen.OrderedScale V} {ι : Type q}
    (a b : ι) (f : ι → V) :
    M.sum [a, b] f = M.add (f a) (f b) :=
  congrArg (fun t => M.add (f a) t) (M.add_zero (f b))

/-- Right-associated `DiscreteDissipative` fold over a non-empty list `head :: tail`. -/
def listDissipative {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) {α : Type} {S U Y : Type}
    (D : α → DiscreteDissipative V M S U Y) (head : α) :
    (tail : List α) →
    DiscreteDissipative V M (OpenComposition.ListCarrier S tail)
      (OpenComposition.ListCarrier U tail) (OpenComposition.ListCarrier Y tail)
  | [] => D head
  | next :: rest => coupledScalePair hI (D head) (listDissipative hI D next rest)

/-- Sum of an input-indexed `V`-function over a non-empty list carrier. -/
def listInputSum {V : Type u} (M : DissipativeOpen.OrderedScale V) {α U : Type}
    (f : α → U → V) (head : α) :
    (tail : List α) → OpenComposition.ListCarrier U tail → V
  | [], u => f head u
  | next :: rest, u => M.add (f head u.1) (listInputSum M f next rest u.2)

theorem listDissipative_supply_le {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) {α S U Y : Type}
    (D : α → DiscreteDissipative V M S U Y) (s : α → U → V)
    (hs : ∀ i x u x', (D i).step x u x' → M.le (s i u) ((D i).outRate u ((D i).out x u))) :
    ∀ (tail : List α) (head : α) (x : OpenComposition.ListCarrier S tail)
      (u : OpenComposition.ListCarrier U tail) (x' : OpenComposition.ListCarrier S tail),
      (listDissipative hI D head tail).step x u x' →
      M.le (listInputSum M s head tail u)
        ((listDissipative hI D head tail).outRate u ((listDissipative hI D head tail).out x u))
  | [], head, x, u, x', hStep => hs head x u x' hStep
  | next :: rest, head, x, u, x', ⟨hHead, hRest⟩ =>
    M.add_le_add (hs head x.1 u.1 x'.1 hHead)
      (listDissipative_supply_le hI D s hs rest next x.2 u.2 x'.2 hRest)

theorem listDissipative_draw_le {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) {α S U Y : Type}
    (D : α → DiscreteDissipative V M S U Y) (d : α → U → V)
    (hd : ∀ i x u x', (D i).step x u x' → M.le ((D i).inRate u ((D i).out x u)) (d i u)) :
    ∀ (tail : List α) (head : α) (x : OpenComposition.ListCarrier S tail)
      (u : OpenComposition.ListCarrier U tail) (x' : OpenComposition.ListCarrier S tail),
      (listDissipative hI D head tail).step x u x' →
      M.le ((listDissipative hI D head tail).inRate u ((listDissipative hI D head tail).out x u))
        (listInputSum M d head tail u)
  | [], head, x, u, x', hStep => hd head x u x' hStep
  | next :: rest, head, x, u, x', ⟨hHead, hRest⟩ =>
    M.add_le_add (hd head x.1 u.1 x'.1 hHead)
      (listDissipative_draw_le hI D d hd rest next x.2 u.2 x'.2 hRest)

/-- Network pairing a shared substrate `DX` with `N` open components (`head :: tail`) via
`listDissipative`. -/
def listOpenNetwork {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) {α X₀ U₀ Y₀ S U Y : Type}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D : α → DiscreteDissipative V M S U Y) (head : α) (tail : List α) :
    Network V M Bool (X₀ × OpenComposition.ListCarrier S tail)
      (U₀ × OpenComposition.ListCarrier U tail) :=
  pairNetwork DX (listDissipative hI D head tail)

/-! ## 2. Coupled Open-Component Catalytic Block Return & `Gfp` Viability -/

theorem coupled_pooled_supply_le {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M)
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    {Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop}
    {s₀ : U₀ → V} {s₁ : U₁ → V} {s₂ : U₂ → V}
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₀ u.1) (DX.outRate u.1 (DX.out p.1 u.1)))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₁ u.2.1) (D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1)))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₂ u.2.2) (D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2))) :
    ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (M.add (s₀ u.1) (M.add (s₁ u.2.1) (s₂ u.2.2)))
        (((coupledOpenNetwork DX D₁ D₂).pooled hI).outRate u
          (((coupledOpenNetwork DX D₁ D₂).pooled hI).out p u)) :=
  fun p u p' h =>
    M.le_trans (M.add_le_add (hs₀ p u p' h) (M.add_le_add (hs₁ p u p' h) (hs₂ p u p' h)))
      (M.le_of_eq (sum_three_eq none (some false) (some true)
        (fun j => (coupledOpenNetwork DX D₁ D₂).outRate j p u)).symm)

theorem coupled_pooled_draw_le {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M)
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    {Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop}
    {d₀ : U₀ → V} {d₁ : U₁ → V} {d₂ : U₂ → V}
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (DX.inRate u.1 (DX.out p.1 u.1)) (d₀ u.1))
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1)) (d₁ u.2.1))
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2)) (d₂ u.2.2)) :
    ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (((coupledOpenNetwork DX D₁ D₂).pooled hI).inRate u
          (((coupledOpenNetwork DX D₁ D₂).pooled hI).out p u))
        (M.add (d₀ u.1) (M.add (d₁ u.2.1) (d₂ u.2.2))) :=
  fun p u p' h =>
    M.le_trans
      (M.le_of_eq (sum_three_eq none (some false) (some true)
        (fun j => (coupledOpenNetwork DX D₁ D₂).inRate j p u)))
      (M.add_le_add (hd₀ p u p' h) (M.add_le_add (hd₁ p u p' h) (hd₂ p u p' h)))

theorem list_pooled_supply_le {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) {α X₀ U₀ Y₀ S U Y : Type}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D : α → DiscreteDissipative V M S U Y) (head : α) (tail : List α)
    {Allowed : (X₀ × OpenComposition.ListCarrier S tail) →
      (U₀ × OpenComposition.ListCarrier U tail) → Prop}
    {s₀ : U₀ → V} {s : α → U → V}
    (hs₀ : ∀ x u x', DX.step x u x' → M.le (s₀ u) (DX.outRate u (DX.out x u)))
    (hs : ∀ i x u x', (D i).step x u x' → M.le (s i u) ((D i).outRate u ((D i).out x u))) :
    ∀ p u p', ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (M.add (s₀ u.1) (listInputSum M s head tail u.2))
        (((listOpenNetwork hI DX D head tail).pooled hI).outRate u
          (((listOpenNetwork hI DX D head tail).pooled hI).out p u)) :=
  fun p u p' h =>
    M.le_trans
      (M.add_le_add (hs₀ p.1 u.1 p'.1 h.2.1)
        (listDissipative_supply_le hI D s hs tail head p.2 u.2 p'.2 h.2.2))
      (M.le_of_eq (sum_two_eq false true
        (fun j => (listOpenNetwork hI DX D head tail).outRate j p u)).symm)

theorem list_pooled_draw_le {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) {α X₀ U₀ Y₀ S U Y : Type}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D : α → DiscreteDissipative V M S U Y) (head : α) (tail : List α)
    {Allowed : (X₀ × OpenComposition.ListCarrier S tail) →
      (U₀ × OpenComposition.ListCarrier U tail) → Prop}
    {d₀ : U₀ → V} {d : α → U → V}
    (hd₀ : ∀ x u x', DX.step x u x' → M.le (DX.inRate u (DX.out x u)) (d₀ u))
    (hd : ∀ i x u x', (D i).step x u x' → M.le ((D i).inRate u ((D i).out x u)) (d i u)) :
    ∀ p u p', ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (((listOpenNetwork hI DX D head tail).pooled hI).inRate u
          (((listOpenNetwork hI DX D head tail).pooled hI).out p u))
        (M.add (d₀ u.1) (listInputSum M d head tail u.2)) :=
  fun p u p' h =>
    M.le_trans
      (M.le_of_eq (sum_two_eq false true
        (fun j => (listOpenNetwork hI DX D head tail).inRate j p u)))
      (M.add_le_add (hd₀ p.1 u.1 p'.1 h.2.1)
        (listDissipative_draw_le hI D d hd tail head p.2 u.2 p'.2 h.2.2))

/-- **Coupled Open-Component Catalytic Block Return (`coupled_open_catalytic_block_return`, `0` axioms):**
Over a shared substrate `DX` and two open components `D₁`, `D₂` whose individual 1-step draws may
exceed 1-step supplies mid-block, whenever pooled block draws are at most pooled block supplies
(`M.sum w d ≤ M.sum w s`), end-of-block pooled storage does not exceed start-of-block pooled
storage. -/
theorem coupled_open_catalytic_block_return {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) (hCancel : RightCancellative M)
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop)
    (s₀ : U₀ → V) (s₁ : U₁ → V) (s₂ : U₂ → V)
    (d₀ : U₀ → V) (d₁ : U₁ → V) (d₂ : U₂ → V)
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₀ u.1) (DX.outRate u.1 (DX.out p.1 u.1)))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₁ u.2.1) (D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1)))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₂ u.2.2) (D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2)))
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (DX.inRate u.1 (DX.out p.1 u.1)) (d₀ u.1))
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1)) (d₁ u.2.1))
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2)) (d₂ u.2.2))
    {p p' : X₀ × (X₁ × X₂)} {w : List (U₀ × (U₁ × U₂))}
    (hTr : Trace ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) p w p')
    (hReturn :
      M.le (M.sum w (fun u => M.add (d₀ u.1) (M.add (d₁ u.2.1) (d₂ u.2.2))))
        (M.sum w (fun u => M.add (s₀ u.1) (M.add (s₁ u.2.1) (s₂ u.2.2))))) :
    M.le (((coupledOpenNetwork DX D₁ D₂).pooled hI).storage p')
      (((coupledOpenNetwork DX D₁ D₂).pooled hI).storage p) :=
  catalytic_block_return ((coupledOpenNetwork DX D₁ D₂).pooled hI) hI hCancel
    (fun u => M.add (s₀ u.1) (M.add (s₁ u.2.1) (s₂ u.2.2)))
    (fun u => M.add (d₀ u.1) (M.add (d₁ u.2.1) (d₂ u.2.2)))
    (fun _ _ _ h => And.right h)
    (coupled_pooled_supply_le hI DX D₁ D₂ hs₀ hs₁ hs₂)
    (coupled_pooled_draw_le hI DX D₁ D₂ hd₀ hd₁ hd₂)
    hTr hReturn

/-- **Coupled Open-Component Catalytic Block Excursion (`coupled_open_catalytic_block_excursion`, `0` axioms):**
Whenever an in-block prefix has pooled draws bounded by `M.add B (pooled prefix supplies)`,
intermediate pooled storage stays within `M.add (pooled storage at start) B`. -/
theorem coupled_open_catalytic_block_excursion {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) (hCancel : RightCancellative M)
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop)
    (s₀ : U₀ → V) (s₁ : U₁ → V) (s₂ : U₂ → V)
    (d₀ : U₀ → V) (d₁ : U₁ → V) (d₂ : U₂ → V)
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₀ u.1) (DX.outRate u.1 (DX.out p.1 u.1)))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₁ u.2.1) (D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1)))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₂ u.2.2) (D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2)))
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (DX.inRate u.1 (DX.out p.1 u.1)) (d₀ u.1))
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1)) (d₁ u.2.1))
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2)) (d₂ u.2.2))
    {B : V} {p u : X₀ × (X₁ × X₂)} {w : List (U₀ × (U₁ × U₂))}
    (hTr : Trace ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) p w u)
    (hBorrow :
      M.le (M.sum w (fun a => M.add (d₀ a.1) (M.add (d₁ a.2.1) (d₂ a.2.2))))
        (M.add B (M.sum w (fun a => M.add (s₀ a.1) (M.add (s₁ a.2.1) (s₂ a.2.2)))))) :
    M.le (((coupledOpenNetwork DX D₁ D₂).pooled hI).storage u)
      (M.add (((coupledOpenNetwork DX D₁ D₂).pooled hI).storage p) B) :=
  catalytic_block_excursion ((coupledOpenNetwork DX D₁ D₂).pooled hI) hI hCancel
    (fun a => M.add (s₀ a.1) (M.add (s₁ a.2.1) (s₂ a.2.2)))
    (fun a => M.add (d₀ a.1) (M.add (d₁ a.2.1) (d₂ a.2.2)))
    (fun _ _ _ h => And.right h)
    (coupled_pooled_supply_le hI DX D₁ D₂ hs₀ hs₁ hs₂)
    (coupled_pooled_draw_le hI DX D₁ D₂ hd₀ hd₁ hd₂)
    hTr hBorrow

/-- **Coupled Open-Component Catalytic `Gfp` Viability (`coupled_open_catalytic_gfp_viability`, `0` axioms):**
For a shared substrate `DX` and two open components `D₁, D₂` coupled under `Allowed` over any
`Strict σ` (which allows stride `1` as well as every stride-`≥ 2` schedule `StrideGeTwo σ`), pooled
block-boundary return (`hReturn`) plus an in-block borrow bound `B` (`hBorrow`) certifies
`Modal.Closed`, eternal `Modal.Gfp`, and `Viability.Kernel` for `guard`. -/
theorem coupled_open_catalytic_gfp_viability {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) (hCancel : RightCancellative M)
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop)
    {σ : Nat → Nat} (hStrict : Strict σ)
    {Epoch : Nat → (X₀ × (X₁ × X₂)) → Prop}
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ : U₀ → V) (s₁ : U₁ → V) (s₂ : U₂ → V)
    (d₀ : U₀ → V) (d₁ : U₁ → V) (d₂ : U₂ → V)
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₀ u.1) (DX.outRate u.1 (DX.out p.1 u.1)))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₁ u.2.1) (D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1)))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₂ u.2.2) (D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2)))
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (DX.inRate u.1 (DX.out p.1 u.1)) (d₀ u.1))
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1)) (d₁ u.2.1))
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2)) (d₂ u.2.2))
    (R B : V)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) p₀ w p' →
      M.le (M.sum w (fun u => M.add (d₀ u.1) (M.add (d₁ u.2.1) (d₂ u.2.2))))
        (M.sum w (fun u => M.add (s₀ u.1) (M.add (s₁ u.2.1) (s₂ u.2.2)))))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) p₀ w u →
      M.le (M.sum w (fun a => M.add (d₀ a.1) (M.add (d₁ a.2.1) (d₂ a.2.2))))
        (M.add B (M.sum w (fun a => M.add (s₀ a.1) (M.add (s₁ a.2.1) (s₂ a.2.2))))))
    {guard : (X₀ × (X₁ × X₂)) → Prop}
    (hSound : ∀ p, ((coupledOpenNetwork DX D₁ D₂).pooled hI).sublevel (M.add R B) p → guard p)
    {p₀ : X₀ × (X₁ × X₂)} (hEp₀ : Epoch (σ 0) p₀)
    (hSub₀ : ((coupledOpenNetwork DX D₁ D₂).pooled hI).sublevel R p₀) :
    Closed (((coupledOpenNetwork DX D₁ D₂).pooled hI).allowedStepRel Allowed)
      (catalyticBlockSet ((coupledOpenNetwork DX D₁ D₂).pooled hI) Allowed σ Epoch R) ∧
    Gfp (guardBoxOp (((coupledOpenNetwork DX D₁ D₂).pooled hI).allowedStepRel Allowed) guard) p₀ ∧
    Viability.Kernel ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) guard p₀ :=
  network_catalytic_block_gfp_viability (coupledOpenNetwork DX D₁ D₂) hI hCancel hStrict hEpochStep
    (fun u => M.add (s₀ u.1) (M.add (s₁ u.2.1) (s₂ u.2.2)))
    (fun u => M.add (d₀ u.1) (M.add (d₁ u.2.1) (d₂ u.2.2)))
    (coupled_pooled_supply_le hI DX D₁ D₂ hs₀ hs₁ hs₂)
    (coupled_pooled_draw_le hI DX D₁ D₂ hd₀ hd₁ hd₂)
    R B hReturn hBorrow hSound hEp₀ hSub₀

/-- Stride-`≥ 2` specialization of `coupled_open_catalytic_gfp_viability` taking
`hStride : StrideGeTwo σ` (`∀ k, 2 ≤ σ (k + 1) - σ k`) explicitly. -/
theorem coupled_open_catalytic_stride_ge_two_gfp_viability
    {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) (hCancel : RightCancellative M)
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop)
    {σ : Nat → Nat} (hStride : StrideGeTwo σ)
    {Epoch : Nat → (X₀ × (X₁ × X₂)) → Prop}
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ : U₀ → V) (s₁ : U₁ → V) (s₂ : U₂ → V)
    (d₀ : U₀ → V) (d₁ : U₁ → V) (d₂ : U₂ → V)
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₀ u.1) (DX.outRate u.1 (DX.out p.1 u.1)))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₁ u.2.1) (D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1)))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (s₂ u.2.2) (D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2)))
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (DX.inRate u.1 (DX.out p.1 u.1)) (d₀ u.1))
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1)) (d₁ u.2.1))
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2)) (d₂ u.2.2))
    (R B : V)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) p₀ w p' →
      M.le (M.sum w (fun u => M.add (d₀ u.1) (M.add (d₁ u.2.1) (d₂ u.2.2))))
        (M.sum w (fun u => M.add (s₀ u.1) (M.add (s₁ u.2.1) (s₂ u.2.2)))))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) p₀ w u →
      M.le (M.sum w (fun a => M.add (d₀ a.1) (M.add (d₁ a.2.1) (d₂ a.2.2))))
        (M.add B (M.sum w (fun a => M.add (s₀ a.1) (M.add (s₁ a.2.1) (s₂ a.2.2))))))
    {guard : (X₀ × (X₁ × X₂)) → Prop}
    (hSound : ∀ p, ((coupledOpenNetwork DX D₁ D₂).pooled hI).sublevel (M.add R B) p → guard p)
    {p₀ : X₀ × (X₁ × X₂)} (hEp₀ : Epoch (σ 0) p₀)
    (hSub₀ : ((coupledOpenNetwork DX D₁ D₂).pooled hI).sublevel R p₀) :
    Closed (((coupledOpenNetwork DX D₁ D₂).pooled hI).allowedStepRel Allowed)
      (catalyticBlockSet ((coupledOpenNetwork DX D₁ D₂).pooled hI) Allowed σ Epoch R) ∧
    Gfp (guardBoxOp (((coupledOpenNetwork DX D₁ D₂).pooled hI).allowedStepRel Allowed) guard) p₀ ∧
    Viability.Kernel ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) guard p₀ :=
  coupled_open_catalytic_gfp_viability hI hCancel DX D₁ D₂ Allowed (strideGeTwo_strict hStride)
    hEpochStep s₀ s₁ s₂ d₀ d₁ d₂ hs₀ hs₁ hs₂ hd₀ hd₁ hd₂ R B hReturn hBorrow hSound hEp₀ hSub₀

/-- **`N`-Component List Open Catalytic `Gfp` Viability (`list_open_catalytic_gfp_viability`, `0` axioms):**
Over a shared substrate `DX` and `N` open components `D : α → DiscreteDissipative V M S U Y`
indexed by `head :: tail`, per-component supply/draw bounds (`hs, hd`) lift along
`listOpenNetwork` + `Network.pooled`, certifying `Modal.Closed`, eternal `Modal.Gfp`, and
`Viability.Kernel` from pooled block-boundary return and in-block borrow bound `B`. -/
theorem list_open_catalytic_gfp_viability {V : Type u} {M : DissipativeOpen.OrderedScale V}
    (hI : DissipativeOpen.Interchange M) (hCancel : RightCancellative M)
    {α X₀ U₀ Y₀ S U Y : Type}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D : α → DiscreteDissipative V M S U Y) (head : α) (tail : List α)
    (Allowed : (X₀ × OpenComposition.ListCarrier S tail) →
      (U₀ × OpenComposition.ListCarrier U tail) → Prop)
    {σ : Nat → Nat} (hStrict : Strict σ)
    {Epoch : Nat → (X₀ × OpenComposition.ListCarrier S tail) → Prop}
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ : U₀ → V) (d₀ : U₀ → V) (s d : α → U → V)
    (hs₀ : ∀ x u x', DX.step x u x' → M.le (s₀ u) (DX.outRate u (DX.out x u)))
    (hd₀ : ∀ x u x', DX.step x u x' → M.le (DX.inRate u (DX.out x u)) (d₀ u))
    (hs : ∀ i x u x', (D i).step x u x' → M.le (s i u) ((D i).outRate u ((D i).out x u)))
    (hd : ∀ i x u x', (D i).step x u x' → M.le ((D i).inRate u ((D i).out x u)) (d i u))
    (R B : V)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed) p₀ w p' →
      M.le (M.sum w (fun u => M.add (d₀ u.1) (listInputSum M d head tail u.2)))
        (M.sum w (fun u => M.add (s₀ u.1) (listInputSum M s head tail u.2))))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed) p₀ w u →
      M.le (M.sum w (fun a => M.add (d₀ a.1) (listInputSum M d head tail a.2)))
        (M.add B (M.sum w (fun a => M.add (s₀ a.1) (listInputSum M s head tail a.2)))))
    {guard : (X₀ × OpenComposition.ListCarrier S tail) → Prop}
    (hSound : ∀ p, ((listOpenNetwork hI DX D head tail).pooled hI).sublevel (M.add R B) p → guard p)
    {p₀ : X₀ × OpenComposition.ListCarrier S tail} (hEp₀ : Epoch (σ 0) p₀)
    (hSub₀ : ((listOpenNetwork hI DX D head tail).pooled hI).sublevel R p₀) :
    Closed (((listOpenNetwork hI DX D head tail).pooled hI).allowedStepRel Allowed)
      (catalyticBlockSet ((listOpenNetwork hI DX D head tail).pooled hI) Allowed σ Epoch R) ∧
    Gfp (guardBoxOp (((listOpenNetwork hI DX D head tail).pooled hI).allowedStepRel Allowed) guard) p₀ ∧
    Viability.Kernel ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed) guard p₀ :=
  network_catalytic_block_gfp_viability (listOpenNetwork hI DX D head tail) hI hCancel hStrict
    hEpochStep
    (fun u => M.add (s₀ u.1) (listInputSum M s head tail u.2))
    (fun u => M.add (d₀ u.1) (listInputSum M d head tail u.2))
    (list_pooled_supply_le hI DX D head tail hs₀ hs)
    (list_pooled_draw_le hI DX D head tail hd₀ hd)
    R B hReturn hBorrow hSound hEp₀ hSub₀

/-! ## 3. Bridge to `PathLaxSim` / `LaxSim` onto Block-Boundary Macro Processes -/

/-- **Generic Catalytic Block `PathLaxSim` Bridge (`catalytic_to_pathLaxSim`, `0` axioms):**
Lifts any `DiscreteDissipative Nat natOrderedScale` component obeying block return `hReturn` and
borrow bound `hBorrow` to a `PathLaxSim` onto any block-boundary macro process `R_macro` carrying a
macro storage projection `storQ : Q → Nat` with `storQ (π x) = D.storage x`, non-shrinking macro
steps (`storQ q ≤ storQ q'`), and macro path `mid : Q → Nat → Q` obeying `storQ q ≤ storQ (mid q i)`
over `SlackDist.pullback storQ SlackDist.rise` (`α = id`, `β = id`, `ε = 0`, `η = B`). -/
def catalytic_to_pathLaxSim {X : Type v} {U : Type w} {Y : Type z} {Q : Type} {B_macro : Type}
    (D : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X U Y)
    {Allowed : X → U → Prop} (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → X → Prop)
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → Nat)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → s u ≤ D.outRate u (D.out x u))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → D.inRate u (D.out x u) ≤ d u)
    (B : Nat)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' →
      DissipativeOpen.natOrderedScale.sum w d ≤ DissipativeOpen.natOrderedScale.sum w s)
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w u →
      DissipativeOpen.natOrderedScale.sum w d ≤ B + DissipativeOpen.natOrderedScale.sum w s)
    (R_macro : Process Q B_macro) (π : X → Q) (storQ : Q → Nat)
    (hStor : ∀ x, storQ (π x) = D.storage x)
    (EpochQ : Nat → Q → Prop)
    (_hStartQ : ∃ q₀, EpochQ 0 q₀)
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', R_macro.step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q')
    (mid : Q → Nat → Q)
    (hMid : ∀ q i, storQ q ≤ storQ (mid q i)) :
    PathLaxSim (D.toProcess Allowed) R_macro π σ (SlackDist.pullback storQ SlackDist.rise) where
  strict := hStrict
  Epoch := Epoch
  EpochQ := EpochQ
  epoch_step := hEpochStep
  α := id
  β := id
  α_mono h := h
  β_mono h := h
  ε := 0
  η := B
  mid := mid
  sim_block k x₀ q r w x' hEp hEpQ hDist hLen hTr := by
    have hRet : D.storage x' ≤ D.storage x₀ :=
      catalytic_block_return D DissipativeOpen.natOrderedScale_interchange
        DissipativeOpen.natOrderedScale_rightCancellative s d
        (fun _ _ _ h => And.right h) hs hd hTr (hReturn k x₀ w x' hEp hLen hTr)
    have hDist' : D.storage x₀ - storQ q ≤ r := by
      have h0 : storQ (π x₀) - storQ q ≤ r := hDist
      rwa [hStor x₀] at h0
    have hLe : D.storage x₀ ≤ storQ q + r :=
      Nat.le_trans (CoreHelpers.le_sub_add_nat (D.storage x₀) (storQ q))
        (Nat.add_comm (D.storage x₀ - storQ q) (storQ q) ▸ Nat.add_le_add_left hDist' (storQ q))
    obtain ⟨b, q', hStepQ, hEpQ', hStorLe⟩ := hMacroStep k q hEpQ
    refine ⟨b, q', hStepQ, hEpQ', ?_⟩
    show storQ (π x') - storQ q' ≤ r + 0
    rw [hStor x', Nat.add_zero]
    exact Naturals.sub_le_of_le_add
      (Nat.le_trans hRet (Nat.le_trans hLe (Nat.add_le_add_right hStorLe r)))
  excursion k x₀ q r w₁ u hEp _ hDist hLt hTr := by
    have hExc : D.storage u ≤ D.storage x₀ + B :=
      catalytic_block_excursion D DissipativeOpen.natOrderedScale_interchange
        DissipativeOpen.natOrderedScale_rightCancellative s d
        (fun _ _ _ h => And.right h) hs hd hTr (hBorrow k x₀ w₁ u hEp hLt hTr)
    have hDist' : D.storage x₀ - storQ q ≤ r := by
      have h0 : storQ (π x₀) - storQ q ≤ r := hDist
      rwa [hStor x₀] at h0
    have hLe : D.storage x₀ ≤ storQ q + r :=
      Nat.le_trans (CoreHelpers.le_sub_add_nat (D.storage x₀) (storQ q))
        (Nat.add_comm (D.storage x₀ - storQ q) (storQ q) ▸ Nat.add_le_add_left hDist' (storQ q))
    have hBound : D.storage u ≤ storQ (mid q w₁.length) + (r + B) :=
      Nat.le_trans hExc
        (Nat.le_trans (Nat.add_le_add_right hLe B)
          (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc (storQ q) r B))
            (Nat.add_le_add_right (hMid q w₁.length) (r + B))))
    show storQ (π u) - storQ (mid q w₁.length) ≤ r + B
    rw [hStor u]
    exact Naturals.sub_le_of_le_add hBound

/-- Non-vacuity witness for `EpochQ`: starting from `hStartQ : ∃ q₀, EpochQ 0 q₀`, `hMacroStep`
yields an inhabited `EpochQ k` state and a live `R_macro` transition at every block index `k`. -/
theorem catalytic_macro_epoch_live {Q B_macro : Type}
    (R_macro : Process Q B_macro) (storQ : Q → Nat) (EpochQ : Nat → Q → Prop)
    (hStartQ : ∃ q₀, EpochQ 0 q₀)
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', R_macro.step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q') :
    ∀ k : Nat, ∃ q, EpochQ k q ∧ ∃ b q', R_macro.step q b q' ∧ EpochQ (k + 1) q'
  | 0 =>
    let ⟨q₀, hq₀⟩ := hStartQ
    let ⟨b, q', hStep, hq', _⟩ := hMacroStep 0 q₀ hq₀
    ⟨q₀, hq₀, b, q', hStep, hq'⟩
  | k + 1 =>
    let ⟨_, _, _, q₁, _, hq₁⟩ := catalytic_macro_epoch_live R_macro storQ EpochQ hStartQ hMacroStep k
    let ⟨b, q₂, hStep, hq₂, _⟩ := hMacroStep (k + 1) q₁ hq₁
    ⟨q₁, hq₁, b, q₂, hStep, hq₂⟩

/-- **Generic Catalytic `PathLaxSim` Kernel Transfer (`catalytic_path_kernel`, `0` axioms):**
Shared `path_lax_kernel_of_certificate` transfer at `Δ = 0` for any `DiscreteDissipative`
component over `natOrderedScale`. -/
theorem catalytic_path_kernel
    {X : Type v} {U : Type w} {Y : Type z} {Q B_macro : Type}
    (D : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X U Y)
    {Allowed : X → U → Prop} (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → X → Prop)
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → Nat)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → s u ≤ D.outRate u (D.out x u))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → D.inRate u (D.out x u) ≤ d u)
    (B B_mid R : Nat)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' →
      DissipativeOpen.natOrderedScale.sum w d ≤ DissipativeOpen.natOrderedScale.sum w s)
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w u →
      DissipativeOpen.natOrderedScale.sum w d ≤ B + DissipativeOpen.natOrderedScale.sum w s)
    (R_macro : Process Q B_macro) (π : X → Q) (storQ : Q → Nat)
    (hStor : ∀ x, storQ (π x) = D.storage x)
    (EpochQ : Nat → Q → Prop)
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', R_macro.step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q')
    (mid : Q → Nat → Q)
    (hMid : ∀ q i, storQ q ≤ storQ (mid q i) ∧ storQ (mid q i) ≤ storQ q + B_mid)
    {guardQ KQ : Q → Prop} (certQ : Viability.Certificate R_macro guardQ KQ)
    (hGuardQ : ∀ q, guardQ q → storQ q ≤ R)
    {guard : X → Prop} (hSound : ∀ x, D.storage x ≤ R + (B_mid + B) → guard x)
    {x₀ : X} (hEp₀ : Epoch (σ 0) x₀) (hEpQ₀ : EpochQ 0 (π x₀)) (hInit : KQ (π x₀)) :
    Viability.Kernel (D.toProcess Allowed) guard x₀ :=
  path_lax_kernel_of_certificate
    (catalytic_to_pathLaxSim D σ hStrict Epoch hEpochStep s d hs hd B hReturn hBorrow
      R_macro π storQ hStor EpochQ ⟨π x₀, hEpQ₀⟩ hMacroStep mid (fun q i => (hMid q i).1))
    certQ 0 (Nat.le_refl 0)
    (fun q i u hq _ hDist => by
      have hDist' : storQ (π u) - storQ (mid q i) ≤ B :=
        Nat.le_trans hDist (Nat.le_of_eq (Nat.zero_add B))
      have hLeMid : D.storage u ≤ storQ (mid q i) + B := by
        rw [← hStor u]
        exact Nat.le_trans (CoreHelpers.le_sub_add_nat (storQ (π u)) (storQ (mid q i)))
          (Nat.add_comm (storQ (π u) - storQ (mid q i)) (storQ (mid q i)) ▸
            Nat.add_le_add_left hDist' (storQ (mid q i)))
      have hLeQ : storQ (mid q i) + B ≤ storQ q + (B_mid + B) :=
        Nat.le_trans (Nat.add_le_add_right (hMid q i).2 B)
          (Nat.le_of_eq (Nat.add_assoc (storQ q) B_mid B))
      exact hSound u (Nat.le_trans hLeMid
        (Nat.le_trans hLeQ (Nat.add_le_add_right (hGuardQ q hq) (B_mid + B)))))
    hEp₀ hEpQ₀ hInit

/-- **Coupled Open-Component Bridge to `PathLaxSim` (`coupled_catalytic_to_pathLaxSim`, `0` axioms):**
Constructs a genuine `PathLaxSim` over any strict schedule `σ` (including stride `≥ 2`) for the
pooled coupled open system `DX ⊕ (D₁ ⊕ D₂)` onto any block-boundary macro process `R_macro`. -/
def coupled_catalytic_to_pathLaxSim
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    {Q B_macro : Type}
    (DX : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₂ U₂ Y₂)
    {Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop}
    (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → (X₀ × (X₁ × X₂)) → Prop)
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ : U₀ → Nat) (s₁ : U₁ → Nat) (s₂ : U₂ → Nat)
    (d₀ : U₀ → Nat) (d₁ : U₁ → Nat) (d₂ : U₂ → Nat)
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₀ u.1 ≤ DX.outRate u.1 (DX.out p.1 u.1))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₁ u.2.1 ≤ D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₂ u.2.2 ≤ D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2))
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      DX.inRate u.1 (DX.out p.1 u.1) ≤ d₀ u.1)
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1) ≤ d₁ u.2.1)
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2) ≤ d₂ u.2.2)
    (B : Nat)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w p' →
      DissipativeOpen.natOrderedScale.sum w (fun u => d₀ u.1 + (d₁ u.2.1 + d₂ u.2.2)) ≤
        DissipativeOpen.natOrderedScale.sum w (fun u => s₀ u.1 + (s₁ u.2.1 + s₂ u.2.2)))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w u →
      DissipativeOpen.natOrderedScale.sum w (fun a => d₀ a.1 + (d₁ a.2.1 + d₂ a.2.2)) ≤
        B + DissipativeOpen.natOrderedScale.sum w (fun a => s₀ a.1 + (s₁ a.2.1 + s₂ a.2.2)))
    (R_macro : Process Q B_macro) (π : (X₀ × (X₁ × X₂)) → Q) (storQ : Q → Nat)
    (hStor : ∀ p, storQ (π p) =
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange).storage p)
    (EpochQ : Nat → Q → Prop)
    (_hStartQ : ∃ q₀, EpochQ 0 q₀)
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', R_macro.step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q')
    (mid : Q → Nat → Q)
    (hMid : ∀ q i, storQ q ≤ storQ (mid q i)) :
    PathLaxSim
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed)
      R_macro π σ (SlackDist.pullback storQ SlackDist.rise) :=
  catalytic_to_pathLaxSim
    ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange)
    σ hStrict Epoch hEpochStep
    (fun u => s₀ u.1 + (s₁ u.2.1 + s₂ u.2.2))
    (fun u => d₀ u.1 + (d₁ u.2.1 + d₂ u.2.2))
    (coupled_pooled_supply_le DissipativeOpen.natOrderedScale_interchange DX D₁ D₂ hs₀ hs₁ hs₂)
    (coupled_pooled_draw_le DissipativeOpen.natOrderedScale_interchange DX D₁ D₂ hd₀ hd₁ hd₂)
    B hReturn hBorrow R_macro π storQ hStor EpochQ _hStartQ hMacroStep mid hMid

/-- **Coupled Open-Component Kernel via `path_lax_kernel_of_certificate` (`coupled_catalytic_path_kernel`, `0` axioms):**
Certifies `Viability.Kernel` directly at `Δ = 0` from `coupled_catalytic_to_pathLaxSim` and a macro
`Viability.Certificate` on `R_macro`. -/
theorem coupled_catalytic_path_kernel
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    {Q B_macro : Type}
    (DX : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₂ U₂ Y₂)
    {Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop}
    (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → (X₀ × (X₁ × X₂)) → Prop)
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ : U₀ → Nat) (s₁ : U₁ → Nat) (s₂ : U₂ → Nat)
    (d₀ : U₀ → Nat) (d₁ : U₁ → Nat) (d₂ : U₂ → Nat)
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₀ u.1 ≤ DX.outRate u.1 (DX.out p.1 u.1))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₁ u.2.1 ≤ D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₂ u.2.2 ≤ D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2))
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      DX.inRate u.1 (DX.out p.1 u.1) ≤ d₀ u.1)
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1) ≤ d₁ u.2.1)
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2) ≤ d₂ u.2.2)
    (B B_mid R : Nat)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w p' →
      DissipativeOpen.natOrderedScale.sum w (fun u => d₀ u.1 + (d₁ u.2.1 + d₂ u.2.2)) ≤
        DissipativeOpen.natOrderedScale.sum w (fun u => s₀ u.1 + (s₁ u.2.1 + s₂ u.2.2)))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w u →
      DissipativeOpen.natOrderedScale.sum w (fun a => d₀ a.1 + (d₁ a.2.1 + d₂ a.2.2)) ≤
        B + DissipativeOpen.natOrderedScale.sum w (fun a => s₀ a.1 + (s₁ a.2.1 + s₂ a.2.2)))
    (R_macro : Process Q B_macro) (π : (X₀ × (X₁ × X₂)) → Q) (storQ : Q → Nat)
    (hStor : ∀ p, storQ (π p) =
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange).storage p)
    (EpochQ : Nat → Q → Prop)
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', R_macro.step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q')
    (mid : Q → Nat → Q)
    (hMid : ∀ q i, storQ q ≤ storQ (mid q i) ∧ storQ (mid q i) ≤ storQ q + B_mid)
    {guardQ KQ : Q → Prop} (certQ : Viability.Certificate R_macro guardQ KQ)
    (hGuardQ : ∀ q, guardQ q → storQ q ≤ R)
    {guard : (X₀ × (X₁ × X₂)) → Prop}
    (hSound : ∀ p,
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange).storage p ≤
        R + (B_mid + B) → guard p)
    {p₀ : X₀ × (X₁ × X₂)} (hEp₀ : Epoch (σ 0) p₀) (hEpQ₀ : EpochQ 0 (π p₀))
    (hInit : KQ (π p₀)) :
    Viability.Kernel
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed)
      guard p₀ :=
  catalytic_path_kernel
    ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange)
    σ hStrict Epoch hEpochStep
    (fun u => s₀ u.1 + (s₁ u.2.1 + s₂ u.2.2))
    (fun u => d₀ u.1 + (d₁ u.2.1 + d₂ u.2.2))
    (coupled_pooled_supply_le DissipativeOpen.natOrderedScale_interchange DX D₁ D₂ hs₀ hs₁ hs₂)
    (coupled_pooled_draw_le DissipativeOpen.natOrderedScale_interchange DX D₁ D₂ hd₀ hd₁ hd₂)
    B B_mid R hReturn hBorrow R_macro π storQ hStor EpochQ hMacroStep mid hMid certQ hGuardQ
    hSound hEp₀ hEpQ₀ hInit

/-- **Coupled Open-Component Bridge to `LaxSim` (`coupled_catalytic_to_laxSim`, `0` axioms):**
Specializes the macro path to the constant path (`mid q _ := q`) with `EpochQ` projected via
`hEpochProj`, yielding a `LaxSim` onto `R_macro` whose `lax_kernel_of_certificate` certifies
`Viability.Kernel`. -/
def coupled_catalytic_to_laxSim
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    {Q B_macro : Type}
    (DX : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₂ U₂ Y₂)
    {Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop}
    (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → (X₀ × (X₁ × X₂)) → Prop)
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ : U₀ → Nat) (s₁ : U₁ → Nat) (s₂ : U₂ → Nat)
    (d₀ : U₀ → Nat) (d₁ : U₁ → Nat) (d₂ : U₂ → Nat)
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₀ u.1 ≤ DX.outRate u.1 (DX.out p.1 u.1))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₁ u.2.1 ≤ D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₂ u.2.2 ≤ D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2))
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      DX.inRate u.1 (DX.out p.1 u.1) ≤ d₀ u.1)
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1) ≤ d₁ u.2.1)
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2) ≤ d₂ u.2.2)
    (B : Nat)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w p' →
      DissipativeOpen.natOrderedScale.sum w (fun u => d₀ u.1 + (d₁ u.2.1 + d₂ u.2.2)) ≤
        DissipativeOpen.natOrderedScale.sum w (fun u => s₀ u.1 + (s₁ u.2.1 + s₂ u.2.2)))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w u →
      DissipativeOpen.natOrderedScale.sum w (fun a => d₀ a.1 + (d₁ a.2.1 + d₂ a.2.2)) ≤
        B + DissipativeOpen.natOrderedScale.sum w (fun a => s₀ a.1 + (s₁ a.2.1 + s₂ a.2.2)))
    (R_macro : Process Q B_macro) (π : (X₀ × (X₁ × X₂)) → Q) (storQ : Q → Nat)
    (hStor : ∀ p, storQ (π p) =
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange).storage p)
    (EpochQ : Nat → Q → Prop)
    (_hStartQ : ∃ q₀, EpochQ 0 q₀)
    (hEpochProj : ∀ k p, Epoch (σ k) p → EpochQ k (π p))
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', R_macro.step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q') :
    LaxSim
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed)
      R_macro π σ (SlackDist.pullback storQ SlackDist.rise) :=
  let ps := coupled_catalytic_to_pathLaxSim DX D₁ D₂ σ hStrict Epoch hEpochStep
    s₀ s₁ s₂ d₀ d₁ d₂ hs₀ hs₁ hs₂ hd₀ hd₁ hd₂ B hReturn hBorrow
    R_macro π storQ hStor EpochQ _hStartQ hMacroStep (fun q _ => q) (fun q _ => Nat.le_refl (storQ q))
  { strict := ps.strict
    Epoch := ps.Epoch
    EpochQ := ps.EpochQ
    epoch_step := ps.epoch_step
    epoch_proj := hEpochProj
    α := ps.α
    β := ps.β
    α_mono := ps.α_mono
    β_mono := ps.β_mono
    β_ge_id := fun r => Nat.le_refl r
    ε := ps.ε
    η := ps.η
    sim_block := ps.sim_block
    excursion := ps.excursion }

/-- **Coupled Open-Component Kernel via `lax_kernel_of_certificate` (`coupled_catalytic_lax_kernel`, `0` axioms):**
Certifies `Viability.Kernel` directly at `Δ = 0` from `coupled_catalytic_to_laxSim` and a macro
`Viability.Certificate` on `R_macro`. -/
theorem coupled_catalytic_lax_kernel
    {X₀ : Type v₀} {U₀ : Type w₀} {Y₀ : Type z₀}
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    {Q B_macro : Type}
    (DX : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₀ U₀ Y₀)
    (D₁ : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₂ U₂ Y₂)
    {Allowed : (X₀ × (X₁ × X₂)) → (U₀ × (U₁ × U₂)) → Prop}
    (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → (X₀ × (X₁ × X₂)) → Prop)
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ : U₀ → Nat) (s₁ : U₁ → Nat) (s₂ : U₂ → Nat)
    (d₀ : U₀ → Nat) (d₁ : U₁ → Nat) (d₂ : U₂ → Nat)
    (hs₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₀ u.1 ≤ DX.outRate u.1 (DX.out p.1 u.1))
    (hs₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₁ u.2.1 ≤ D₁.outRate u.2.1 (D₁.out p.2.1 u.2.1))
    (hs₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      s₂ u.2.2 ≤ D₂.outRate u.2.2 (D₂.out p.2.2 u.2.2))
    (hd₀ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      DX.inRate u.1 (DX.out p.1 u.1) ≤ d₀ u.1)
    (hd₁ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      D₁.inRate u.2.1 (D₁.out p.2.1 u.2.1) ≤ d₁ u.2.1)
    (hd₂ : ∀ p u p', ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      D₂.inRate u.2.2 (D₂.out p.2.2 u.2.2) ≤ d₂ u.2.2)
    (B R : Nat)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w p' →
      DissipativeOpen.natOrderedScale.sum w (fun u => d₀ u.1 + (d₁ u.2.1 + d₂ u.2.2)) ≤
        DissipativeOpen.natOrderedScale.sum w (fun u => s₀ u.1 + (s₁ u.2.1 + s₂ u.2.2)))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w u →
      DissipativeOpen.natOrderedScale.sum w (fun a => d₀ a.1 + (d₁ a.2.1 + d₂ a.2.2)) ≤
        B + DissipativeOpen.natOrderedScale.sum w (fun a => s₀ a.1 + (s₁ a.2.1 + s₂ a.2.2)))
    (R_macro : Process Q B_macro) (π : (X₀ × (X₁ × X₂)) → Q) (storQ : Q → Nat)
    (hStor : ∀ p, storQ (π p) =
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange).storage p)
    (EpochQ : Nat → Q → Prop)
    (hEpochProj : ∀ k p, Epoch (σ k) p → EpochQ k (π p))
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', R_macro.step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q')
    {guardQ KQ : Q → Prop} (certQ : Viability.Certificate R_macro guardQ KQ)
    (hGuardQ : ∀ q, guardQ q → storQ q ≤ R)
    {guard : (X₀ × (X₁ × X₂)) → Prop}
    (hSound : ∀ p,
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange).storage p ≤
        R + B → guard p)
    {p₀ : X₀ × (X₁ × X₂)} (hEp₀ : Epoch (σ 0) p₀) (hInit : KQ (π p₀)) :
    Viability.Kernel
      ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed)
      guard p₀ :=
  lax_kernel_of_certificate
    (coupled_catalytic_to_laxSim DX D₁ D₂ σ hStrict Epoch hEpochStep
      s₀ s₁ s₂ d₀ d₁ d₂ hs₀ hs₁ hs₂ hd₀ hd₁ hd₂ B hReturn hBorrow
      R_macro π storQ hStor EpochQ ⟨π p₀, hEpochProj 0 p₀ hEp₀⟩ hEpochProj hMacroStep)
    certQ 0 (Nat.le_refl 0)
    (fun q u hq hDist => by
      have hDist' : storQ (π u) - storQ q ≤ B :=
        Nat.le_trans hDist (Nat.le_of_eq (Nat.zero_add B))
      have hLe :
          ((coupledOpenNetwork DX D₁ D₂).pooled DissipativeOpen.natOrderedScale_interchange).storage u ≤
            storQ q + B := by
        rw [← hStor u]
        exact Nat.le_trans (CoreHelpers.le_sub_add_nat (storQ (π u)) (storQ q))
          (Nat.add_comm (storQ (π u) - storQ q) (storQ q) ▸
            Nat.add_le_add_left hDist' (storQ q))
      exact hSound u (Nat.le_trans hLe (Nat.add_le_add_right (hGuardQ q hq) B)))
    hEp₀ hInit

/-- **`N`-Component List Bridge to `PathLaxSim` onto `closedMacroProcess RX (listPortProcess R head tail) drawQ` (`list_catalytic_to_pathLaxSim`, `0` axioms):**
Bridges the pooled `N`-component + shared substrate system `(listOpenNetwork ...).pooled` onto
`closedMacroProcess RX (listPortProcess R head tail) (composeListDrawQ drawQ head tail)`. -/
def list_catalytic_to_pathLaxSim
    {α X₀ U₀ Y₀ S U Y Ext QX Q BX BQ : Type}
    (DX : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₀ U₀ Y₀)
    (D : α → DiscreteDissipative Nat DissipativeOpen.natOrderedScale S U Y)
    (head : α) (tail : List α)
    {Allowed : (X₀ × OpenComposition.ListCarrier S tail) →
      (U₀ × OpenComposition.ListCarrier U tail) → Prop}
    (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → (X₀ × OpenComposition.ListCarrier S tail) → Prop)
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ d₀ : U₀ → Nat) (s d : α → U → Nat)
    (hs₀ : ∀ x u x', DX.step x u x' → s₀ u ≤ DX.outRate u (DX.out x u))
    (hd₀ : ∀ x u x', DX.step x u x' → DX.inRate u (DX.out x u) ≤ d₀ u)
    (hs : ∀ i x u x', (D i).step x u x' → s i u ≤ (D i).outRate u ((D i).out x u))
    (hd : ∀ i x u x', (D i).step x u x' → (D i).inRate u ((D i).out x u) ≤ d i u)
    (B : Nat)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w p' →
      DissipativeOpen.natOrderedScale.sum w
        (fun u => d₀ u.1 + listInputSum DissipativeOpen.natOrderedScale d head tail u.2) ≤
      DissipativeOpen.natOrderedScale.sum w
        (fun u => s₀ u.1 + listInputSum DissipativeOpen.natOrderedScale s head tail u.2))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w u →
      DissipativeOpen.natOrderedScale.sum w
        (fun a => d₀ a.1 + listInputSum DissipativeOpen.natOrderedScale d head tail a.2) ≤
      B + DissipativeOpen.natOrderedScale.sum w
        (fun a => s₀ a.1 + listInputSum DissipativeOpen.natOrderedScale s head tail a.2))
    (RX : Process QX ((Ext → Nat) × BX))
    (R : α → Process Q (QX × BQ))
    (drawQ : α → Q → Ext → Nat)
    (π : (X₀ × OpenComposition.ListCarrier S tail) → (QX × OpenComposition.ListCarrier Q tail))
    (storQ : (QX × OpenComposition.ListCarrier Q tail) → Nat)
    (hStor : ∀ p, storQ (π p) =
      ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange).storage p)
    (EpochQ : Nat → (QX × OpenComposition.ListCarrier Q tail) → Prop)
    (_hStartQ : ∃ q₀, EpochQ 0 q₀)
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', (closedMacroProcess RX (listPortProcess R head tail)
        (composeListDrawQ drawQ head tail)).step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q')
    (mid : (QX × OpenComposition.ListCarrier Q tail) → Nat → (QX × OpenComposition.ListCarrier Q tail))
    (hMid : ∀ q i, storQ q ≤ storQ (mid q i)) :
    PathLaxSim
      ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed)
      (closedMacroProcess RX (listPortProcess R head tail) (composeListDrawQ drawQ head tail))
      π σ (SlackDist.pullback storQ SlackDist.rise) :=
  catalytic_to_pathLaxSim
    ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
      DissipativeOpen.natOrderedScale_interchange)
    σ hStrict Epoch hEpochStep
    (fun u => s₀ u.1 + listInputSum DissipativeOpen.natOrderedScale s head tail u.2)
    (fun u => d₀ u.1 + listInputSum DissipativeOpen.natOrderedScale d head tail u.2)
    (list_pooled_supply_le DissipativeOpen.natOrderedScale_interchange DX D head tail hs₀ hs)
    (list_pooled_draw_le DissipativeOpen.natOrderedScale_interchange DX D head tail hd₀ hd)
    B hReturn hBorrow
    (closedMacroProcess RX (listPortProcess R head tail) (composeListDrawQ drawQ head tail))
    π storQ hStor EpochQ _hStartQ hMacroStep mid hMid

/-- **`N`-Component List Kernel via `path_lax_kernel_of_certificate` (`list_catalytic_path_kernel`, `0` axioms):** -/
theorem list_catalytic_path_kernel
    {α X₀ U₀ Y₀ S U Y Ext QX Q BX BQ : Type}
    (DX : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X₀ U₀ Y₀)
    (D : α → DiscreteDissipative Nat DissipativeOpen.natOrderedScale S U Y)
    (head : α) (tail : List α)
    {Allowed : (X₀ × OpenComposition.ListCarrier S tail) →
      (U₀ × OpenComposition.ListCarrier U tail) → Prop}
    (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → (X₀ × OpenComposition.ListCarrier S tail) → Prop)
    (hEpochStep : ∀ t p u p', Epoch t p →
      ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed).step p u p' →
      Epoch (t + 1) p')
    (s₀ d₀ : U₀ → Nat) (s d : α → U → Nat)
    (hs₀ : ∀ x u x', DX.step x u x' → s₀ u ≤ DX.outRate u (DX.out x u))
    (hd₀ : ∀ x u x', DX.step x u x' → DX.inRate u (DX.out x u) ≤ d₀ u)
    (hs : ∀ i x u x', (D i).step x u x' → s i u ≤ (D i).outRate u ((D i).out x u))
    (hd : ∀ i x u x', (D i).step x u x' → (D i).inRate u ((D i).out x u) ≤ d i u)
    (B B_mid R : Nat)
    (hReturn : ∀ k p₀ w p', Epoch (σ k) p₀ → w.length = σ (k + 1) - σ k →
      Trace ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w p' →
      DissipativeOpen.natOrderedScale.sum w
        (fun u => d₀ u.1 + listInputSum DissipativeOpen.natOrderedScale d head tail u.2) ≤
      DissipativeOpen.natOrderedScale.sum w
        (fun u => s₀ u.1 + listInputSum DissipativeOpen.natOrderedScale s head tail u.2))
    (hBorrow : ∀ k p₀ w u, Epoch (σ k) p₀ → w.length < σ (k + 1) - σ k →
      Trace ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed) p₀ w u →
      DissipativeOpen.natOrderedScale.sum w
        (fun a => d₀ a.1 + listInputSum DissipativeOpen.natOrderedScale d head tail a.2) ≤
      B + DissipativeOpen.natOrderedScale.sum w
        (fun a => s₀ a.1 + listInputSum DissipativeOpen.natOrderedScale s head tail a.2))
    (RX : Process QX ((Ext → Nat) × BX))
    (R_list : α → Process Q (QX × BQ))
    (drawQ : α → Q → Ext → Nat)
    (π : (X₀ × OpenComposition.ListCarrier S tail) → (QX × OpenComposition.ListCarrier Q tail))
    (storQ : (QX × OpenComposition.ListCarrier Q tail) → Nat)
    (hStor : ∀ p, storQ (π p) =
      ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange).storage p)
    (EpochQ : Nat → (QX × OpenComposition.ListCarrier Q tail) → Prop)
    (hMacroStep : ∀ k q, EpochQ k q →
      ∃ b q', (closedMacroProcess RX (listPortProcess R_list head tail)
        (composeListDrawQ drawQ head tail)).step q b q' ∧ EpochQ (k + 1) q' ∧ storQ q ≤ storQ q')
    (mid : (QX × OpenComposition.ListCarrier Q tail) → Nat → (QX × OpenComposition.ListCarrier Q tail))
    (hMid : ∀ q i, storQ q ≤ storQ (mid q i) ∧ storQ (mid q i) ≤ storQ q + B_mid)
    {guardQ KQ : (QX × OpenComposition.ListCarrier Q tail) → Prop}
    (certQ : Viability.Certificate
      (closedMacroProcess RX (listPortProcess R_list head tail) (composeListDrawQ drawQ head tail))
      guardQ KQ)
    (hGuardQ : ∀ q, guardQ q → storQ q ≤ R)
    {guard : (X₀ × OpenComposition.ListCarrier S tail) → Prop}
    (hSound : ∀ p,
      ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange).storage p ≤ R + (B_mid + B) → guard p)
    {p₀ : X₀ × OpenComposition.ListCarrier S tail} (hEp₀ : Epoch (σ 0) p₀) (hEpQ₀ : EpochQ 0 (π p₀))
    (hInit : KQ (π p₀)) :
    Viability.Kernel
      ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
        DissipativeOpen.natOrderedScale_interchange |>.toProcess Allowed)
      guard p₀ :=
  catalytic_path_kernel
    ((listOpenNetwork DissipativeOpen.natOrderedScale_interchange DX D head tail).pooled
      DissipativeOpen.natOrderedScale_interchange)
    σ hStrict Epoch hEpochStep
    (fun u => s₀ u.1 + listInputSum DissipativeOpen.natOrderedScale s head tail u.2)
    (fun u => d₀ u.1 + listInputSum DissipativeOpen.natOrderedScale d head tail u.2)
    (list_pooled_supply_le DissipativeOpen.natOrderedScale_interchange DX D head tail hs₀ hs)
    (list_pooled_draw_le DissipativeOpen.natOrderedScale_interchange DX D head tail hd₀ hd)
    B B_mid R hReturn hBorrow
    (closedMacroProcess RX (listPortProcess R_list head tail) (composeListDrawQ drawQ head tail))
    π storQ hStor EpochQ hMacroStep mid hMid certQ hGuardQ hSound hEp₀ hEpQ₀ hInit

/-! ## 4. Strict Coupled Unit-Stride Separation Witness -/

/-- Pooled dissipative component of the shared substrate `natBufferComponent` and two catalytic
open buffer components `catBuf B`, `catBuf B`. -/
def coupledCatD (B : Nat) :
    DiscreteDissipative Nat DissipativeOpen.natOrderedScale
      (Nat × ((Nat × Bool) × (Nat × Bool))) ((Nat × Nat) × (Bool × Bool))
      (Nat × ((Nat × Bool) × (Nat × Bool))) :=
  (coupledOpenNetwork DissipativeOpen.natBufferComponent (catBuf B) (catBuf B)).pooled
    DissipativeOpen.natOrderedScale_interchange

/-- Phase-synchronized cyclic feedback coupling: both open components share phase `false ↔ true`
and select their phase-matched actions, while the shared substrate takes inflow `D₁.inRate u₁ 0` and
outflow `D₂.outRate u₂ 0`. -/
def coupledCatAllowed (B : Nat)
    (p : Nat × ((Nat × Bool) × (Nat × Bool)))
    (u : (Nat × Nat) × (Bool × Bool)) : Prop :=
  p.2.1.2 = p.2.2.2 ∧
  u.2.1 = p.2.1.2 ∧
  u.2.2 = p.2.2.2 ∧
  u.1 = ((catBuf B).inRate u.2.1 0, (catBuf B).outRate u.2.2 0)

/-- Stride-2 phase epoch for the coupled composite: even steps at `(false, false)`, odd steps at
`(true, true)`. -/
def coupledCatEpoch (t : Nat) (p : Nat × ((Nat × Bool) × (Nat × Bool))) : Prop :=
  (t % 2 = 0 ∧ p.2.1.2 = false ∧ p.2.2.2 = false) ∨
  (t % 2 = 1 ∧ p.2.1.2 = true ∧ p.2.2.2 = true)

theorem coupledCatEpoch_step (B : Nat) :
    ∀ t p u p', coupledCatEpoch t p →
      ((coupledCatD B).toProcess (coupledCatAllowed B)).step p u p' →
      coupledCatEpoch (t + 1) p' :=
  fun _ _ u _ hEp ⟨⟨_, hu1, hu2, _⟩, _, hs1, hs2⟩ =>
    match hEp with
    | .inl ⟨h0, hF1, hF2⟩ =>
      have hu1F : u.2.1 = false := hu1.trans hF1
      have hu2F : u.2.2 = false := hu2.trans hF2
      match u.2.1, u.2.2, hu1F, hu2F, hs1, hs2 with
      | false, false, _, _, ⟨_, hT1⟩, ⟨_, hT2⟩ => .inr ⟨succ_mod2_eq_one h0, hT1, hT2⟩
    | .inr ⟨h1, hT1, hT2⟩ =>
      have hu1T : u.2.1 = true := hu1.trans hT1
      have hu2T : u.2.2 = true := hu2.trans hT2
      match u.2.1, u.2.2, hu1T, hu2T, hs1, hs2 with
      | true, true, _, _, ⟨_, hF1⟩, ⟨_, hF2⟩ => .inl ⟨succ_mod2_eq_zero h1, hF1, hF2⟩

theorem coupledCat_storage_eq (B : Nat) (p : Nat × ((Nat × Bool) × (Nat × Bool))) :
    (coupledCatD B).storage p = p.1 + (p.2.1.1 + p.2.2.1) :=
  congrArg (fun t => p.1 + (p.2.1.1 + t)) (Nat.add_zero p.2.2.1)

theorem three_mul_eq_add (B : Nat) : 3 * B = B + (B + B) := by
  rw [Nat.succ_mul 2 B, Nat.succ_mul 1 B, Nat.one_mul, Nat.add_assoc, Nat.add_comm B (B + B)]

theorem coupledCat_step_even (x₀ B : Nat) :
    ((coupledCatD B).toProcess (coupledCatAllowed B)).step
      (x₀, ((0, false), (0, false))) ((B, 0), (false, false))
      (x₀ + B, ((B, true), (B, true))) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.add_zero (x₀ + B), ⟨(Nat.zero_add B).symm, rfl⟩,
    ⟨(Nat.zero_add B).symm, rfl⟩⟩

theorem coupledCat_step_odd (x₀ B : Nat) :
    ((coupledCatD B).toProcess (coupledCatAllowed B)).step
      (x₀ + B, ((B, true), (B, true))) ((0, B), (true, true))
      (x₀, ((0, false), (0, false))) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, (Nat.add_zero (x₀ + B)).symm, ⟨Nat.zero_add B, rfl⟩,
    ⟨Nat.zero_add B, rfl⟩⟩

theorem coupledCat_block_return (B : Nat) :
    ∀ k p₀ w p', coupledCatEpoch (strideTwo k) p₀ → w.length = strideTwo (k + 1) - strideTwo k →
      Trace ((coupledCatD B).toProcess (coupledCatAllowed B)) p₀ w p' →
      DissipativeOpen.natOrderedScale.sum w
        (fun u => DissipativeOpen.natBufferComponent.inRate u.1 0 +
          ((catBuf B).inRate u.2.1 0 + (catBuf B).inRate u.2.2 0)) ≤
      DissipativeOpen.natOrderedScale.sum w
        (fun u => DissipativeOpen.natBufferComponent.outRate u.1 0 +
          ((catBuf B).outRate u.2.1 0 + (catBuf B).outRate u.2.2 0)) :=
  fun k p₀ w p' hEp hLen hTr => by
    have hMod0 : strideTwo k % 2 = 0 := two_mul_mod2 k
    have hPh0 : p₀.2.1.2 = false ∧ p₀.2.2.2 = false := match hEp with
      | .inl ⟨_, h1, h2⟩ => ⟨h1, h2⟩
      | .inr ⟨h1, _, _⟩ => absurd (hMod0.symm.trans h1) (Naturals.succ_ne_zero 0).symm
    have hTwo : strideTwo (k + 1) - strideTwo k = 2 := by
      unfold strideTwo
      rw [Nat.mul_succ, Naturals.add_sub_cancel_left]
    have hW2 : w.length = 2 := hLen.trans hTwo
    cases hTr with
    | nil => exact absurd hW2 (Naturals.succ_ne_zero 1).symm
    | cons h₀ rest₁ =>
      cases rest₁ with
      | nil => exact absurd (Nat.succ.inj hW2) (Naturals.succ_ne_zero 0).symm
      | cons h₁ rest₂ =>
        cases rest₂ with
        | nil =>
          have hu₀1 : _ = false := h₀.1.2.1.trans hPh0.1
          have hu₀2 : _ = false := h₀.1.2.2.1.trans hPh0.2
          have hu₀0 := h₀.1.2.2.2
          rw [hu₀1, hu₀2] at hu₀0
          have hs₀1 := h₀.2.2.1
          have hs₀2 := h₀.2.2.2
          rw [hu₀1] at hs₀1
          rw [hu₀2] at hs₀2
          have hu₁1 : _ = true := h₁.1.2.1.trans hs₀1.2
          have hu₁2 : _ = true := h₁.1.2.2.1.trans hs₀2.2
          have hu₁0 := h₁.1.2.2.2
          rw [hu₁1, hu₁2] at hu₁0
          dsimp [DissipativeOpen.OrderedScale.sum]
          rw [hu₀0, hu₀1, hu₀2, hu₁0, hu₁1, hu₁2]
          exact Nat.le_of_eq (Nat.zero_add (B + (B + B))).symm
        | cons _ _ =>
          exact absurd (Nat.succ.inj (Nat.succ.inj hW2)) (Naturals.succ_ne_zero _)

theorem coupledCat_block_borrow (B : Nat) :
    ∀ k p₀ w u, coupledCatEpoch (strideTwo k) p₀ → w.length < strideTwo (k + 1) - strideTwo k →
      Trace ((coupledCatD B).toProcess (coupledCatAllowed B)) p₀ w u →
      DissipativeOpen.natOrderedScale.sum w
        (fun a => DissipativeOpen.natBufferComponent.inRate a.1 0 +
          ((catBuf B).inRate a.2.1 0 + (catBuf B).inRate a.2.2 0)) ≤
      3 * B + DissipativeOpen.natOrderedScale.sum w
        (fun a => DissipativeOpen.natBufferComponent.outRate a.1 0 +
          ((catBuf B).outRate a.2.1 0 + (catBuf B).outRate a.2.2 0)) :=
  fun k p₀ w u hEp hLt hTr => by
    have hMod0 : strideTwo k % 2 = 0 := two_mul_mod2 k
    have hPh0 : p₀.2.1.2 = false ∧ p₀.2.2.2 = false := match hEp with
      | .inl ⟨_, h1, h2⟩ => ⟨h1, h2⟩
      | .inr ⟨h1, _, _⟩ => absurd (hMod0.symm.trans h1) (Naturals.succ_ne_zero 0).symm
    have hTwo : strideTwo (k + 1) - strideTwo k = 2 := by
      unfold strideTwo
      rw [Nat.mul_succ, Naturals.add_sub_cancel_left]
    have hWLt : w.length < 2 := hTwo ▸ hLt
    cases hTr with
    | nil => exact Nat.zero_le (3 * B + 0)
    | cons h₀ rest₁ =>
      cases rest₁ with
      | nil =>
        have hu₀1 : _ = false := h₀.1.2.1.trans hPh0.1
        have hu₀2 : _ = false := h₀.1.2.2.1.trans hPh0.2
        have hu₀0 := h₀.1.2.2.2
        rw [hu₀1, hu₀2] at hu₀0
        dsimp [DissipativeOpen.OrderedScale.sum]
        rw [hu₀0, hu₀1, hu₀2]
        exact Nat.le_of_eq (three_mul_eq_add B).symm
      | cons _ _ =>
        exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hWLt))
          (Nat.not_succ_le_zero _)

/-- Live infinite oscillating run of the coupled open composite `coupledCatD B` under
`coupledCatAllowed B`, oscillating pooled storage `R ↔ R + 3 * B`. -/
def coupledOscRun (R B : Nat) : Run ((coupledCatD B).toProcess (coupledCatAllowed B)) where
  state t := cond (Nat.beq (t % 2) 0)
    (R, ((0, false), (0, false)))
    (R + B, ((B, true), (B, true)))
  act t :=
    let b := !(Nat.beq (t % 2) 0)
    (((catBuf B).inRate b 0, (catBuf B).outRate b 0), (b, b))
  step t :=
    match mod2_cases t with
    | .inl hRem => by
      have h1 : (t + 1) % 2 = 1 := succ_mod2_eq_one hRem
      have hBeq0 : Nat.beq (t % 2) 0 = true := CoreHelpers.natBeq_true_iff.mpr hRem
      have hBeq1 : Nat.beq ((t + 1) % 2) 0 = false := by
        cases h : Nat.beq ((t + 1) % 2) 0 with
        | false => rfl
        | true =>
          have hz : (t + 1) % 2 = 0 := CoreHelpers.natBeq_true_iff.mp h
          exact absurd (h1.symm.trans hz) (Naturals.succ_ne_zero 0)
      show ((coupledCatD B).toProcess (coupledCatAllowed B)).step
          (cond (Nat.beq (t % 2) 0) (R, ((0, false), (0, false))) (R + B, ((B, true), (B, true))))
          (((catBuf B).inRate (!(Nat.beq (t % 2) 0)) 0,
            (catBuf B).outRate (!(Nat.beq (t % 2) 0)) 0),
           (!(Nat.beq (t % 2) 0), !(Nat.beq (t % 2) 0)))
          (cond (Nat.beq ((t + 1) % 2) 0) (R, ((0, false), (0, false)))
            (R + B, ((B, true), (B, true))))
      rw [hBeq0, hBeq1]
      exact coupledCat_step_even R B
    | .inr hRem => by
      have h0 : (t + 1) % 2 = 0 := succ_mod2_eq_zero hRem
      have hBeq1 : Nat.beq (t % 2) 0 = false := by
        cases h : Nat.beq (t % 2) 0 with
        | false => rfl
        | true =>
          have hz : t % 2 = 0 := CoreHelpers.natBeq_true_iff.mp h
          exact absurd (hRem.symm.trans hz) (Naturals.succ_ne_zero 0)
      have hBeq0 : Nat.beq ((t + 1) % 2) 0 = true := CoreHelpers.natBeq_true_iff.mpr h0
      show ((coupledCatD B).toProcess (coupledCatAllowed B)).step
          (cond (Nat.beq (t % 2) 0) (R, ((0, false), (0, false))) (R + B, ((B, true), (B, true))))
          (((catBuf B).inRate (!(Nat.beq (t % 2) 0)) 0,
            (catBuf B).outRate (!(Nat.beq (t % 2) 0)) 0),
           (!(Nat.beq (t % 2) 0), !(Nat.beq (t % 2) 0)))
          (cond (Nat.beq ((t + 1) % 2) 0) (R, ((0, false), (0, false)))
            (R + B, ((B, true), (B, true))))
      rw [hBeq1, hBeq0]
      exact coupledCat_step_odd R B

/-- Helper: autonomous (time-free storage-only `Epoch`) reaches `(R + k * (3 * B), ((0, false), (0, false)))`
at `σ 0` for all `k`. -/
theorem coupledCat_autonomous_epoch_ladder {R B : Nat} {σ : Nat → Nat}
    {ActQ : Type q} {R_macro : Process Nat ActQ}
    (sim : LaxSim ((coupledCatD B).toProcess (coupledCatAllowed B))
      R_macro (coupledCatD B).storage σ SlackDist.nat)
    (hTimeFree : ∀ t₁ t₂ x, sim.Epoch t₁ x → sim.Epoch t₂ x)
    (hStorageOnly : ∀ t x y, (coupledCatD B).storage x = (coupledCatD B).storage y →
      sim.Epoch t x → sim.Epoch t y)
    (hInit : sim.Epoch (σ 0) (R, ((0, false), (0, false)))) :
    ∀ k : Nat, sim.Epoch (σ 0) (R + k * (3 * B), ((0, false), (0, false)))
  | 0 => (congrArg (fun n => sim.Epoch (σ 0) (R + n, ((0, false), (0, false))))
      (Nat.zero_mul (3 * B))).symm ▸ hInit
  | k + 1 =>
    have hk := coupledCat_autonomous_epoch_ladder sim hTimeFree hStorageOnly hInit k
    have hStep := coupledCat_step_even (R + k * (3 * B)) B
    have hNext := hTimeFree (σ 0 + 1) (σ 0) _ (sim.epoch_step (σ 0) _ _ _ hk hStep)
    have hEqStorage :
        (coupledCatD B).storage (R + k * (3 * B) + B, ((B, true), (B, true))) =
          (coupledCatD B).storage (R + (k + 1) * (3 * B), ((0, false), (0, false))) := by
      rw [coupledCat_storage_eq, coupledCat_storage_eq]
      calc
        R + k * (3 * B) + B + (B + B)
            = R + k * (3 * B) + (B + (B + B)) := Nat.add_assoc _ B (B + B)
        _ = R + k * (3 * B) + 3 * B := congrArg (R + k * (3 * B) + ·) (three_mul_eq_add B).symm
        _ = R + (k * (3 * B) + 3 * B) := Nat.add_assoc R (k * (3 * B)) (3 * B)
        _ = R + (k + 1) * (3 * B) := congrArg (R + ·) (Nat.succ_mul k (3 * B)).symm
    hStorageOnly (σ 0) _ _ hEqStorage hNext

/-- Any legal 2-step trace of `(coupledCatD B).toProcess (coupledCatAllowed B)` from any reachable
state returns to the exact starting pooled storage (`(coupledCatD B).storage p' = (coupledCatD B).storage p₀`). -/
theorem coupledCat_two_step_exact_return (B : Nat) :
    ∀ (p₀ : Nat × ((Nat × Bool) × (Nat × Bool)))
      (w : List ((Nat × Nat) × (Bool × Bool)))
      (p' : Nat × ((Nat × Bool) × (Nat × Bool))),
      w.length = 2 →
      Trace ((coupledCatD B).toProcess (coupledCatAllowed B)) p₀ w p' →
      (coupledCatD B).storage p' = (coupledCatD B).storage p₀ := by
  intro p₀ w p' hLen hTr
  cases hTr with
  | nil => exact absurd hLen (Naturals.succ_ne_zero 1).symm
  | cons h₀ rest₁ =>
    cases rest₁ with
    | nil => exact absurd (Nat.succ.inj hLen) (Naturals.succ_ne_zero 0).symm
    | cons h₁ rest₂ =>
      cases rest₂ with
      | nil =>
        have hSync : p₀.2.1.2 = p₀.2.2.2 := h₀.1.1
        cases hPh : p₀.2.1.2 with
        | false =>
          have hPh2 : p₀.2.2.2 = false := hSync.symm.trans hPh
          have hu₀1 : _ = false := h₀.1.2.1.trans hPh
          have hu₀2 : _ = false := h₀.1.2.2.1.trans hPh2
          have hu₀0 := h₀.1.2.2.2
          rw [hu₀1, hu₀2] at hu₀0
          have hs₀0 := h₀.2.1
          have hs₀1 := h₀.2.2.1
          have hs₀2 := h₀.2.2.2
          rw [hu₀0] at hs₀0
          rw [hu₀1] at hs₀1
          rw [hu₀2] at hs₀2
          have hu₁1 : _ = true := h₁.1.2.1.trans hs₀1.2
          have hu₁2 : _ = true := h₁.1.2.2.1.trans hs₀2.2
          have hu₁0 := h₁.1.2.2.2
          rw [hu₁1, hu₁2] at hu₁0
          have hs₁0 := h₁.2.1
          have hs₁1 := h₁.2.2.1
          have hs₁2 := h₁.2.2.2
          rw [hu₁0] at hs₁0
          rw [hu₁1] at hs₁1
          rw [hu₁2] at hs₁2
          have hEq0 : p'.1 = p₀.1 :=
            add_right_cancel B ((hs₁0.trans (Nat.add_zero _)).trans (hs₀0.trans (Nat.add_zero _)))
          have hEq1 : p'.2.1.1 = p₀.2.1.1 := add_right_cancel B (hs₁1.1.trans hs₀1.1)
          have hEq2 : p'.2.2.1 = p₀.2.2.1 := add_right_cancel B (hs₁2.1.trans hs₀2.1)
          rw [coupledCat_storage_eq, coupledCat_storage_eq, hEq0, hEq1, hEq2]
        | true =>
          have hPh2 : p₀.2.2.2 = true := hSync.symm.trans hPh
          have hu₀1 : _ = true := h₀.1.2.1.trans hPh
          have hu₀2 : _ = true := h₀.1.2.2.1.trans hPh2
          have hu₀0 := h₀.1.2.2.2
          rw [hu₀1, hu₀2] at hu₀0
          have hs₀0 := h₀.2.1
          have hs₀1 := h₀.2.2.1
          have hs₀2 := h₀.2.2.2
          rw [hu₀0] at hs₀0
          rw [hu₀1] at hs₀1
          rw [hu₀2] at hs₀2
          have hu₁1 : _ = false := h₁.1.2.1.trans hs₀1.2
          have hu₁2 : _ = false := h₁.1.2.2.1.trans hs₀2.2
          have hu₁0 := h₁.1.2.2.2
          rw [hu₁1, hu₁2] at hu₁0
          have hs₁0 := h₁.2.1
          have hs₁1 := h₁.2.2.1
          have hs₁2 := h₁.2.2.2
          rw [hu₁0] at hs₁0
          rw [hu₁1] at hs₁1
          rw [hu₁2] at hs₁2
          have hEq0 : p'.1 = p₀.1 :=
            (Nat.add_zero p'.1).symm.trans (hs₁0.trans (hs₀0.trans (Nat.add_zero p₀.1)))
          have hEq1 : p'.2.1.1 = p₀.2.1.1 := hs₁1.1.trans hs₀1.1
          have hEq2 : p'.2.2.1 = p₀.2.2.1 := hs₁2.1.trans hs₀2.1
          rw [coupledCat_storage_eq, coupledCat_storage_eq, hEq0, hEq1, hEq2]
      | cons _ _ =>
        exact absurd (Nat.succ.inj (Nat.succ.inj hLen)) (Naturals.succ_ne_zero _)

theorem add_three_shift (a b c B : Nat) :
    a + B + (b + B + (c + B)) = a + (b + c) + (B + (B + B)) :=
  (congrArg ((a + B) + ·) (Nat.add_add_add_comm b B c B)).trans
    (Nat.add_add_add_comm a B (b + c) (B + B))

/-- Any legal prefix of length `< 2` of `(coupledCatD B).toProcess (coupledCatAllowed B)` stays
within symmetric distance `3 * B` of starting pooled storage. -/
theorem coupledCat_two_step_excursion (B : Nat) :
    ∀ (p₀ : Nat × ((Nat × Bool) × (Nat × Bool)))
      (w : List ((Nat × Nat) × (Bool × Bool)))
      (u : Nat × ((Nat × Bool) × (Nat × Bool))),
      w.length < 2 →
      Trace ((coupledCatD B).toProcess (coupledCatAllowed B)) p₀ w u →
      distNat ((coupledCatD B).storage u) ((coupledCatD B).storage p₀) ≤ 3 * B := by
  intro p₀ w u hLt hTr
  cases hTr with
  | nil =>
    rw [distNat_self]
    exact Nat.zero_le (3 * B)
  | cons h₀ rest₁ =>
    cases rest₁ with
    | nil =>
      have hSync : p₀.2.1.2 = p₀.2.2.2 := h₀.1.1
      cases hPh : p₀.2.1.2 with
      | false =>
        have hPh2 : p₀.2.2.2 = false := hSync.symm.trans hPh
        have hu₀1 : _ = false := h₀.1.2.1.trans hPh
        have hu₀2 : _ = false := h₀.1.2.2.1.trans hPh2
        have hu₀0 := h₀.1.2.2.2
        rw [hu₀1, hu₀2] at hu₀0
        have hs₀0 := h₀.2.1
        have hs₀1 := h₀.2.2.1
        have hs₀2 := h₀.2.2.2
        rw [hu₀0] at hs₀0
        rw [hu₀1] at hs₀1
        rw [hu₀2] at hs₀2
        change u.1 + 0 = p₀.1 + B at hs₀0
        have hStorU : (coupledCatD B).storage u = (coupledCatD B).storage p₀ + 3 * B := by
          rw [coupledCat_storage_eq, coupledCat_storage_eq,
            (Nat.add_zero u.1).symm.trans hs₀0, hs₀1.1, hs₀2.1, three_mul_eq_add B]
          exact add_three_shift p₀.1 p₀.2.1.1 p₀.2.2.1 B
        rw [hStorU]
        unfold distNat
        rw [sub_eq_zero_of_le (Nat.le_add_right _ (3 * B)), Nat.add_zero,
          Naturals.add_sub_cancel_left]
        exact Nat.le_refl (3 * B)
      | true =>
        have hPh2 : p₀.2.2.2 = true := hSync.symm.trans hPh
        have hu₀1 : _ = true := h₀.1.2.1.trans hPh
        have hu₀2 : _ = true := h₀.1.2.2.1.trans hPh2
        have hu₀0 := h₀.1.2.2.2
        rw [hu₀1, hu₀2] at hu₀0
        have hs₀0 := h₀.2.1
        have hs₀1 := h₀.2.2.1
        have hs₀2 := h₀.2.2.2
        rw [hu₀0] at hs₀0
        rw [hu₀1] at hs₀1
        rw [hu₀2] at hs₀2
        change u.1 + B = p₀.1 + 0 at hs₀0
        have hStorP : (coupledCatD B).storage u + 3 * B = (coupledCatD B).storage p₀ := by
          rw [coupledCat_storage_eq, coupledCat_storage_eq,
            (Nat.add_zero p₀.1).symm.trans hs₀0.symm, hs₀1.1.symm, hs₀2.1.symm, three_mul_eq_add B]
          exact (add_three_shift u.1 u.2.1.1 u.2.2.1 B).symm
        have hLe : (coupledCatD B).storage u ≤ (coupledCatD B).storage p₀ :=
          Nat.le_trans (Nat.le_add_right _ (3 * B)) (Nat.le_of_eq hStorP)
        unfold distNat
        rw [sub_eq_zero_of_le hLe, Nat.zero_add, ← hStorP, Naturals.add_sub_cancel_left]
        exact Nat.le_refl (3 * B)
    | cons _ _ =>
      exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLt))
        (Nat.not_succ_le_zero _)

/-- Pure-stride `LaxSim` for `coupledCatD B` using the **exact same** symmetric `SlackDist.nat`,
**exact same** time-free storage-only `Epoch := fun _ _ => True`, and **exact same**
`staticNatProcess` as Clause (3) of `coupled_open_stride_two_strict_separation`, isolating stride `1`
vs. stride `2` alone. -/
def coupledCat_stride_two_symmetric_laxSim (B : Nat) :
    LaxSim ((coupledCatD B).toProcess (coupledCatAllowed B)) staticNatProcess
      (coupledCatD B).storage strideTwo SlackDist.nat where
  strict := strideTwo_strict
  Epoch := fun _ _ => True
  EpochQ := fun _ _ => True
  epoch_step := fun _ _ _ _ _ _ => trivial
  epoch_proj := fun _ _ _ => trivial
  α := id
  β := id
  α_mono := fun h => h
  β_mono := fun h => h
  β_ge_id := fun _ => Nat.le_refl _
  ε := 0
  η := 3 * B
  sim_block k p₀ q r w p' _ _ hDist hLen hTr :=
    have hTwo : strideTwo (k + 1) - strideTwo k = 2 := by
      unfold strideTwo
      rw [Nat.mul_succ, Naturals.add_sub_cancel_left]
    have hRet : (coupledCatD B).storage p' = (coupledCatD B).storage p₀ :=
      coupledCat_two_step_exact_return B p₀ w p' (hLen.trans hTwo) hTr
    ⟨(), q, rfl, trivial, by
      show distNat ((coupledCatD B).storage p') q ≤ r + 0
      rw [hRet, Nat.add_zero]
      exact hDist⟩
  excursion k p₀ q r w₁ u _ _ hDist hLt hTr :=
    have hTwo : strideTwo (k + 1) - strideTwo k = 2 := by
      unfold strideTwo
      rw [Nat.mul_succ, Naturals.add_sub_cancel_left]
    have hExc : distNat ((coupledCatD B).storage u) ((coupledCatD B).storage p₀) ≤ 3 * B :=
      coupledCat_two_step_excursion B p₀ w₁ u (hTwo ▸ hLt) hTr
    Nat.le_trans (distNat_tri ((coupledCatD B).storage u) ((coupledCatD B).storage p₀) q)
      (Nat.le_trans (Nat.add_le_add hExc hDist) (Nat.le_of_eq (Nat.add_comm (3 * B) r)))

/-- Pure-stride `Viability.Kernel` certificate via `lax_kernel_of_certificate` at `Δ = 0` on
`coupledCat_stride_two_symmetric_laxSim B` for any initial state with `(coupledCatD B).storage p₀ ≤ R`. -/
theorem coupledCat_stride_two_symmetric_kernel (R B : Nat)
    {p₀ : Nat × ((Nat × Bool) × (Nat × Bool))}
    (hSub₀ : (coupledCatD B).storage p₀ ≤ R) :
    Viability.Kernel ((coupledCatD B).toProcess (coupledCatAllowed B))
      (fun p => (coupledCatD B).storage p ≤ R + 3 * B) p₀ :=
  lax_kernel_of_certificate
    (coupledCat_stride_two_symmetric_laxSim B)
    (staticNatProcess_certificate R) 0 (Nat.le_refl 0)
    (fun q u hq hDist => by
      have hDist' : distNat ((coupledCatD B).storage u) q ≤ 3 * B :=
        Nat.le_trans hDist (Nat.le_of_eq (Nat.zero_add (3 * B)))
      have hDiff : (coupledCatD B).storage u - q ≤ 3 * B :=
        Nat.le_trans (Nat.le_add_right _ _) hDist'
      have hLe : (coupledCatD B).storage u ≤ q + 3 * B :=
        Nat.le_trans (CoreHelpers.le_sub_add_nat ((coupledCatD B).storage u) q)
          (Nat.add_comm ((coupledCatD B).storage u - q) q ▸ Nat.add_le_add_left hDiff q)
      exact Nat.le_trans hLe (Nat.add_le_add_right hq (3 * B)))
    trivial hSub₀

/-- `PathLaxSim` kernel for `coupledCatD B` onto `staticNatProcess` with inhabited `EpochQ := fun _ q => q ≤ R`
and live self-loop `staticNatProcess.step R () R`, proved via `coupled_catalytic_path_kernel`. -/
theorem coupledCat_stride_two_path_kernel (R B : Nat) :
    staticNatProcess.step R () R ∧
    Viability.Kernel ((coupledCatD B).toProcess (coupledCatAllowed B))
      (fun p => (coupledCatD B).storage p ≤ R + 3 * B) (R, ((0, false), (0, false))) :=
  have hEp₀ : coupledCatEpoch (strideTwo 0) (R, ((0, false), (0, false))) := .inl ⟨rfl, rfl, rfl⟩
  have hSub₀ : (coupledCatD B).sublevel R (R, ((0, false), (0, false))) := Nat.le_refl R
  ⟨rfl,
   coupled_catalytic_path_kernel
      DissipativeOpen.natBufferComponent (catBuf B) (catBuf B)
      strideTwo strideTwo_strict coupledCatEpoch (coupledCatEpoch_step B)
      (fun u => DissipativeOpen.natBufferComponent.outRate u 0)
      (fun u => (catBuf B).outRate u 0)
      (fun u => (catBuf B).outRate u 0)
      (fun u => DissipativeOpen.natBufferComponent.inRate u 0)
      (fun u => (catBuf B).inRate u 0)
      (fun u => (catBuf B).inRate u 0)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      (3 * B) 0 R (coupledCat_block_return B) (coupledCat_block_borrow B)
      staticNatProcess (coupledCatD B).storage id (fun _ => rfl)
      (fun _ q => q ≤ R) (fun _ q hq => ⟨(), q, rfl, hq, Nat.le_refl q⟩)
      (fun q _ => q) (fun q _ => ⟨Nat.le_refl q, Nat.le_refl q⟩)
      (staticNatProcess_certificate R) (fun _ hq => hq)
      (guard := fun p => (coupledCatD B).storage p ≤ R + 3 * B)
      (fun _ hp => (Nat.zero_add (3 * B)).symm ▸ hp) hEp₀ (Nat.le_refl R) hSub₀⟩

/-- **Strict Coupled Unit-Stride Separation Witness (`coupled_open_stride_two_strict_separation`, `0` axioms):**
For all `R, B : Nat` with `0 < B`, on `D := coupledCatD B` under `Allowed := coupledCatAllowed B`,
taking `guard p := D.storage p ≤ R + 3 * B` and `p₀ := (R, ((0, false), (0, false)))`:
1. 1-step neutrality fails on the coupled system at `p₀`.
2. NO pooled storage sublevel `D.sublevel R'` is 1-step closed.
3. NO autonomous (time-free storage-only `Epoch`) unit-stride `LaxSim` onto a non-increasing
   `Nat` macro absorbs at any `Δ`.
4. Stride-2 catalytic open composition certifies `StrideGeTwo strideTwo`, `Modal.Closed`, eternal
   `Modal.Gfp`, `coupledCat_stride_two_symmetric_kernel` (with `coupledCat_stride_two_symmetric_laxSim`
   absorbing at `Δ = 0` over the **exact same** symmetric `SlackDist.nat`, time-free storage-only
   `Epoch := fun _ _ => True`, and `staticNatProcess` as Clause 3, isolating stride `1` vs.
   stride `2` alone), `coupledCat_stride_two_path_kernel` (with inhabited `EpochQ := fun _ q => q ≤ R`
   and live self-loop `staticNatProcess.step R () R`), and `coupledOscRun R B` oscillating
   `R ↔ R + 3 * B`. -/
theorem coupled_open_stride_two_strict_separation (R B : Nat) (hB : 0 < B) :
    let D := coupledCatD B
    let Allowed := coupledCatAllowed B
    let guard : (Nat × ((Nat × Bool) × (Nat × Bool))) → Prop := fun p => D.storage p ≤ R + 3 * B
    let p₀ : Nat × ((Nat × Bool) × (Nat × Bool)) := (R, ((0, false), (0, false)))
    -- (1) 1-step neutrality fails on the coupled system
    (∃ p u, Allowed p u ∧ D.outRate u (D.out p u) < D.inRate u (D.out p u)) ∧
    -- (2) NO storage sublevel is 1-step closed
    (∀ R', ¬ Closed (D.allowedStepRel Allowed) (D.sublevel R')) ∧
    -- (3) NO autonomous (time-free storage-only `Epoch`) unit-stride `LaxSim` onto a non-increasing `Nat` macro absorbs
    (∀ {ActQ : Type} {R_macro : Process Nat ActQ} {σ : Nat → Nat}
      (sim : LaxSim (D.toProcess Allowed) R_macro D.storage σ SlackDist.nat),
      (∀ k, σ (k + 1) = σ k + 1) →
      (∀ q b q', R_macro.step q b q' → q' ≤ q) →
      (∀ t₁ t₂ x, sim.Epoch t₁ x → sim.Epoch t₂ x) →
      (∀ t x y, D.storage x = D.storage y → sim.Epoch t x → sim.Epoch t y) →
      sim.Epoch (σ 0) p₀ →
      ∀ Δ : Nat, ¬ (sim.α Δ + sim.ε ≤ Δ)) ∧
    -- (4) Stride ≥ 2 + Eternal `Gfp` + symmetric `SlackDist.nat` `Viability.Kernel` + live macro self-loop + live infinite oscillating run
    (StrideGeTwo strideTwo ∧
      Closed (D.allowedStepRel Allowed)
        (catalyticBlockSet D Allowed strideTwo coupledCatEpoch R) ∧
      Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) p₀ ∧
      ((coupledCat_stride_two_symmetric_laxSim B).α 0 +
        (coupledCat_stride_two_symmetric_laxSim B).ε ≤ 0) ∧
      staticNatProcess.step R () R ∧
      Viability.Kernel (D.toProcess Allowed) guard p₀ ∧
      (∀ k, (coupledOscRun R B).state (2 * k) = (R, ((0, false), (0, false))) ∧
            (coupledOscRun R B).state (2 * k + 1) = (R + B, ((B, true), (B, true))) ∧
            D.storage ((coupledOscRun R B).state (2 * k)) = R ∧
            D.storage ((coupledOscRun R B).state (2 * k + 1)) = R + 3 * B)) := by
  have h3BPos : 0 < 3 * B := by
    rw [three_mul_eq_add B]
    exact Nat.lt_of_lt_of_le hB (Nat.le_add_right B (B + B))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1)
    refine ⟨(R, ((0, false), (0, false))), ((B, 0), (false, false)), ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    show 0 + (0 + (0 + 0)) < B + (B + (B + 0))
    rw [Nat.add_zero]
    exact Nat.lt_of_lt_of_le hB (Nat.le_add_right B (B + B))
  · -- (2)
    intro R' hClosed
    have hStep := coupledCat_step_even R' B
    have hStart : (coupledCatD B).sublevel R' (R', ((0, false), (0, false))) :=
      Nat.le_refl R'
    have hEnd := hClosed (R', ((0, false), (0, false))) hStart
      (R' + B, ((B, true), (B, true))) ⟨((B, 0), (false, false)), hStep⟩
    change (coupledCatD B).storage (R' + B, ((B, true), (B, true))) ≤ R' at hEnd
    rw [coupledCat_storage_eq, Nat.add_assoc R' B (B + B), ← three_mul_eq_add B] at hEnd
    exact Nat.not_lt_of_le hEnd ((Nat.add_zero R') ▸ Nat.add_lt_add_left h3BPos R')
  · -- (3)
    intro ActQ R_macro σ sim hUnit hNonInc hTimeFree hStorageOnly hInit Δ hAbsorb
    have hDecomp := CoreHelpers.div_mod_decomp h3BPos Δ
    let k := Δ / (3 * B)
    have hKbLe : k * (3 * B) ≤ Δ :=
      Nat.le_trans (Nat.le_add_right (k * (3 * B)) (Δ % (3 * B))) (Nat.le_of_eq hDecomp.1.symm)
    have hLtSucc : Δ < (k + 1) * (3 * B) := by
      have hEq1 : Δ < k * (3 * B) + 3 * B :=
        hDecomp.1 ▸ Nat.add_lt_add_left hDecomp.2 (k * (3 * B))
      exact (Nat.succ_mul k (3 * B)).symm ▸ hEq1
    have hEpK : sim.Epoch (σ 0) (R + k * (3 * B), ((0, false), (0, false))) :=
      coupledCat_autonomous_epoch_ladder sim hTimeFree hStorageOnly hInit k
    have hEpQ : sim.EpochQ 0 R :=
      sim.epoch_proj 0 (R, ((0, false), (0, false))) hInit
    have hDist :
        SlackDist.nat.d ((coupledCatD B).storage (R + k * (3 * B), ((0, false), (0, false)))) R ≤ Δ := by
      show distNat (R + k * (3 * B)) R ≤ Δ
      unfold distNat
      rw [sub_eq_zero_of_le (Nat.le_add_right R (k * (3 * B))), Nat.add_zero,
        Naturals.add_sub_cancel_left R (k * (3 * B))]
      exact hKbLe
    have hLen1 : ([((B, 0), (false, false))] : List ((Nat × Nat) × (Bool × Bool))).length =
        σ (0 + 1) - σ 0 := by
      rw [Nat.zero_add, hUnit 0, Naturals.add_sub_cancel_left]
      rfl
    have hTr1 : Trace ((coupledCatD B).toProcess (coupledCatAllowed B))
        (R + k * (3 * B), ((0, false), (0, false))) [((B, 0), (false, false))]
        (R + k * (3 * B) + B, ((B, true), (B, true))) :=
      .cons (coupledCat_step_even (R + k * (3 * B)) B) (.nil _)
    obtain ⟨b, q', hStepQ, _, hNextDist⟩ :=
      sim.sim_block 0 (R + k * (3 * B), ((0, false), (0, false))) R Δ
        [((B, 0), (false, false))] (R + k * (3 * B) + B, ((B, true), (B, true)))
        hEpK hEpQ hDist hLen1 hTr1
    have hQLe : q' ≤ R := hNonInc R b q' hStepQ
    have hStorNext :
        (coupledCatD B).storage (R + k * (3 * B) + B, ((B, true), (B, true))) =
          R + (k + 1) * (3 * B) := by
      rw [coupledCat_storage_eq]
      calc
        R + k * (3 * B) + B + (B + B)
            = R + k * (3 * B) + (B + (B + B)) := Nat.add_assoc _ B (B + B)
        _ = R + k * (3 * B) + 3 * B := congrArg (R + k * (3 * B) + ·) (three_mul_eq_add B).symm
        _ = R + (k * (3 * B) + 3 * B) := Nat.add_assoc R (k * (3 * B)) (3 * B)
        _ = R + (k + 1) * (3 * B) := congrArg (R + ·) (Nat.succ_mul k (3 * B)).symm
    have hNextDist' : distNat (R + (k + 1) * (3 * B)) q' ≤ sim.α Δ + sim.ε := by
      have h0 : distNat ((coupledCatD B).storage (R + k * (3 * B) + B, ((B, true), (B, true)))) q' ≤
          sim.α Δ + sim.ε := hNextDist
      rwa [hStorNext] at h0
    have hLower : (k + 1) * (3 * B) ≤ distNat (R + (k + 1) * (3 * B)) q' := by
      have hQLeBig : q' ≤ R + (k + 1) * (3 * B) :=
        Nat.le_trans hQLe (Nat.le_add_right R ((k + 1) * (3 * B)))
      have hDiff : (k + 1) * (3 * B) ≤ (R + (k + 1) * (3 * B)) - q' :=
        Naturals.le_sub_of_add_le (Nat.add_le_add_right hQLe ((k + 1) * (3 * B)))
      unfold distNat
      rw [sub_eq_zero_of_le hQLeBig, Nat.add_zero]
      exact hDiff
    have hContr : (k + 1) * (3 * B) ≤ Δ :=
      Nat.le_trans hLower (Nat.le_trans hNextDist' hAbsorb)
    exact Nat.not_lt_of_le hContr hLtSucc
  · -- (4)
    have hEp₀ : coupledCatEpoch (strideTwo 0) (R, ((0, false), (0, false))) := .inl ⟨rfl, rfl, rfl⟩
    have hSub₀ : (coupledCatD B).sublevel R (R, ((0, false), (0, false))) :=
      Nat.le_refl R
    have hViab := coupled_open_catalytic_stride_ge_two_gfp_viability
      DissipativeOpen.natOrderedScale_interchange
      DissipativeOpen.natOrderedScale_rightCancellative
      DissipativeOpen.natBufferComponent (catBuf B) (catBuf B)
      (coupledCatAllowed B) strideTwo_ge_two (coupledCatEpoch_step B)
      (fun u => DissipativeOpen.natBufferComponent.outRate u 0)
      (fun u => (catBuf B).outRate u 0)
      (fun u => (catBuf B).outRate u 0)
      (fun u => DissipativeOpen.natBufferComponent.inRate u 0)
      (fun u => (catBuf B).inRate u 0)
      (fun u => (catBuf B).inRate u 0)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      R (3 * B) (coupledCat_block_return B) (coupledCat_block_borrow B)
      (guard := fun p => (coupledCatD B).storage p ≤ R + 3 * B)
      (fun _ hx => hx) hEp₀ hSub₀
    have hSymKern := coupledCat_stride_two_symmetric_kernel R B hSub₀
    have hPath := coupledCat_stride_two_path_kernel R B
    refine ⟨strideTwo_ge_two, hViab.1, hViab.2.1, Nat.le_refl 0, hPath.1, hSymKern, fun k => ?_⟩
    have hBeq0 : Nat.beq ((2 * k) % 2) 0 = true := CoreHelpers.natBeq_true_iff.mpr (two_mul_mod2 k)
    have h1 : (2 * k + 1) % 2 = 1 := succ_mod2_eq_one (two_mul_mod2 k)
    have hBeq1 : Nat.beq ((2 * k + 1) % 2) 0 = false := by
      cases h : Nat.beq ((2 * k + 1) % 2) 0 with
      | false => rfl
      | true => exact absurd (h1.symm.trans (CoreHelpers.natBeq_true_iff.mp h)) (Naturals.succ_ne_zero 0)
    have hS0 : (coupledOscRun R B).state (2 * k) = (R, ((0, false), (0, false))) := by
      show cond (Nat.beq ((2 * k) % 2) 0) _ _ = _
      rw [hBeq0]
      rfl
    have hS1 : (coupledOscRun R B).state (2 * k + 1) = (R + B, ((B, true), (B, true))) := by
      show cond (Nat.beq ((2 * k + 1) % 2) 0) _ _ = _
      rw [hBeq1]
      rfl
    have hStor0 : (coupledCatD B).storage ((coupledOscRun R B).state (2 * k)) = R := by
      rw [hS0]
      rfl
    have hStor1 : (coupledCatD B).storage ((coupledOscRun R B).state (2 * k + 1)) = R + 3 * B := by
      rw [hS1, coupledCat_storage_eq, Nat.add_assoc R B (B + B), ← three_mul_eq_add B]
    exact ⟨hS0, hS1, hStor0, hStor1⟩

end Becoming.CatalyticOpenComposition
