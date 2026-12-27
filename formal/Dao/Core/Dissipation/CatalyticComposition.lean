import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Openness
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Dissipation.CatalyticBlock
import Dao.Core.Dissipation.QuasiMetric

set_option autoImplicit false
set_option genInjectivity false

/-!
# Coupled Open-Component Catalytic Composition & Catalytic-Margin Diagonalization

**Main theorem.** `coupledOpenCatalyticGfpViability`: over any `Interchange` and `RightCancellative` `OrderedScale`, a shared substrate coupled to two open components certifies `Closed`, eternal `Gfp`, and all-traces guard preservation under any `StrideGeTwo` schedule whenever pooled block-boundary draws return within pooled supplies and in-block prefixes obey a borrow bound `B`.

Also provides:
1. `listOpenCatalyticGfpViability`: `List`-indexed (`N`) coupled open-component catalytic viability.
2. `catalyticCompressionDiagonal` and `metricPackingWall`: over any `QuasiDist` and non-expansive
   `IsScaleDPI` observable, no self-indexed predictor family `r₁`-approximates any target within
   `r₂` of a diagonal gap whose observable image moves beyond `r₁ + r₂`; and no finite library
   `stock : List (A → B)` `r`-covers all diagonal gaps of an `Openness.Unfolds` sequence whose
   shift moves beyond `r_chase + (r + r)`.
3. Concrete non-vacuous witnesses: `coupledOpenStrideTwoWitness` (separating stride `2` from
   1-step neutrality and every pooled storage sublevel closure, with live oscillating run
   `coupledOscRun`), `natBufferDrainWitness`, `singleStageSharpness`, and `packingSharpnessIff`.

**Assumes.**
- For coupled catalytic viability: `Interchange M`, `RightCancellative M`, per-component
  `DiscreteDissipative` inequalities, `StrideGeTwo σ`, an epoch-tracking predicate, pooled block
  return (`hReturn`), and in-block borrow bound `B` (`hBorrow`).
- For catalytic-margin diagonalization and packing: a `QuasiDist M B` (plus symmetry for the
  packing wall), a non-expansive `IsScaleDPI` observable, and a strict shift bound exceeding the
  combined approximation/chase margins.

**Does not show.**
- When an empirical coupled system satisfies pooled block-boundary return or exposes a DPI
  observable moving beyond the diagonal margin.
- Probabilistic/asymptotic convergence, continuous-time dynamics, or any normative premise.

Ported from archived Becoming.CatalyticOpenComposition and Becoming.CatalyticDiagonal
(tag `archive/v1-final`) directly onto `Dao.Core.Dissipation.{OrderedScale,CatalyticBlock,QuasiMetric}`
and `Dao.Core.Kernel.{Arithmetic,Unfolding,Observation,Fixpoint,Openness}`.
-/

namespace Dao.Core.Dissipation.CatalyticComposition

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Openness
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Dissipation.CatalyticBlock
open Dao.Core.Dissipation.QuasiMetric

universe u v w z q v₀ w₀ z₀ v₁ w₁ z₁ v₂ w₂ z₂ u₂ v₂'

/-! ## 1. Coupled Open-Component Networks over a Shared Substrate -/

/-- Right-associated product carrier indexed by a non-empty list `head :: tail`. -/
def ListCarrier {α : Type} (S : Type) : List α → Type
  | [] => S
  | _ :: rest => S × ListCarrier S rest

/-- Network pairing a shared substrate `DX` (`none`) with two open components `D₁` (`some false`)
and `D₂` (`some true`). -/
def coupledOpenNetwork {V : Type u} {M : OrderedScale V}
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
theorem sumThreeEq {V : Type u} {M : OrderedScale V} {ι : Type q}
    (a b c : ι) (f : ι → V) :
    M.sum [a, b, c] f = M.add (f a) (M.add (f b) (f c)) :=
  congrArg (fun t => M.add (f a) (M.add (f b) t)) (M.addZero (f c))

/-- Simplifies a 2-node pool sum by dropping the trailing `M.zero`. -/
theorem sumTwoEq {V : Type u} {M : OrderedScale V} {ι : Type q}
    (a b : ι) (f : ι → V) :
    M.sum [a, b] f = M.add (f a) (f b) :=
  congrArg (fun t => M.add (f a) t) (M.addZero (f b))

/-- Right-associated `DiscreteDissipative` fold over a non-empty list `head :: tail`. -/
def listDissipative {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) {α : Type} {S U Y : Type}
    (D : α → DiscreteDissipative V M S U Y) (head : α) :
    (tail : List α) →
    DiscreteDissipative V M (ListCarrier S tail) (ListCarrier U tail) (ListCarrier Y tail)
  | [] => D head
  | next :: rest => coupledScalePair hI (D head) (listDissipative hI D next rest)

/-- Sum of an input-indexed `V`-function over a non-empty list carrier. -/
def listInputSum {V : Type u} (M : OrderedScale V) {α U : Type}
    (f : α → U → V) (head : α) :
    (tail : List α) → ListCarrier U tail → V
  | [], u => f head u
  | next :: rest, u => M.add (f head u.1) (listInputSum M f next rest u.2)

theorem listDissipativeSupplyLe {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) {α S U Y : Type}
    (D : α → DiscreteDissipative V M S U Y) (s : α → U → V)
    (hs : ∀ i x u x', (D i).step x u x' → M.le (s i u) ((D i).outRate u ((D i).out x u))) :
    ∀ (tail : List α) (head : α) (x : ListCarrier S tail)
      (u : ListCarrier U tail) (x' : ListCarrier S tail),
      (listDissipative hI D head tail).step x u x' →
      M.le (listInputSum M s head tail u)
        ((listDissipative hI D head tail).outRate u ((listDissipative hI D head tail).out x u))
  | [], head, x, u, x', hStep => hs head x u x' hStep
  | next :: rest, head, x, u, x', ⟨hHead, hRest⟩ =>
    M.addLeAdd (hs head x.1 u.1 x'.1 hHead)
      (listDissipativeSupplyLe hI D s hs rest next x.2 u.2 x'.2 hRest)

theorem listDissipativeDrawLe {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) {α S U Y : Type}
    (D : α → DiscreteDissipative V M S U Y) (d : α → U → V)
    (hd : ∀ i x u x', (D i).step x u x' → M.le ((D i).inRate u ((D i).out x u)) (d i u)) :
    ∀ (tail : List α) (head : α) (x : ListCarrier S tail)
      (u : ListCarrier U tail) (x' : ListCarrier S tail),
      (listDissipative hI D head tail).step x u x' →
      M.le ((listDissipative hI D head tail).inRate u ((listDissipative hI D head tail).out x u))
        (listInputSum M d head tail u)
  | [], head, x, u, x', hStep => hd head x u x' hStep
  | next :: rest, head, x, u, x', ⟨hHead, hRest⟩ =>
    M.addLeAdd (hd head x.1 u.1 x'.1 hHead)
      (listDissipativeDrawLe hI D d hd rest next x.2 u.2 x'.2 hRest)

/-- Network pairing a shared substrate `DX` with `N` open components (`head :: tail`) via
`listDissipative`. -/
def listOpenNetwork {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) {α X₀ U₀ Y₀ S U Y : Type}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D : α → DiscreteDissipative V M S U Y) (head : α) (tail : List α) :
    Network V M Bool (X₀ × ListCarrier S tail) (U₀ × ListCarrier U tail) :=
  pairNetwork DX (listDissipative hI D head tail)

/-! ## 2. Coupled Open-Component Catalytic Return, Excursion & `Gfp` Viability -/

theorem coupledPooledSupplyLe {V : Type u} {M : OrderedScale V}
    (hI : Interchange M)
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
    M.leTrans (M.addLeAdd (hs₀ p u p' h) (M.addLeAdd (hs₁ p u p' h) (hs₂ p u p' h)))
      (M.leOfEq (sumThreeEq none (some false) (some true)
        (fun j => (coupledOpenNetwork DX D₁ D₂).outRate j p u)).symm)

theorem coupledPooledDrawLe {V : Type u} {M : OrderedScale V}
    (hI : Interchange M)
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
    M.leTrans
      (M.leOfEq (sumThreeEq none (some false) (some true)
        (fun j => (coupledOpenNetwork DX D₁ D₂).inRate j p u)))
      (M.addLeAdd (hd₀ p u p' h) (M.addLeAdd (hd₁ p u p' h) (hd₂ p u p' h)))

theorem listPooledSupplyLe {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) {α X₀ U₀ Y₀ S U Y : Type}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D : α → DiscreteDissipative V M S U Y) (head : α) (tail : List α)
    {Allowed : (X₀ × ListCarrier S tail) → (U₀ × ListCarrier U tail) → Prop}
    {s₀ : U₀ → V} {s : α → U → V}
    (hs₀ : ∀ x u x', DX.step x u x' → M.le (s₀ u) (DX.outRate u (DX.out x u)))
    (hs : ∀ i x u x', (D i).step x u x' → M.le (s i u) ((D i).outRate u ((D i).out x u))) :
    ∀ p u p', ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (M.add (s₀ u.1) (listInputSum M s head tail u.2))
        (((listOpenNetwork hI DX D head tail).pooled hI).outRate u
          (((listOpenNetwork hI DX D head tail).pooled hI).out p u)) :=
  fun p u p' h =>
    M.leTrans
      (M.addLeAdd (hs₀ p.1 u.1 p'.1 h.2.1)
        (listDissipativeSupplyLe hI D s hs tail head p.2 u.2 p'.2 h.2.2))
      (M.leOfEq (sumTwoEq false true
        (fun j => (listOpenNetwork hI DX D head tail).outRate j p u)).symm)

theorem listPooledDrawLe {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) {α X₀ U₀ Y₀ S U Y : Type}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D : α → DiscreteDissipative V M S U Y) (head : α) (tail : List α)
    {Allowed : (X₀ × ListCarrier S tail) → (U₀ × ListCarrier U tail) → Prop}
    {d₀ : U₀ → V} {d : α → U → V}
    (hd₀ : ∀ x u x', DX.step x u x' → M.le (DX.inRate u (DX.out x u)) (d₀ u))
    (hd : ∀ i x u x', (D i).step x u x' → M.le ((D i).inRate u ((D i).out x u)) (d i u)) :
    ∀ p u p', ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed).step p u p' →
      M.le (((listOpenNetwork hI DX D head tail).pooled hI).inRate u
          (((listOpenNetwork hI DX D head tail).pooled hI).out p u))
        (M.add (d₀ u.1) (listInputSum M d head tail u.2)) :=
  fun p u p' h =>
    M.leTrans
      (M.leOfEq (sumTwoEq false true
        (fun j => (listOpenNetwork hI DX D head tail).inRate j p u)))
      (M.addLeAdd (hd₀ p.1 u.1 p'.1 h.2.1)
        (listDissipativeDrawLe hI D d hd tail head p.2 u.2 p'.2 h.2.2))

/-- **Coupled Open-Component Catalytic Block Return (`0` axioms):**
whenever pooled block draws do not exceed pooled block supplies, end-of-block pooled storage does
not exceed start-of-block pooled storage. -/
theorem coupledOpenCatalyticReturn {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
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
  catalyticBlockReturn ((coupledOpenNetwork DX D₁ D₂).pooled hI) hI hCancel
    (fun u => M.add (s₀ u.1) (M.add (s₁ u.2.1) (s₂ u.2.2)))
    (fun u => M.add (d₀ u.1) (M.add (d₁ u.2.1) (d₂ u.2.2)))
    (fun _ _ _ h => And.right h)
    (coupledPooledSupplyLe hI DX D₁ D₂ hs₀ hs₁ hs₂)
    (coupledPooledDrawLe hI DX D₁ D₂ hd₀ hd₁ hd₂)
    hTr hReturn

/-- **Coupled Open-Component Catalytic Block Excursion (`0` axioms):**
whenever an in-block prefix has pooled draws bounded by `M.add B (pooled prefix supplies)`,
intermediate pooled storage stays within `M.add (pooled storage at start) B`. -/
theorem coupledOpenCatalyticExcursion {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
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
  catalyticBlockExcursion ((coupledOpenNetwork DX D₁ D₂).pooled hI) hI hCancel
    (fun a => M.add (s₀ a.1) (M.add (s₁ a.2.1) (s₂ a.2.2)))
    (fun a => M.add (d₀ a.1) (M.add (d₁ a.2.1) (d₂ a.2.2)))
    (fun _ _ _ h => And.right h)
    (coupledPooledSupplyLe hI DX D₁ D₂ hs₀ hs₁ hs₂)
    (coupledPooledDrawLe hI DX D₁ D₂ hd₀ hd₁ hd₂)
    hTr hBorrow

/-- **Coupled Open-Component Stride ≥ 2 Catalytic `Gfp` Viability (`0` axioms):**
for a shared substrate `DX` and two open components `D₁, D₂` over any `StrideGeTwo σ`, pooled
block-boundary return and in-block borrow bound `B` certify `Closed`, eternal `Gfp`, and
all-traces guard preservation. -/
theorem coupledOpenCatalyticGfpViability {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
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
    (∀ p', (∃ us, Trace ((coupledOpenNetwork DX D₁ D₂).pooled hI |>.toProcess Allowed) p₀ us p') →
      guard p') :=
  networkCatalyticBlockGfpViability (coupledOpenNetwork DX D₁ D₂) hI hCancel hStride hEpochStep
    (fun u => M.add (s₀ u.1) (M.add (s₁ u.2.1) (s₂ u.2.2)))
    (fun u => M.add (d₀ u.1) (M.add (d₁ u.2.1) (d₂ u.2.2)))
    (coupledPooledSupplyLe hI DX D₁ D₂ hs₀ hs₁ hs₂)
    (coupledPooledDrawLe hI DX D₁ D₂ hd₀ hd₁ hd₂)
    R B hReturn hBorrow hSound hEp₀ hSub₀

/-- **`N`-Component List Open Catalytic `Gfp` Viability (`0` axioms):**
lifts per-component supply/draw bounds over a shared substrate `DX` and `head :: tail` open
components along `listOpenNetwork` + `Network.pooled`. -/
theorem listOpenCatalyticGfpViability {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
    {α X₀ U₀ Y₀ S U Y : Type}
    (DX : DiscreteDissipative V M X₀ U₀ Y₀)
    (D : α → DiscreteDissipative V M S U Y) (head : α) (tail : List α)
    (Allowed : (X₀ × ListCarrier S tail) → (U₀ × ListCarrier U tail) → Prop)
    {σ : Nat → Nat} (hStride : StrideGeTwo σ)
    {Epoch : Nat → (X₀ × ListCarrier S tail) → Prop}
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
    {guard : (X₀ × ListCarrier S tail) → Prop}
    (hSound : ∀ p, ((listOpenNetwork hI DX D head tail).pooled hI).sublevel (M.add R B) p → guard p)
    {p₀ : X₀ × ListCarrier S tail} (hEp₀ : Epoch (σ 0) p₀)
    (hSub₀ : ((listOpenNetwork hI DX D head tail).pooled hI).sublevel R p₀) :
    Closed (((listOpenNetwork hI DX D head tail).pooled hI).allowedStepRel Allowed)
      (catalyticBlockSet ((listOpenNetwork hI DX D head tail).pooled hI) Allowed σ Epoch R) ∧
    Gfp (guardBoxOp (((listOpenNetwork hI DX D head tail).pooled hI).allowedStepRel Allowed) guard) p₀ ∧
    (∀ p', (∃ us, Trace ((listOpenNetwork hI DX D head tail).pooled hI |>.toProcess Allowed) p₀ us p') →
      guard p') :=
  networkCatalyticBlockGfpViability (listOpenNetwork hI DX D head tail) hI hCancel hStride
    hEpochStep
    (fun u => M.add (s₀ u.1) (listInputSum M s head tail u.2))
    (fun u => M.add (d₀ u.1) (listInputSum M d head tail u.2))
    (listPooledSupplyLe hI DX D head tail hs₀ hs)
    (listPooledDrawLe hI DX D head tail hd₀ hd)
    R B hReturn hBorrow hSound hEp₀ hSub₀

/-! ## 3. Catalytic-Margin Diagonalization & Metric Finite-Library Packing Wall -/

/-- **Two-Relation Constructive Finite Stock Exhaustion (`0` axioms):**
if `near a x` and `near a y` exclude `sep x y`, then no finite list `stock : List B` can
`near`-cover a sequence `d : Nat → B` whose distinct indices are pairwise `sep`-apart. -/
theorem stockUnheldRel {B : Type u} (near sep : B → B → Prop)
    (hCompat : ∀ a x y, near a x → near a y → ¬ sep x y) :
    ∀ (stock : List B) (d : Nat → B),
      (∀ m n, m < n → sep (d m) (d n)) →
      ¬ ∀ n, ∃ b, b ∈ stock ∧ near b (d n)
  | [], _, _, hCov => match hCov 0 with | ⟨_, hb, _⟩ => nomatch hb
  | a :: rest, d, hSep, hCov =>
    have notBoth : ¬ ((∃ k, near a (d (k + k))) ∧ (∃ m, near a (d (m + m + 1)))) :=
      fun ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ =>
        match Nat.lt_or_gt_of_ne (twoNeOdd k m) with
        | .inl hlt => hCompat a (d (k + k)) (d (m + m + 1)) hk hm (hSep _ _ hlt)
        | .inr hgt => hCompat a (d (m + m + 1)) (d (k + k)) hm hk (hSep _ _ hgt)
    have evens : ¬ (∃ k, near a (d (k + k))) → False := fun hNone =>
      stockUnheldRel near sep hCompat rest (fun n => d (n + n))
        (fun _ _ hlt => hSep _ _ (Nat.add_lt_add hlt hlt))
        (fun n => match hCov (n + n) with
          | ⟨b, hb, hNear⟩ => match memConsCases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hNear⟩)
            | .inr hMem => ⟨b, hMem, hNear⟩)
    have odds : ¬ (∃ m, near a (d (m + m + 1))) → False := fun hNone =>
      stockUnheldRel near sep hCompat rest (fun n => d (n + n + 1))
        (fun _ _ hlt => hSep _ _ (Nat.succ_lt_succ (Nat.add_lt_add hlt hlt)))
        (fun n => match hCov (n + n + 1) with
          | ⟨b, hb, hNear⟩ => match memConsCases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hNear⟩)
            | .inr hMem => ⟨b, hMem, hNear⟩)
    evens (fun e => odds (fun o => notBoth ⟨e, o⟩))

/-- Quantitative `r`-approximation of `g : A → B` by a self-indexed family `ψ : A → A → B`. -/
def approx {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    (dB : QuasiDist M B) (ψ : A → A → B) (g : A → B) (r : V) : Prop :=
  Says (fun x y => M.le (dB.d x y) r) ψ g

/-- Triangle-inequality congruence for quantitative approximation. -/
theorem approxSaysCongr {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} {ψ : A → A → B} {g g' : A → B} {r₁ r₂ : V}
    (hApprox : approx dB ψ g r₁) (hClose : ∀ x, M.le (dB.d (g x) (g' x)) r₂) :
    approx dB ψ g' (M.add r₁ r₂) :=
  match hApprox with
  | ⟨a, ha⟩ => ⟨a, fun x =>
      M.leTrans (dB.tri (ψ a x) (g x) (g' x)) (M.addLeAdd (ha x) (hClose x))⟩

/-- A non-expansive DPI observable lifts motion beyond `r` in `dC` to `Openness.Moves` in `dB`. -/
theorem dpiLiftsMoves {V : Type u} {M : OrderedScale V} {B : Type v} {C : Type w}
    {dB : QuasiDist M B} {dC : QuasiDist M C} {obs : B → C}
    (hDPI : IsScaleDPI dB dC obs) {f : B → B} {r : V}
    (hMovesC : ∀ b, ¬ M.le (dC.d (obs b) (obs (f b))) r) :
    Moves (fun x y => M.le (dB.d x y) r) f :=
  fun b hLe => hMovesC b (M.leTrans (hDPI b (f b)) hLe)

/-- **Catalytic Compression Diagonal (`0` axioms):**
combines `Openness.gapUnsaid`, `QuasiDist.tri`, and `IsScaleDPI` to show that no self-indexed
family `ψ` can `r₁`-approximate any target within `r₂` of `gap f ψ` when `f` moves a DPI
observable beyond `M.add r₁ r₂`. -/
theorem catalyticCompressionDiagonal {V : Type u} {M : OrderedScale V}
    {A : Type v} {B : Type w} {C : Type z}
    {dB : QuasiDist M B} {dC : QuasiDist M C} {obs : B → C}
    (hDPI : IsScaleDPI dB dC obs)
    {f : B → B} (ψ : A → A → B) {g : A → B} {r₁ r₂ : V}
    (hMovesC : ∀ b, ¬ M.le (dC.d (obs b) (obs (f b))) (M.add r₁ r₂))
    (hClose : ∀ x, M.le (dB.d (g x) (gap f ψ x)) r₂) :
    ¬ approx dB ψ g r₁ :=
  fun hApprox => gapUnsaid (dpiLiftsMoves hDPI hMovesC) ψ (approxSaysCongr hApprox hClose)

/-- Any two diagonal gaps at distinct stages `m < n` of an `Openness.Unfolds` are separated
beyond `tol` at some diagonal witness `a : A`. -/
theorem approxGapsFarSlack {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Unfolds same f φ)
    {rChase : V} (hChase : ∀ x y, same x y → M.le (dB.d x y) rChase)
    {tol : V} (hMoves : Moves (fun x y => M.le (dB.d x y) (M.add rChase tol)) f)
    {m n : Nat} (hlt : m < n) :
    ∃ a, ¬ M.le (dB.d (gap f (φ m) a) (gap f (φ n) a)) tol := by
  obtain ⟨k, hk⟩ := leDest hlt
  have hSays : Says same (φ n) (gap f (φ m)) := hk ▸ U.keepsOn (m + 1) k (U.chases m)
  obtain ⟨a, ha⟩ := hSays
  refine ⟨a, fun hFar => ?_⟩
  have hSelf : M.le (dB.d (φ n a a) (gap f (φ m) a)) rChase := hChase _ _ (ha a)
  have hTri : M.le (dB.d (φ n a a) (f (φ n a a)))
      (M.add (dB.d (φ n a a) (gap f (φ m) a))
        (dB.d (gap f (φ m) a) (gap f (φ n) a))) :=
    dB.tri (φ n a a) (gap f (φ m) a) (f (φ n a a))
  exact hMoves (φ n a a) (M.leTrans hTri (M.addLeAdd hSelf hFar))

/-- **Metric Finite-Library Packing Wall with Chase Slack (`0` axioms):**
no finite library `stock : List (A → B)` `r`-covers every diagonal gap of `U` when `dB` is
symmetric and `f` moves every value beyond `M.add rChase (M.add r r)`. -/
theorem metricPackingWallSlack {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} (hSymm : ∀ x y, M.le (dB.d x y) (dB.d y x))
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Unfolds same f φ)
    {rChase : V} (hChase : ∀ x y, same x y → M.le (dB.d x y) rChase)
    {r : V} (hMoves : Moves (fun x y => M.le (dB.d x y) (M.add rChase (M.add r r))) f)
    (stock : List (A → B)) :
    ¬ ∀ n, ∃ g, g ∈ stock ∧ ∀ x, M.le (dB.d (g x) (gap f (φ n) x)) r :=
  stockUnheldRel
    (near := fun g h => ∀ x, M.le (dB.d (g x) (h x)) r)
    (sep := fun h₁ h₂ => ∃ x, ¬ M.le (dB.d (h₁ x) (h₂ x)) (M.add r r))
    (fun a h₁ h₂ ha₁ ha₂ ⟨x, hFar⟩ =>
      hFar (M.leTrans (dB.tri (h₁ x) (a x) (h₂ x))
        (M.addLeAdd (M.leTrans (hSymm (h₁ x) (a x)) (ha₁ x)) (ha₂ x))))
    stock (fun n => gap f (φ n))
    (fun _ _ hlt => approxGapsFarSlack U hChase hMoves hlt)

/-- **Metric Finite-Library Packing Wall at Zero Chase Error (`0` axioms).** -/
theorem metricPackingWall {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} (hSymm : ∀ x y, M.le (dB.d x y) (dB.d y x))
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Unfolds same f φ)
    (hZero : ∀ x y, same x y → M.le (dB.d x y) M.zero)
    {r : V} (hMoves : Moves (fun x y => M.le (dB.d x y) (M.add r r)) f)
    (stock : List (A → B)) :
    ¬ ∀ n, ∃ g, g ∈ stock ∧ ∀ x, M.le (dB.d (g x) (gap f (φ n) x)) r :=
  metricPackingWallSlack hSymm U hZero
    (fun b hLe => hMoves b (M.leTrans hLe (M.leOfEq (M.zeroAdd (M.add r r)))))
    stock

/-! ## 4. Joins to `DiscreteDissipative`, `ContractiveSublevel`, and `VSimulation` -/

/-- Canonical symmetric `Nat` quasi-metric over `natOrderedScale` using `Arithmetic.distNat`. -/
def natQuasiDist : QuasiDist natOrderedScale Nat where
  d := distNat
  refl := distNatSelf
  tri := distNatTri

/-- Single-step strict catalytic load separates states beyond margin `r` under any DPI map. -/
theorem catalyticLoadStepFar {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    {dX : QuasiDist natOrderedScale X}
    (hDPI : IsScaleDPI dX natQuasiDist D.storage)
    {x x' : X} {u : U} {r : Nat}
    (hBal : D.storage x + D.inRate u (D.out x u) ≤ D.storage x' + D.outRate u (D.out x u))
    (hLoad : D.outRate u (D.out x u) + r < D.inRate u (D.out x u)) :
    ¬ (dX.d x x' ≤ r) := by
  intro hLe
  have hDiff : D.storage x' - D.storage x ≤ r :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (hDPI x x') hLe)
  have hUpper : D.storage x' ≤ D.storage x + r :=
    Nat.le_trans (leSubAddNat (D.storage x') (D.storage x))
      (Nat.add_comm (D.storage x' - D.storage x) (D.storage x) ▸
        Nat.add_le_add_left hDiff (D.storage x))
  have hSum : D.storage x + D.inRate u (D.out x u) ≤
      D.storage x + (D.outRate u (D.out x u) + r) :=
    Nat.le_trans hBal
      (Nat.le_trans (Nat.add_le_add_right hUpper _)
        (Nat.le_of_eq ((Nat.add_assoc (D.storage x) r _).trans
          (congrArg (D.storage x + ·) (Nat.add_comm r _)))))
  exact Nat.not_lt_of_le (leOfAddLeAddLeft hSum) hLoad

/-- Single-step strict dissipative drain separates states beyond margin `r` under any DPI map. -/
theorem dissipativeDrainStepFar {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    {dX : QuasiDist natOrderedScale X}
    (hDPI : IsScaleDPI dX natQuasiDist D.storage)
    {x x' : X} {u : U} {r : Nat}
    (hStep : D.step x u x')
    (hDrain : D.inRate u (D.out x u) + r < D.outRate u (D.out x u)) :
    ¬ (dX.d x x' ≤ r) := by
  intro hLe
  have hDiff : D.storage x - D.storage x' ≤ r :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (hDPI x x') hLe)
  have hUpper : D.storage x ≤ D.storage x' + r :=
    Nat.le_trans (leSubAddNat (D.storage x) (D.storage x'))
      (Nat.add_comm (D.storage x - D.storage x') (D.storage x') ▸
        Nat.add_le_add_left hDiff (D.storage x'))
  have hSum : D.storage x' + D.outRate u (D.out x u) ≤
      D.storage x' + (D.inRate u (D.out x u) + r) :=
    Nat.le_trans (D.dissipative x u x' hStep)
      (Nat.le_trans (Nat.add_le_add_right hUpper _)
        (Nat.le_of_eq ((Nat.add_assoc (D.storage x') r _).trans
          (congrArg (D.storage x' + ·) (Nat.add_comm r _)))))
  exact Nat.not_lt_of_le (leOfAddLeAddLeft hSum) hDrain

/-- Fuel bound along consecutive strict drains: `us.length * (r + 1) + storage x' ≤ storage x`. -/
theorem dissipativeDrainTraceFuel {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    {Allowed : X → U → Prop} {r : Nat}
    (hDrain : ∀ y a, Allowed y a → D.inRate a (D.out y a) + r < D.outRate a (D.out y a)) :
    ∀ {x x' : X} {us : List U},
      Trace (D.toProcess Allowed) x us x' →
      us.length * (r + 1) + D.storage x' ≤ D.storage x
  | x, _, [], .nil _ => by
    rw [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Nat.le_refl (D.storage x)
  | x, x', u :: us, @Trace.cons _ _ _ _ m _ _ _ hStep rest =>
    have hIH := dissipativeDrainTraceFuel D hDrain rest
    have hDr : D.inRate u (D.out x u) + (r + 1) ≤ D.outRate u (D.out x u) := hDrain x u hStep.1
    have hStepFuel : D.storage m + (r + 1) ≤ D.storage x :=
      leOfAddLeAddRight (D.inRate u (D.out x u))
        (by
          have h1 : D.storage m + (r + 1) + D.inRate u (D.out x u) =
              D.storage m + (D.inRate u (D.out x u) + (r + 1)) :=
            (Nat.add_assoc _ _ _).trans (congrArg (D.storage m + ·) (Nat.add_comm (r + 1) _))
          exact h1 ▸ Nat.le_trans (Nat.add_le_add_left hDr (D.storage m))
            (D.dissipative x u m hStep.2))
    have hLen : (u :: us).length * (r + 1) + D.storage x' =
        (us.length * (r + 1) + D.storage x') + (r + 1) := by
      change (us.length + 1) * (r + 1) + D.storage x' =
        (us.length * (r + 1) + D.storage x') + (r + 1)
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (r + 1) (D.storage x'), ← Nat.add_assoc]
    hLen ▸ Nat.le_trans (Nat.add_le_add_right hIH (r + 1)) hStepFuel

/-- No self-tracking catalytic `ContractiveSublevel` can stay inside its cone when a step reaches
a family member whose reference lies within `r₂` of `gap f ψ`. -/
theorem contractiveNoSelfTrackingCatalytic
    {V : Type u} {M : OrderedScale V}
    {S : Type v} {Act : Type w} {A : Type z} {B : Type u₂} {C : Type v₂'}
    (cone : ContractiveSublevel M S Act)
    {dB : QuasiDist M B} {dC : QuasiDist M C}
    (obsB : A → S → B) (obsC : B → C)
    (hDPIB : ∀ x, IsScaleDPI cone.metric dB (obsB x))
    (hDPIC : IsScaleDPI dB dC obsC)
    {f : B → B} (ψ : A → A → B) {r₂ : V}
    (hMovesC : ∀ b, ¬ M.le (dC.d (obsC b) (obsC (f b))) (M.add cone.radius r₂))
    {s t : S} {a : Act} (hStep : cone.proc.step s a t)
    {q : A} (hState : ∀ x, obsB x t = ψ q x)
    (hRef : ∀ x, M.le (dB.d (obsB x (cone.ref t)) (gap f ψ x)) r₂) :
    ¬ cone.coneSet s :=
  fun hs =>
    have ht : M.le (cone.metric.d t (cone.ref t)) cone.radius :=
      cone.closed s hs t ⟨a, hStep⟩
    have hApprox : approx dB ψ (fun x => obsB x (cone.ref t)) cone.radius :=
      ⟨q, fun x =>
        M.leTrans
          (M.leOfEq (congrArg (fun u => dB.d u (obsB x (cone.ref t))) (hState x).symm))
          (M.leTrans (hDPIB x t (cone.ref t)) ht)⟩
    catalyticCompressionDiagonal hDPIC ψ hMovesC hRef hApprox

/-- No absorbing-radius `VSimulation` can track a step whose target lies within `r₂` of `gap f ψ`
while `f` moves a DPI observable beyond `radius + r₂`. -/
theorem vSimNoCatalyticSelfSim
    {V : Type u} {M : OrderedScale V}
    {S : Type v} {Act : Type w} {Q : Type z} {ActQ : Type q} {B : Type u₂} {C : Type v₂'}
    {P : Process S Act} {R : Process Q ActQ} (sim : VSimulation M P R)
    {radius r₀ r₂ : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {dB : QuasiDist M B} {dC : QuasiDist M C} {obsC : B → C}
    (hDPIC : IsScaleDPI dB dC obsC)
    {f : B → B} (ψ : Q → Q → B) (eval : S → Q → B)
    (hSimApprox : ∀ s q r, sim.near s q r → ∀ x, M.le (dB.d (ψ q x) (eval s x)) r)
    (hMovesC : ∀ b, ¬ M.le (dC.d (obsC b) (obsC (f b))) (M.add radius r₂))
    {s s' : S} {a : Act} (hStep : P.step s a s')
    (hGap : ∀ x, M.le (dB.d (eval s' x) (gap f ψ x)) r₂)
    {q : Q} (hr₀ : M.le r₀ radius) :
    ¬ sim.near s q r₀ :=
  fun hNear =>
    match sim.absorbStep hAbsorb hStep (sim.nearMono hr₀ hNear) with
    | ⟨_, q', _, hNear'⟩ =>
      catalyticCompressionDiagonal hDPIC ψ hMovesC hGap ⟨q', hSimApprox s' q' radius hNear'⟩

/-! ## 5. Concrete Non-Vacuous Witnesses -/

private theorem mod2Add2 (n : Nat) : (n + 2) % 2 = n % 2 :=
  modAddSelf 2 (Nat.succ_pos 1) n

private theorem twoMulMod2 : ∀ k : Nat, (2 * k) % 2 = 0
  | 0 => rfl
  | k + 1 => by rw [Nat.mul_succ 2 k, mod2Add2, twoMulMod2 k]

private theorem mul2Add1Mod2 : ∀ m : Nat, (m * 2 + 1) % 2 = 1
  | 0 => rfl
  | m + 1 => by
    have hStep : (m + 1) * 2 + 1 = (m * 2 + 1) + 2 :=
      (congrArg (· + 1) (Nat.succ_mul m 2)).trans (Nat.add_right_comm (m * 2) 2 1)
    rw [hStep, mod2Add2, mul2Add1Mod2 m]

private theorem mul2Mod2 : ∀ m : Nat, (m * 2) % 2 = 0
  | 0 => rfl
  | m + 1 => by rw [Nat.succ_mul m 2, mod2Add2, mul2Mod2 m]

private theorem succMod2EqOne {t : Nat} (h0 : t % 2 = 0) : (t + 1) % 2 = 1 := by
  have hDecomp := (divModDecomp (Nat.succ_pos 1) t).1
  have hNext : t + 1 = (t / 2) * 2 + 1 := congrArg (· + 1) ((h0 ▸ hDecomp).trans (Nat.add_zero _))
  exact hNext ▸ mul2Add1Mod2 (t / 2)

private theorem succMod2EqZero {t : Nat} (h1 : t % 2 = 1) : (t + 1) % 2 = 0 := by
  have hDecomp := (divModDecomp (Nat.succ_pos 1) t).1
  have hNext : t + 1 = (t / 2 + 1) * 2 :=
    calc t + 1
        = ((t / 2) * 2 + 1) + 1 := congrArg (· + 1) (h1 ▸ hDecomp)
      _ = (t / 2) * 2 + 2 := Nat.add_assoc _ 1 1
      _ = (t / 2 + 1) * 2 := (Nat.succ_mul (t / 2) 2).symm
  exact hNext ▸ mul2Mod2 (t / 2 + 1)

private theorem mod2BeqPair (t : Nat) :
    (t % 2 = 0 ∧ Nat.beq (t % 2) 0 = true ∧ Nat.beq ((t + 1) % 2) 0 = false) ∨
      (t % 2 = 1 ∧ Nat.beq (t % 2) 0 = false ∧ Nat.beq ((t + 1) % 2) 0 = true) :=
  have hCases : t % 2 = 0 ∨ t % 2 = 1 := by
    have hLt := (divModDecomp (Nat.succ_pos 1) t).2
    match hRem : t % 2, hLt with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr rfl
    | n + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
  match hCases with
  | .inl hRem =>
    have h1 : (t + 1) % 2 = 1 := succMod2EqOne hRem
    .inl ⟨hRem, natBeqTrueIff.mpr hRem, by
      cases h : Nat.beq ((t + 1) % 2) 0 with
      | false => rfl
      | true => exact absurd (h1.symm.trans (natBeqTrueIff.mp h)) (succNeZero 0)⟩
  | .inr hRem =>
    have h0 : (t + 1) % 2 = 0 := succMod2EqZero hRem
    .inr ⟨hRem, by
      cases h : Nat.beq (t % 2) 0 with
      | false => rfl
      | true => exact absurd (hRem.symm.trans (natBeqTrueIff.mp h)) (succNeZero 0),
      natBeqTrueIff.mpr h0⟩

private theorem threeMulEqAdd (B : Nat) : 3 * B = B + (B + B) := by
  change (2 + 1) * B = B + (B + B)
  rw [Nat.succ_mul 2 B]
  change (1 + 1) * B + B = B + (B + B)
  rw [Nat.succ_mul 1 B, Nat.one_mul, Nat.add_assoc]

private theorem traceEqTwo {S : Type u} {A : Type v} {P : Process S A} {x₀ x' : S} {w : List A}
    (hLen : w.length = 2) (hTr : Trace P x₀ w x') :
    ∃ a₀ s₁ a₁, w = [a₀, a₁] ∧ P.step x₀ a₀ s₁ ∧ P.step s₁ a₁ x' := by
  cases hTr with
  | nil => exact absurd hLen (succNeZero 1).symm
  | cons h₀ rest₁ =>
    cases rest₁ with
    | nil => exact absurd (Nat.succ.inj hLen) (succNeZero 0).symm
    | cons h₁ rest₂ =>
      cases rest₂ with
      | nil => exact ⟨_, _, _, rfl, h₀, h₁⟩
      | cons _ _ => exact absurd (Nat.succ.inj (Nat.succ.inj hLen)) (succNeZero _)

private theorem traceLtTwo {S : Type u} {A : Type v} {P : Process S A} {x₀ x' : S} {w : List A}
    (hLt : w.length < 2) (hTr : Trace P x₀ w x') :
    (w = [] ∧ x' = x₀) ∨ (∃ a₀, w = [a₀] ∧ P.step x₀ a₀ x') := by
  cases hTr with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h₀ rest₁ =>
    cases rest₁ with
    | nil => exact .inr ⟨_, rfl, h₀⟩
    | cons _ _ =>
      exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLt)) (Nat.not_succ_le_zero _)

/-- Simple conserved `Nat` buffer substrate component. -/
def natBufferComponent : DiscreteDissipative Nat natOrderedScale Nat (Nat × Nat) Nat where
  step x u x' := x' + u.2 = x + u.1
  out x _ := x
  storage x := x
  inRate u _ := u.1
  outRate u _ := u.2
  dissipative _ _ _ hStep := Nat.le_of_eq hStep

/-- Coupled open composite: shared substrate `natBufferComponent` + two `catBuf B` components. -/
def coupledCatD (B : Nat) :
    DiscreteDissipative Nat natOrderedScale
      (Nat × ((Nat × Bool) × (Nat × Bool)))
      ((Nat × Nat) × (Bool × Bool))
      (Nat × ((Nat × Bool) × (Nat × Bool))) :=
  (coupledOpenNetwork natBufferComponent (catBuf B) (catBuf B)).pooled natOrderedScaleInterchange

/-- Synchronized cyclic borrow-and-return admissibility for `coupledCatD B`. -/
def coupledCatAllowed (B : Nat)
    (p : Nat × ((Nat × Bool) × (Nat × Bool)))
    (u : (Nat × Nat) × (Bool × Bool)) : Prop :=
  p.2.1.2 = p.2.2.2 ∧
  u.2.1 = p.2.1.2 ∧
  u.2.2 = p.2.2.2 ∧
  u.1 = ((catBuf B).inRate u.2.1 0, (catBuf B).outRate u.2.1 0)

theorem coupledCatStorageEq (B : Nat) (p : Nat × ((Nat × Bool) × (Nat × Bool))) :
    (coupledCatD B).storage p = p.1 + (p.2.1.1 + p.2.2.1) :=
  sumThreeEq (M := natOrderedScale) none (some false) (some true)
    (fun j => (coupledOpenNetwork natBufferComponent (catBuf B) (catBuf B)).storage j p)

/-- Stride-2 phase epoch for the coupled composite. -/
def coupledCatEpoch (t : Nat) (p : Nat × ((Nat × Bool) × (Nat × Bool))) : Prop :=
  (t % 2 = 0 ∧ p.2.1.2 = false ∧ p.2.2.2 = false) ∨
    (t % 2 = 1 ∧ p.2.1.2 = true ∧ p.2.2.2 = true)

theorem coupledCatStepEven (R B : Nat) :
    ((coupledCatD B).toProcess (coupledCatAllowed B)).step
      (R, ((0, false), (0, false))) ((B, 0), (false, false))
      (R + B, ((B, true), (B, true))) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl,
   ⟨(Nat.zero_add B).symm, rfl⟩, ⟨(Nat.zero_add B).symm, rfl⟩⟩

theorem coupledCatStepOdd (R B : Nat) :
    ((coupledCatD B).toProcess (coupledCatAllowed B)).step
      (R + B, ((B, true), (B, true))) ((0, B), (true, true))
      (R, ((0, false), (0, false))) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, (Nat.add_zero (R + B)).symm, ⟨Nat.zero_add B, rfl⟩, ⟨Nat.zero_add B, rfl⟩⟩

theorem coupledCatEpochStep (B : Nat) :
    ∀ t p u p', coupledCatEpoch t p →
      ((coupledCatD B).toProcess (coupledCatAllowed B)).step p u p' →
      coupledCatEpoch (t + 1) p' :=
  fun _ _ u _ hEp ⟨⟨_, hu1, hu2, _⟩, _, hS1, hS2⟩ =>
    match hEp with
    | .inl ⟨h0, h1, h2⟩ =>
      have e1 : u.2.1 = false := hu1.trans h1
      have e2 : u.2.2 = false := hu2.trans h2
      .inr ⟨succMod2EqOne h0, (e1 ▸ hS1).2, (e2 ▸ hS2).2⟩
    | .inr ⟨h1m, h1, h2⟩ =>
      have e1 : u.2.1 = true := hu1.trans h1
      have e2 : u.2.2 = true := hu2.trans h2
      .inl ⟨succMod2EqZero h1m, (e1 ▸ hS1).2, (e2 ▸ hS2).2⟩

theorem coupledCatBlockReturn (B : Nat) :
    ∀ k p₀ w p', coupledCatEpoch (strideTwo k) p₀ →
      w.length = strideTwo (k + 1) - strideTwo k →
      Trace ((coupledCatD B).toProcess (coupledCatAllowed B)) p₀ w p' →
      natOrderedScale.sum w (fun u =>
        natBufferComponent.inRate u.1 0 + ((catBuf B).inRate u.2.1 0 + (catBuf B).inRate u.2.2 0)) ≤
      natOrderedScale.sum w (fun u =>
        natBufferComponent.outRate u.1 0 + ((catBuf B).outRate u.2.1 0 + (catBuf B).outRate u.2.2 0)) :=
  fun k p₀ w p' hEp hLen hTr => by
    have hMod0 : strideTwo k % 2 = 0 := twoMulMod2 k
    have hPh0 : p₀.2.1.2 = false ∧ p₀.2.2.2 = false := match hEp with
      | .inl ⟨_, h1, h2⟩ => ⟨h1, h2⟩
      | .inr ⟨h1, _, _⟩ => absurd (hMod0.symm.trans h1) (succNeZero 0).symm
    obtain ⟨_, _, _, rfl, h₀, h₁⟩ := traceEqTwo (hLen.trans (strideTwoGap k)) hTr
    have hu₀1 : _ = false := h₀.1.2.1.trans hPh0.1
    have hu₀2 : _ = false := h₀.1.2.2.1.trans hPh0.2
    have hu₀0 := h₀.1.2.2.2
    rw [hu₀1] at hu₀0
    have hs₀1 := h₀.2.2.1
    have hs₀2 := h₀.2.2.2
    rw [hu₀1] at hs₀1
    rw [hu₀2] at hs₀2
    have hu₁1 : _ = true := h₁.1.2.1.trans hs₀1.2
    have hu₁2 : _ = true := h₁.1.2.2.1.trans hs₀2.2
    have hu₁0 := h₁.1.2.2.2
    rw [hu₁1] at hu₁0
    dsimp [OrderedScale.sum]
    rw [hu₀0, hu₀1, hu₀2, hu₁0, hu₁1, hu₁2]
    exact Nat.le_of_eq (Nat.zero_add (B + (B + B))).symm

theorem coupledCatBlockBorrow (B : Nat) :
    ∀ k p₀ w u, coupledCatEpoch (strideTwo k) p₀ →
      w.length < strideTwo (k + 1) - strideTwo k →
      Trace ((coupledCatD B).toProcess (coupledCatAllowed B)) p₀ w u →
      natOrderedScale.sum w (fun a =>
        natBufferComponent.inRate a.1 0 + ((catBuf B).inRate a.2.1 0 + (catBuf B).inRate a.2.2 0)) ≤
      3 * B + natOrderedScale.sum w (fun a =>
        natBufferComponent.outRate a.1 0 + ((catBuf B).outRate a.2.1 0 + (catBuf B).outRate a.2.2 0)) :=
  fun k p₀ w u hEp hLt hTr => by
    have hMod0 : strideTwo k % 2 = 0 := twoMulMod2 k
    have hPh0 : p₀.2.1.2 = false ∧ p₀.2.2.2 = false := match hEp with
      | .inl ⟨_, h1, h2⟩ => ⟨h1, h2⟩
      | .inr ⟨h1, _, _⟩ => absurd (hMod0.symm.trans h1) (succNeZero 0).symm
    rcases traceLtTwo (strideTwoGap k ▸ hLt) hTr with ⟨rfl, rfl⟩ | ⟨_, rfl, h₀⟩
    · exact Nat.zero_le (3 * B + 0)
    · have hu₀1 : _ = false := h₀.1.2.1.trans hPh0.1
      have hu₀2 : _ = false := h₀.1.2.2.1.trans hPh0.2
      have hu₀0 := h₀.1.2.2.2
      rw [hu₀1] at hu₀0
      dsimp [OrderedScale.sum]
      rw [hu₀0, hu₀1, hu₀2]
      exact Nat.le_of_eq (threeMulEqAdd B).symm

/-- Live infinite oscillating run of `coupledCatD B` oscillating pooled storage `R ↔ R + 3 * B`. -/
def coupledOscRun (R B : Nat) : Run ((coupledCatD B).toProcess (coupledCatAllowed B)) where
  state t := cond (Nat.beq (t % 2) 0)
    (R, ((0, false), (0, false)))
    (R + B, ((B, true), (B, true)))
  act t :=
    let b := !(Nat.beq (t % 2) 0)
    (((catBuf B).inRate b 0, (catBuf B).outRate b 0), (b, b))
  step t :=
    match mod2BeqPair t with
    | .inl ⟨_, hBeq0, hBeq1⟩ => by
      show ((coupledCatD B).toProcess (coupledCatAllowed B)).step
        (cond (Nat.beq (t % 2) 0) (R, ((0, false), (0, false))) (R + B, ((B, true), (B, true))))
        (((catBuf B).inRate (!(Nat.beq (t % 2) 0)) 0, (catBuf B).outRate (!(Nat.beq (t % 2) 0)) 0),
         (!(Nat.beq (t % 2) 0), !(Nat.beq (t % 2) 0)))
        (cond (Nat.beq ((t + 1) % 2) 0) (R, ((0, false), (0, false)))
          (R + B, ((B, true), (B, true))))
      rw [hBeq0, hBeq1]
      exact coupledCatStepEven R B
    | .inr ⟨_, hBeq1, hBeq0⟩ => by
      show ((coupledCatD B).toProcess (coupledCatAllowed B)).step
        (cond (Nat.beq (t % 2) 0) (R, ((0, false), (0, false))) (R + B, ((B, true), (B, true))))
        (((catBuf B).inRate (!(Nat.beq (t % 2) 0)) 0, (catBuf B).outRate (!(Nat.beq (t % 2) 0)) 0),
         (!(Nat.beq (t % 2) 0), !(Nat.beq (t % 2) 0)))
        (cond (Nat.beq ((t + 1) % 2) 0) (R, ((0, false), (0, false)))
          (R + B, ((B, true), (B, true))))
      rw [hBeq1, hBeq0]
      exact coupledCatStepOdd R B

/-- **Coupled Open Stride-2 Witness (`0` axioms):**
for all `R, B : Nat` with `0 < B`:
1. 1-step pooled neutrality fails on `coupledCatD B`.
2. NO pooled storage sublevel `(coupledCatD B).sublevel R'` is 1-step `Closed`.
3. `coupledOpenCatalyticGfpViability` certifies `Closed`, eternal `Gfp`, and `ViabilityKernel`
   at `(R, ((0, false), (0, false)))` for guard `storage ≤ R + 3 * B`.
4. `coupledOscRun R B` witnesses a live infinite run oscillating pooled storage `R ↔ R + 3 * B`. -/
theorem coupledOpenStrideTwoWitness (R B : Nat) (hB : 0 < B) :
    let D := coupledCatD B
    let p₀ : Nat × ((Nat × Bool) × (Nat × Bool)) := (R, ((0, false), (0, false)))
    let guard := fun p => D.storage p ≤ R + 3 * B
    (∃ p u, coupledCatAllowed B p u ∧ D.outRate u (D.out p u) < D.inRate u (D.out p u)) ∧
    (∀ R', ¬ Closed (D.allowedStepRel (coupledCatAllowed B)) (D.sublevel R')) ∧
    (Gfp (guardBoxOp (D.allowedStepRel (coupledCatAllowed B)) guard) p₀ ∧
      ViabilityKernel (D.toProcess (coupledCatAllowed B)) guard p₀ ∧
      (∀ k, (coupledOscRun R B).state (2 * k) = p₀ ∧
            (coupledOscRun R B).state (2 * k + 1) = (R + B, ((B, true), (B, true))) ∧
            D.storage ((coupledOscRun R B).state (2 * k)) = R ∧
            D.storage ((coupledOscRun R B).state (2 * k + 1)) = R + 3 * B)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(R, ((0, false), (0, false))), ((B, 0), (false, false)),
      ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    have hOut : (coupledCatD B).outRate ((B, 0), (false, false))
        (R, ((0, false), (0, false))) = 0 :=
      sumThreeEq (M := natOrderedScale) none (some false) (some true)
        (fun j => (coupledOpenNetwork natBufferComponent (catBuf B) (catBuf B)).outRate j
          (R, ((0, false), (0, false))) ((B, 0), (false, false)))
    have hIn : (coupledCatD B).inRate ((B, 0), (false, false))
        (R, ((0, false), (0, false))) = 3 * B :=
      (sumThreeEq (M := natOrderedScale) none (some false) (some true)
        (fun j => (coupledOpenNetwork natBufferComponent (catBuf B) (catBuf B)).inRate j
          (R, ((0, false), (0, false))) ((B, 0), (false, false)))).trans (threeMulEqAdd B).symm
    change (coupledCatD B).outRate ((B, 0), (false, false)) (R, ((0, false), (0, false))) <
      (coupledCatD B).inRate ((B, 0), (false, false)) (R, ((0, false), (0, false)))
    rw [hOut, hIn]
    exact Nat.lt_of_lt_of_le hB (by
      rw [threeMulEqAdd B]
      exact Nat.le_add_right B (B + B))
  · intro R' hClosed
    have hStep := coupledCatStepEven R' B
    have hSub : (coupledCatD B).sublevel R' (R' + B, ((B, true), (B, true))) :=
      hClosed (R', ((0, false), (0, false)))
        (by
          show (coupledCatD B).storage (R', ((0, false), (0, false))) ≤ R'
          rw [coupledCatStorageEq]
          exact Nat.le_refl R')
        (R' + B, ((B, true), (B, true)))
        ⟨((B, 0), (false, false)), hStep⟩
    have hStor : (coupledCatD B).storage (R' + B, ((B, true), (B, true))) = R' + 3 * B := by
      rw [coupledCatStorageEq, Nat.add_assoc R' B (B + B), ← threeMulEqAdd B]
    have hLe : R' + 3 * B ≤ R' := by
      change (coupledCatD B).storage (R' + B, ((B, true), (B, true))) ≤ R' at hSub
      rwa [hStor] at hSub
    have hPos : 0 < 3 * B := Nat.lt_of_lt_of_le hB (by
      rw [threeMulEqAdd B]
      exact Nat.le_add_right B (B + B))
    exact Nat.not_lt_of_le hLe ((Nat.add_zero R') ▸ Nat.add_lt_add_left hPos R')
  · have hEp₀ : coupledCatEpoch (strideTwo 0) (R, ((0, false), (0, false))) := .inl ⟨rfl, rfl, rfl⟩
    have hSub₀ : (coupledCatD B).sublevel R (R, ((0, false), (0, false))) := by
      show (coupledCatD B).storage (R, ((0, false), (0, false))) ≤ R
      rw [coupledCatStorageEq]
      exact Nat.le_refl R
    have hViab := coupledOpenCatalyticGfpViability
      natOrderedScaleInterchange natOrderedScaleRightCancellative
      natBufferComponent (catBuf B) (catBuf B)
      (coupledCatAllowed B) strideTwoGeTwo (coupledCatEpochStep B)
      (fun u => natBufferComponent.outRate u 0)
      (fun u => (catBuf B).outRate u 0)
      (fun u => (catBuf B).outRate u 0)
      (fun u => natBufferComponent.inRate u 0)
      (fun u => (catBuf B).inRate u 0)
      (fun u => (catBuf B).inRate u 0)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      R (3 * B) (coupledCatBlockReturn B) (coupledCatBlockBorrow B)
      (guard := fun p => (coupledCatD B).storage p ≤ R + 3 * B)
      (fun _ hx => hx) hEp₀ hSub₀
    refine ⟨hViab.2.1, kernelIffGfp.mpr hViab.2.1, fun k => ?_⟩
    have hBeq0 : Nat.beq ((2 * k) % 2) 0 = true := natBeqTrueIff.mpr (twoMulMod2 k)
    have h1 : (2 * k + 1) % 2 = 1 := succMod2EqOne (twoMulMod2 k)
    have hBeq1 : Nat.beq ((2 * k + 1) % 2) 0 = false := by
      cases h : Nat.beq ((2 * k + 1) % 2) 0 with
      | false => rfl
      | true => exact absurd (h1.symm.trans (natBeqTrueIff.mp h)) (succNeZero 0)
    have hS0 : (coupledOscRun R B).state (2 * k) = (R, ((0, false), (0, false))) := by
      show cond (Nat.beq ((2 * k) % 2) 0) _ _ = _
      rw [hBeq0]
      rfl
    have hS1 : (coupledOscRun R B).state (2 * k + 1) = (R + B, ((B, true), (B, true))) := by
      show cond (Nat.beq ((2 * k + 1) % 2) 0) _ _ = _
      rw [hBeq1]
      rfl
    have hStor0 : (coupledCatD B).storage ((coupledOscRun R B).state (2 * k)) = R := by
      rw [hS0, coupledCatStorageEq]
      rfl
    have hStor1 : (coupledCatD B).storage ((coupledOscRun R B).state (2 * k + 1)) = R + 3 * B := by
      rw [hS1, coupledCatStorageEq, Nat.add_assoc R B (B + B), ← threeMulEqAdd B]
    exact ⟨hS0, hS1, hStor0, hStor1⟩

/-- Exact `δ`-shift endomap on `Nat`. -/
def flipδ (δ b : Nat) : Nat :=
  if b < δ then b + δ else b - δ

theorem flipδDist (δ b : Nat) : distNat b (flipδ δ b) = δ :=
  match Nat.lt_or_ge b δ with
  | .inl hlt => by
    unfold flipδ
    rw [itePos' hlt]
    unfold distNat
    rw [subEqZeroOfLe (Nat.le_add_right b δ), Nat.zero_add, addSubCancelLeft]
  | .inr hge => by
    unfold flipδ
    rw [iteNeg' (Nat.not_lt_of_ge hge)]
    unfold distNat
    rw [subEqZeroOfLe (Nat.sub_le b δ), Nat.add_zero]
    exact addRightCancel (b - δ)
      ((subAddCancel (Nat.sub_le b δ)).trans (addSubOfLe hge).symm)

theorem flipδMoves {δ r : Nat} (hlt : r < δ) :
    Moves (fun x y => natQuasiDist.d x y ≤ r) (flipδ δ) :=
  fun b hLe =>
    Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_eq (flipδDist δ b).symm) hLe) hlt

/-- Constructive `Nat`-valued diagonal unfolding at step `δ`. -/
def natUnfolding (δ : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, x => if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x

theorem natUnfoldingFresh (δ : Nat) : ∀ n a, n < a → ∀ x, natUnfolding δ n a x = 0
  | 0, _, _, _ => rfl
  | n + 1, a, h, x => by
    have ne : a ≠ n + 1 := fun e => Nat.lt_irrefl (n + 1) (e ▸ h)
    show (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = 0
    exact (iteNeg' ne).trans (natUnfoldingFresh δ n a (Nat.lt_of_succ_lt h) x)

theorem natUnfoldingZero (δ : Nat) : ∀ n x, natUnfolding δ n 0 x = 0
  | 0, _ => rfl
  | n + 1, x => by
    show (if (0 : Nat) = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n 0 x) = 0
    exact (iteNeg' (succNeZero n).symm).trans (natUnfoldingZero δ n x)

theorem natUnfoldingUnfolds (δ : Nat) : Unfolds Eq (flipδ δ) (natUnfolding δ) where
  keeps n g := fun ⟨a, ha⟩ =>
    match decEq a (n + 1) with
    | isTrue e => ⟨0, fun x => (natUnfoldingZero δ (n + 1) x).trans
        ((natUnfoldingFresh δ n a (e.symm ▸ Nat.lt_succ_self n) x).symm.trans (ha x))⟩
    | isFalse ne => ⟨a, fun x => by
        show (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = g x
        exact (iteNeg' ne).trans (ha x)⟩
  chases n := ⟨n + 1, fun x => by
    show (if n + 1 = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n (n + 1) x) =
      flipδ δ (natUnfolding δ n x x)
    exact itePos' rfl⟩

theorem natUnfoldingValues (δ : Nat) :
    ∀ n a x, natUnfolding δ n a x = 0 ∨ natUnfolding δ n a x = δ
  | 0, _, _ => .inl rfl
  | n + 1, a, x =>
    match decEq a (n + 1) with
    | isTrue e => by
      show (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = 0 ∨
        (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = δ
      rw [itePos' e]
      match natUnfoldingValues δ n x x with
      | .inl h0 =>
        rw [h0]
        match Nat.eq_zero_or_pos δ with
        | .inl hd0 =>
          unfold flipδ
          rw [hd0, iteNeg' (Nat.lt_irrefl 0)]
          exact .inl rfl
        | .inr hdPos =>
          unfold flipδ
          rw [itePos' hdPos, Nat.zero_add]
          exact .inr rfl
      | .inr hd =>
        rw [hd]
        unfold flipδ
        rw [iteNeg' (Nat.lt_irrefl δ), subEqZeroOfLe (Nat.le_refl δ)]
        exact .inl rfl
    | isFalse ne => by
      show (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = 0 ∨
        (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = δ
      rw [iteNeg' ne]
      exact natUnfoldingValues δ n a x

theorem natUnfoldingGapValues (δ n x : Nat) :
    gap (flipδ δ) (natUnfolding δ n) x = 0 ∨ gap (flipδ δ) (natUnfolding δ n) x = δ := by
  have h := natUnfoldingValues δ (n + 1) (n + 1) x
  change (if n + 1 = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n (n + 1) x) = 0 ∨
    (if n + 1 = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n (n + 1) x) = δ at h
  rw [itePos' rfl] at h
  exact h

/-- **Single-Stage Catalytic Diagonal Sharpness (`0` axioms).** -/
theorem singleStageSharpness (δ : Nat) :
    (∀ r, r < δ → ∀ (ψ : Nat → Nat → Nat),
      ¬ approx natQuasiDist ψ (gap (flipδ δ) ψ) r) ∧
    (∀ r, δ ≤ r → approx natQuasiDist (fun _ x => x) (gap (flipδ δ) (fun _ x => x)) r) :=
  ⟨fun r hlt ψ =>
     catalyticCompressionDiagonal (dpiScaleId natQuasiDist) ψ (r₁ := r) (r₂ := 0)
       (fun b hLe => flipδMoves (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_zero r).symm) hlt) b hLe)
       (fun _ => Nat.le_of_eq (distNatSelf _)),
   fun _ hle => ⟨0, fun x => Nat.le_trans (Nat.le_of_eq (flipδDist δ x)) hle⟩⟩

private theorem twoMulEqAdd (r : Nat) : 2 * r = r + r := by
  change (1 + 1) * r = r + r
  rw [Nat.succ_mul 1 r, Nat.one_mul]

/-- **Exact Packing Sharpness Characterization (`0` axioms):**
for all `δ, r : Nat` (even or odd), `2 * r < δ` iff no finite library `stock : List (Nat → Nat)`
`r`-covers every diagonal gap `gap (flipδ δ) (natUnfolding δ n)`. -/
theorem packingSharpnessIff (δ r : Nat) :
    (2 * r < δ) ↔
      ∀ stock : List (Nat → Nat),
        ¬ ∀ n, ∃ g, g ∈ stock ∧
          ∀ x, natQuasiDist.d (g x) (gap (flipδ δ) (natUnfolding δ n) x) ≤ r :=
  ⟨fun hlt stock =>
     metricPackingWall (dB := natQuasiDist)
       (fun x y => Nat.le_of_eq (distNatSymm x y))
       (natUnfoldingUnfolds δ)
       (fun x _ h => Nat.le_of_eq (h ▸ distNatSelf x))
       (r := r)
       (flipδMoves (Nat.lt_of_le_of_lt (Nat.le_of_eq (twoMulEqAdd r).symm) hlt))
       stock,
   fun hNo =>
     match Nat.lt_or_ge (2 * r) δ with
     | .inl hlt => hlt
     | .inr hge =>
       False.elim (hNo [fun _ => r] fun n => ⟨fun _ => r, .head [], fun x => by
         have h2r : δ ≤ r + r := Nat.le_trans hge (Nat.le_of_eq (twoMulEqAdd r))
         match natUnfoldingGapValues δ n x with
         | .inl h0 =>
           show distNat r (gap (flipδ δ) (natUnfolding δ n) x) ≤ r
           rw [h0]
           unfold distNat
           rw [subEqZeroOfLe (Nat.zero_le r), Nat.add_zero, Nat.sub_zero]
           exact Nat.le_refl r
         | .inr hd =>
           show distNat r (gap (flipδ δ) (natUnfolding δ n) x) ≤ r
           rw [hd]
           match Nat.lt_or_ge r δ with
           | .inl hlt =>
             unfold distNat
             rw [subEqZeroOfLe (Nat.le_of_lt hlt), Nat.zero_add]
             exact leOfAddLeAddLeft (k := r) ((addSubOfLe (Nat.le_of_lt hlt)).symm ▸ h2r)
           | .inr hge' =>
             unfold distNat
             rw [subEqZeroOfLe hge', Nat.add_zero]
             exact Nat.sub_le r δ⟩)⟩

/-- Input sequence of `n` consecutive `(0, r + 1)` drains. -/
def drainTraceInputs (r : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (0, r + 1) :: drainTraceInputs r n

theorem drainTraceInputsLength (r : Nat) : ∀ n, (drainTraceInputs r n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (drainTraceInputsLength r n)

theorem natBufferDrainTrace (r : Nat) :
    ∀ n, Trace (natBufferComponent.toProcess (fun _ u => u = (0, r + 1)))
      (n * (r + 1)) (drainTraceInputs r n) 0
  | 0 => (Nat.zero_mul (r + 1)).symm ▸ .nil 0
  | n + 1 =>
    have hStep : (natBufferComponent.toProcess (fun _ u => u = (0, r + 1))).step
        ((n + 1) * (r + 1)) (0, r + 1) (n * (r + 1)) :=
      ⟨rfl, (Nat.succ_mul n (r + 1)).symm.trans (Nat.add_zero _).symm⟩
    .cons hStep (natBufferDrainTrace r n)

/-- **Non-Vacuous `natBufferComponent` Drain Witness (`0` axioms).** -/
theorem natBufferDrainWitness (n r : Nat) :
    (drainTraceInputs r n).length = n ∧
    Trace (natBufferComponent.toProcess (fun _ u => u = (0, r + 1)))
      (n * (r + 1)) (drainTraceInputs r n) 0 ∧
    ((drainTraceInputs r n).length * (r + 1) + natBufferComponent.storage 0 ≤
      natBufferComponent.storage (n * (r + 1))) ∧
    (∀ k, ¬ (natQuasiDist.d ((k + 1) * (r + 1)) (k * (r + 1)) ≤ r)) :=
  ⟨drainTraceInputsLength r n,
   natBufferDrainTrace r n,
   dissipativeDrainTraceFuel natBufferComponent
     (fun _ _ hu => hu ▸ ((Nat.zero_add r).symm ▸ Nat.lt_succ_self r))
     (natBufferDrainTrace r n),
   fun k =>
     dissipativeDrainStepFar natBufferComponent (dpiScaleId natQuasiDist) (u := (0, r + 1))
       ((Nat.succ_mul k (r + 1)).symm.trans (Nat.add_zero _).symm)
       ((Nat.zero_add r).symm ▸ Nat.lt_succ_self r)⟩

end Dao.Core.Dissipation.CatalyticComposition
