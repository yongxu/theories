import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Dissipation.StorageEscape
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Unfolding
import Dao.Core.Meta
import Dao.Analysis.Dynamics.Envelopes
import Dao.Analysis.Geometry.BaseNorm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Willems dissipative open systems, cyclic networks, and small-gain

Proved inside this model:
- `WillemsDissipative` relational systems over `ℝ`, cyclic network interconnections, and quadratic
  small-gain stability bounds (via `Dynamics.Envelopes`).
- Converse equivalence between zero-supply dissipativity of the pair system and `IsScaleDPI`.

**Main theorem.** `dpiIsZeroSupplyDissipativity`: zero-supply pair dissipativity on a linear
base-norm space is equivalent to contraction under the base-norm distance (`IsScaleDPI`).

External assumptions & scope:
- Split from the former `Operational.lean` (§4).
- Domain-free Rank-1 substrate (`Dao.Analysis.Dynamics`).
-/

namespace Dao.Analysis.Dynamics.WillemsDissipative

open scoped BigOperators
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Dissipation.QuasiMetric
open Dao.Analysis.Geometry.BaseNorm

universe u v w

/-! ## 4. Willems Dissipative Open Systems, Cyclic Networks & Quadratic Small-Gain -/

/-- Discrete-time relational Willems dissipative system over `ℝ`. -/
structure WillemsDissipative (X : Type u) (U : Type v) (Y : Type w) where
  step : X → U → X → Prop
  out : X → U → Y
  storage : X → ℝ
  supplyRate : U → Y → ℝ
  dissipative : ∀ x u x', step x u x' → storage x' - storage x ≤ supplyRate u (out x u)

/-- Construct a `WillemsDissipative` system from a deterministic transition map `next`. -/
def WillemsDissipative.ofDet {X : Type u} {U : Type v} {Y : Type w}
    (next : X → U → X) (out : X → U → Y)
    (storage : X → ℝ) (supplyRate : U → Y → ℝ)
    (hDiss : ∀ x u, storage (next x u) - storage x ≤ supplyRate u (out x u)) :
    WillemsDissipative X U Y where
  step := fun x u x' => x' = next x u
  out := out
  storage := storage
  supplyRate := supplyRate
  dissipative := fun x u x' hstep => by
    subst hstep
    exact hDiss x u

/-- Process induced by restricting a `WillemsDissipative` component to allowed state-input pairs. -/
def WillemsDissipative.toProcess {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) (allowed : X → U → Prop) : Process X U :=
  ⟨fun x u x' => allowed x u ∧ C.step x u x'⟩

/-- Embed a `WillemsDissipative` system into `Dao.Core.Dissipation.OrderedScale.DiscreteDissipative`
over `realOrderedScale` with `inRate = supplyRate` and `outRate = 0`. -/
noncomputable def WillemsDissipative.toKernel {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) :
    DiscreteDissipative ℝ realOrderedScale X U Y where
  step := C.step
  out := C.out
  storage := C.storage
  inRate := C.supplyRate
  outRate := fun _ _ => 0
  dissipative := fun x u x' h => by
    have hd := C.dissipative x u x' h
    show C.storage x' + 0 ≤ C.storage x + C.supplyRate u (C.out x u)
    linarith

theorem WillemsDissipative.storageStepLeOfNonposSupply {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop}
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    {x x' : X} {u : U} (hstep : (C.toProcess allowed).step x u x') :
    C.storage x' ≤ C.storage x :=
  C.toKernel.storageStepLe (Allowed := allowed) realOrderedScaleRightCancellative hSupply hstep

theorem WillemsDissipative.storageSublevelInvariant {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop} (R : ℝ)
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0) :
    Invariant (C.toProcess allowed) (fun x => C.storage x ≤ R) :=
  closedIffProcessInvariant.mp
    (neutralPairInvariant C.toKernel (Allowed := allowed) R realOrderedScaleRightCancellative hSupply)

theorem WillemsDissipative.storageTraceLeOfNonposSupply {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop}
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0) :
    ∀ {x x' : X} {us : List U},
      Trace (C.toProcess allowed) x us x' → C.storage x' ≤ C.storage x :=
  fun h => C.toKernel.storageTraceLe (Allowed := allowed) realOrderedScaleRightCancellative hSupply h

theorem WillemsDissipative.sublevelToViabilityCert {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop} (R : ℝ) {guard : X → Prop}
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    (hGuard : ∀ x, C.storage x ≤ R → guard x) :
    ViabilityCert (C.toProcess allowed) guard (fun x => C.storage x ≤ R) :=
  ⟨hGuard, C.storageSublevelInvariant R hSupply⟩

theorem WillemsDissipative.sublevelCertifiesKernel {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop} (R : ℝ) {guard : X → Prop}
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    (hGuard : ∀ x, C.storage x ≤ R → guard x)
    {x : X} (hx : C.storage x ≤ R) :
    ViabilityKernel (C.toProcess allowed) guard x :=
  (C.sublevelToViabilityCert R hSupply hGuard).kernel hx

theorem WillemsDissipative.runDissipationTelescope {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop}
    (r : Run (C.toProcess allowed)) :
    ∀ n : Nat,
      C.storage (r.state n) - C.storage (r.state 0) ≤
        ∑ k ∈ Finset.range n, C.supplyRate (r.act k) (C.out (r.state k) (r.act k))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have ih := C.runDissipationTelescope r n
    have hstep := C.dissipative (r.state n) (r.act n) (r.state (n + 1)) (r.step n).2
    linarith

theorem WillemsDissipative.storageExpDecayRun {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop} {γ : ℝ}
    (hγ1 : γ ≤ 1)
    (hDecay : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ -γ * C.storage x)
    (r : Run (C.toProcess allowed)) :
    ∀ n : Nat, C.storage (r.state n) ≤ (1 - γ) ^ n * C.storage (r.state 0) := by
  intro n
  apply Dao.Analysis.Dynamics.Envelopes.geometricEnvelopeRun (fun _ => C.toProcess allowed)
    (fun _ => C.storage) (sub_nonneg.mpr hγ1) _ r.state r.act r.step n
  intro _ x u x' step
  have hdiss := C.dissipative x u x' step.2
  have hsupply := hDecay x u step.1
  change C.storage x' ≤ (1 - γ) * C.storage x
  linarith

/-- Finite cyclic interconnection of `WillemsDissipative` components with neutral weighted supply. -/
structure CyclicNetwork (ι : Type q) [Fintype ι] where
  X : ι → Type u
  U : ι → Type v
  Y : ι → Type w
  comp : ∀ i, WillemsDissipative (X i) (U i) (Y i)
  allowed : (∀ i, X i) → (∀ i, U i) → Prop
  weight : ι → ℝ
  weightNonneg : ∀ i, 0 ≤ weight i
  neutralSupply : ∀ x u, allowed x u →
    ∑ i : ι, weight i * (comp i).supplyRate (u i) ((comp i).out (x i) (u i)) ≤ 0

/-- Weighted aggregate storage function of a `CyclicNetwork`. -/
noncomputable def CyclicNetwork.totalStorage {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (x : ∀ i, N.X i) : ℝ :=
  ∑ i : ι, N.weight i * (N.comp i).storage (x i)

/-- Embed a `CyclicNetwork` as a `Dao.Core.Dissipation.OrderedScale.Network` over `realOrderedScale`. -/
noncomputable def CyclicNetwork.toKernel {ι : Type q} [Fintype ι] (N : CyclicNetwork ι) :
    Network ℝ realOrderedScale ι (∀ i, N.X i) (∀ i, N.U i) :=
  Network.ofFamily Finset.univ.toList
    (fun i => (N.comp i).toKernel) (fun i => realWeight (N.weight i) (N.weightNonneg i))

/-- Coupled transition process of a `CyclicNetwork`. -/
def CyclicNetwork.networkProcess {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) : Process (∀ i, N.X i) (∀ i, N.U i) :=
  ⟨fun x u x' => N.allowed x u ∧ ∀ i, (N.comp i).step (x i) (u i) (x' i)⟩

theorem CyclicNetwork.totalStorageStepDissipative {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) {x x' : ∀ i, N.X i} {u : ∀ i, N.U i}
    (hComp : ∀ i, (N.comp i).step (x i) (u i) (x' i)) :
    N.totalStorage x' - N.totalStorage x ≤
      ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) ((N.comp i).out (x i) (u i)) := by
  have h := N.toKernel.pooledLe realOrderedScaleInterchange (x := x) (x' := x') (u := u) hComp
  have h' : (∑ i : ι, N.weight i * (N.comp i).storage (x' i)) + (∑ i : ι, N.weight i * (0 : ℝ)) ≤
      (∑ i : ι, N.weight i * (N.comp i).storage (x i)) +
        ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) ((N.comp i).out (x i) (u i)) := by
    rw [← realOrderedScaleSumUniv, ← realOrderedScaleSumUniv,
      ← realOrderedScaleSumUniv, ← realOrderedScaleSumUniv]
    exact h
  have hz : (∑ i : ι, N.weight i * (0 : ℝ)) = 0 := by simp
  unfold CyclicNetwork.totalStorage
  linarith

/-- Compositional closure: a `CyclicNetwork` induces a `WillemsDissipative` system. -/
noncomputable def CyclicNetwork.toWillemsDissipative {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) :
    WillemsDissipative (∀ i, N.X i) (∀ i, N.U i) (∀ i, N.Y i) where
  step := fun x u x' => N.allowed x u ∧ ∀ i, (N.comp i).step (x i) (u i) (x' i)
  out := fun x u i => (N.comp i).out (x i) (u i)
  storage := N.totalStorage
  supplyRate := fun u y => ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) (y i)
  dissipative := fun _ _ _ hstep => N.totalStorageStepDissipative hstep.2

theorem CyclicNetwork.totalStorageStepLe {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) {x x' : ∀ i, N.X i} {u : ∀ i, N.U i}
    (hstep : N.networkProcess.step x u x') :
    N.totalStorage x' ≤ N.totalStorage x :=
  N.toWillemsDissipative.storageStepLeOfNonposSupply (allowed := N.allowed) N.neutralSupply
    ⟨hstep.1, hstep⟩

theorem CyclicNetwork.sublevelInvariant {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) :
    Invariant N.networkProcess (fun x => N.totalStorage x ≤ R) :=
  fun _ _ _ hstep hx => le_trans (N.totalStorageStepLe hstep) hx

theorem CyclicNetwork.sublevelToViabilityCert {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x) :
    ViabilityCert N.networkProcess guard (fun x => N.totalStorage x ≤ R) :=
  ⟨hGuard, N.sublevelInvariant R⟩

theorem CyclicNetwork.sublevelCertifiesKernel {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x)
    {x : ∀ i, N.X i} (hx : N.totalStorage x ≤ R) :
    ViabilityKernel N.networkProcess guard x :=
  (N.sublevelToViabilityCert R hGuard).kernel hx

theorem CyclicNetwork.totalStorageTraceLe {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) :
    ∀ {x x' : ∀ i, N.X i} {us : List (∀ i, N.U i)},
      Trace N.networkProcess x us x' → N.totalStorage x' ≤ N.totalStorage x
  | _, _, [], .nil _ => le_rfl
  | _, _, _ :: _, .cons hstep rest =>
    le_trans (N.totalStorageTraceLe rest) (N.totalStorageStepLe hstep)

theorem CyclicNetwork.runTotalStorageLe {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (r : Run N.networkProcess) :
    ∀ n : Nat, N.totalStorage (r.state n) ≤ N.totalStorage (r.state 0)
  | 0 => le_rfl
  | n + 1 => le_trans (N.totalStorageStepLe (r.step n)) (N.runTotalStorageLe r n)

theorem CyclicNetwork.runStaysViable {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x)
    (r : Run N.networkProcess) (hStart : N.totalStorage (r.state 0) ≤ R) :
    ∀ n : Nat, guard (r.state n) :=
  (N.sublevelCertifiesKernel R hGuard hStart).run r

/-- Division-free strictly positive small-gain Lyapunov weight `(1 + γ₁^2) / (1 + γ₂^2)`. -/
noncomputable def smallGainWeight (γ₁ γ₂ : ℝ) : ℝ :=
  (1 + γ₁ ^ 2) / (1 + γ₂ ^ 2)

theorem smallGainWeightPos (γ₁ γ₂ : ℝ) : 0 < smallGainWeight γ₁ γ₂ := by
  unfold smallGainWeight
  positivity

theorem smallGainWeightNonneg (γ₁ γ₂ : ℝ) : 0 ≤ smallGainWeight γ₁ γ₂ :=
  le_of_lt (smallGainWeightPos γ₁ γ₂)

theorem quadraticSmallGainSupplyEq (γ₁ γ₂ y₁ y₂ : ℝ) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) =
    -((1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2)) * (y₁ ^ 2 + y₂ ^ 2) := by
  unfold smallGainWeight
  have hden : (1 + γ₂ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem quadraticSmallGainSupplyLeZero {γ₁ γ₂ y₁ y₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) ≤ 0 := by
  rw [quadraticSmallGainSupplyEq]
  have hProdNonneg : 0 ≤ γ₁ * γ₂ := mul_nonneg hγ₁ hγ₂
  have hSq : (γ₁ * γ₂) ^ 2 ≤ 1 := by nlinarith
  have hMargin : 0 ≤ 1 - (γ₁ * γ₂) ^ 2 := sub_nonneg.mpr hSq
  have hDen : 0 < 1 + γ₂ ^ 2 := by positivity
  have hNorm : 0 ≤ y₁ ^ 2 + y₂ ^ 2 := by positivity
  have hCoeff : 0 ≤ (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2) := div_nonneg hMargin (le_of_lt hDen)
  nlinarith

theorem quadraticSmallGainSupplyLtZero {γ₁ γ₂ y₁ y₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ < 1)
    (hNe : (y₁, y₂) ≠ (0, 0)) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) < 0 := by
  rw [quadraticSmallGainSupplyEq]
  have hProdNonneg : 0 ≤ γ₁ * γ₂ := mul_nonneg hγ₁ hγ₂
  have hSq : (γ₁ * γ₂) ^ 2 < 1 := by nlinarith
  have hMargin : 0 < 1 - (γ₁ * γ₂) ^ 2 := sub_pos.mpr hSq
  have hDen : 0 < 1 + γ₂ ^ 2 := by positivity
  have hNorm : 0 < y₁ ^ 2 + y₂ ^ 2 := by
    by_cases h1 : y₁ = 0
    · have h2 : y₂ ≠ 0 := fun h2 => hNe (Prod.ext h1 h2)
      have h2pos : 0 < y₂ ^ 2 := sq_pos_of_ne_zero h2
      nlinarith
    · have h1pos : 0 < y₁ ^ 2 := sq_pos_of_ne_zero h1
      have h2nonneg : 0 ≤ y₂ ^ 2 := sq_nonneg y₂
      linarith
  have hCoeff : 0 < (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2) := div_pos hMargin hDen
  nlinarith

/-- Cross-feedback wiring predicate `u₁ = C₂.out x₂ u₂ ∧ u₂ = C₁.out x₁ u₁`. -/
def crossFeedbackAllowed {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (x : X₁ × X₂) (u : ℝ × ℝ) : Prop :=
  u.1 = C₂.out x.2 u.2 ∧ u.2 = C₁.out x.1 u.1

/-- Closed-loop transition process for two components in cyclic cross-feedback. -/
def crossFeedbackProcess {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ) :
    Process (X₁ × X₂) (ℝ × ℝ) :=
  ⟨fun x u x' =>
    crossFeedbackAllowed C₁ C₂ x u ∧
    C₁.step x.1 u.1 x'.1 ∧ C₂.step x.2 u.2 x'.2⟩

/-- Weighted small-gain storage `V₁(x₁) + smallGainWeight γ₁ γ₂ * V₂(x₂)`. -/
noncomputable abbrev smallGainStorage {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ) (x : X₁ × X₂) : ℝ :=
  C₁.storage x.1 + smallGainWeight γ₁ γ₂ * C₂.storage x.2

def pairToBool {X₁ X₂ : Type u} (x : X₁ × X₂) (b : Bool) : Bool.casesOn b X₁ X₂ :=
  Bool.casesOn b x.1 x.2

def pairToBoolFun {A : Type v} (u : A × A) (b : Bool) : A :=
  Bool.casesOn b u.1 u.2

/-- 2-component quadratic small-gain feedback loop as a `CyclicNetwork Bool`. -/
noncomputable def smallGainNetwork {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2) :
    CyclicNetwork Bool where
  X := fun b => Bool.casesOn b X₁ X₂
  U := fun _ => ℝ
  Y := fun _ => ℝ
  comp := fun b => Bool.casesOn b C₁ C₂
  allowed := fun x u =>
    u false = C₂.out (x true) (u true) ∧ u true = C₁.out (x false) (u false)
  weight := fun b => if b then smallGainWeight γ₁ γ₂ else 1
  weightNonneg := fun b => by
    cases b
    · exact zero_le_one
    · exact smallGainWeightNonneg γ₁ γ₂
  neutralSupply := fun x u hAllow => by
    rw [Fintype.sum_bool, add_comm]
    change 1 * C₁.supplyRate (u false) (C₁.out (x false) (u false)) +
        smallGainWeight γ₁ γ₂ * C₂.supplyRate (u true) (C₂.out (x true) (u true)) ≤ 0
    set y₁ := C₁.out (x false) (u false)
    set y₂ := C₂.out (x true) (u true)
    have h1 : C₁.supplyRate (u false) y₁ ≤ γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2 := by
      calc C₁.supplyRate (u false) y₁
          ≤ γ₁ ^ 2 * (u false) ^ 2 - y₁ ^ 2 := hSup₁ (u false) y₁
        _ = γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2 := by rw [hAllow.1]
    have h2 : C₂.supplyRate (u true) y₂ ≤ γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2 := by
      calc C₂.supplyRate (u true) y₂
          ≤ γ₂ ^ 2 * (u true) ^ 2 - y₂ ^ 2 := hSup₂ (u true) y₂
        _ = γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2 := by rw [hAllow.2]
    have hw := smallGainWeightNonneg γ₁ γ₂
    have hmul2 := mul_le_mul_of_nonneg_left h2 hw
    have hcancel := quadraticSmallGainSupplyLeZero (y₁ := y₁) (y₂ := y₂) hγ₁ hγ₂ hProd
    linarith

theorem smallGainNetworkTotalStorageEq {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    (z : ∀ b : Bool, (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).X b) :
    (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).totalStorage z =
      smallGainStorage C₁ C₂ γ₁ γ₂ (z false, z true) := by
  unfold CyclicNetwork.totalStorage
  rw [Fintype.sum_bool, add_comm]
  change 1 * C₁.storage (z false) + smallGainWeight γ₁ γ₂ * C₂.storage (z true) =
    C₁.storage (z false) + smallGainWeight γ₁ γ₂ * C₂.storage (z true)
  ring

theorem crossFeedbackReachToSmallGainNetwork {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {x x' : X₁ × X₂} (hReach : Reach (crossFeedbackProcess C₁ C₂) x x') :
    Reach (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).networkProcess
      (pairToBool x) (pairToBool x') := by
  rcases hReach with ⟨us, htr⟩
  induction htr with
  | nil s => exact Reach.refl _ (pairToBool s)
  | @cons _ _ _ u _ hstep _ ih =>
    refine Reach.trans (Reach.ofStep (a := pairToBoolFun u) ?_) ih
    exact ⟨hstep.1, fun b => by cases b; exact hstep.2.1; exact hstep.2.2⟩

theorem quadraticSmallGainStepLe {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {x x' : X₁ × X₂} {u : ℝ × ℝ}
    (hstep : (crossFeedbackProcess C₁ C₂).step x u x') :
    smallGainStorage C₁ C₂ γ₁ γ₂ x' ≤ smallGainStorage C₁ C₂ γ₁ γ₂ x := by
  have h1 := smallGainNetworkTotalStorageEq C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ (pairToBool x')
  have h2 := smallGainNetworkTotalStorageEq C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ (pairToBool x)
  have hle := (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).totalStorageStepLe
    (x := pairToBool x) (x' := pairToBool x') (u := pairToBoolFun u)
    ⟨hstep.1, fun b => by cases b; exact hstep.2.1; exact hstep.2.2⟩
  exact h1 ▸ h2 ▸ hle

/-- **2-Component Quadratic Small-Gain Theorem:**
under `0 ≤ γ₁`, `0 ≤ γ₂`, and `γ₁ * γ₂ ≤ 1`, any sublevel of `smallGainStorage` is an
invariant of `crossFeedbackProcess C₁ C₂`, induces a `ViabilityCert`, and certifies both
`ViabilityKernel` and `Gfp` viability. -/
theorem quadraticSmallGain {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ R : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {guard : X₁ × X₂ → Prop}
    (hGuard : ∀ x, smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R → guard x)
    {x : X₁ × X₂} (hx : smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R) :
    Invariant (crossFeedbackProcess C₁ C₂) (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R) ∧
    ViabilityCert (crossFeedbackProcess C₁ C₂) guard (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R) ∧
    ViabilityKernel (crossFeedbackProcess C₁ C₂) guard x ∧
    Gfp (guardBoxOp (stepRel (crossFeedbackProcess C₁ C₂)) guard) x := by
  have hInv : Invariant (crossFeedbackProcess C₁ C₂)
      (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R) :=
    fun _ _ _ hstep hz =>
      le_trans (quadraticSmallGainStepLe C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ hstep) hz
  have hCert : ViabilityCert (crossFeedbackProcess C₁ C₂) guard
      (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R) :=
    ⟨hGuard, hInv⟩
  have hKern : ViabilityKernel (crossFeedbackProcess C₁ C₂) guard x :=
    hCert.kernel hx
  exact ⟨hInv, hCert, hKern, kernelIffGfp.mp hKern⟩

/-- Parametric dissipative linear component with exact `L²`-gain `γ`. -/
noncomputable def gainComp (γ : ℝ) : WillemsDissipative ℝ ℝ ℝ :=
  WillemsDissipative.ofDet
    (fun _ u => γ * u)
    (fun x _ => x)
    (fun x => x ^ 2)
    (fun u y => γ ^ 2 * u ^ 2 - y ^ 2)
    (fun x u => by ring_nf; exact le_rfl)

noncomputable def gainLoopStep (γ₁ γ₂ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (γ₁ * x.2, γ₂ * x.1)

noncomputable def gainLoopState (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) (n : Nat) : ℝ × ℝ :=
  iterMap (gainLoopStep γ₁ γ₂) n x₀

noncomputable def gainLoopRun (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) :
    Run (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) where
  state := gainLoopState γ₁ γ₂ x₀
  act := fun n => ((gainLoopState γ₁ γ₂ x₀ n).2, (gainLoopState γ₁ γ₂ x₀ n).1)
  step := fun n =>
    ⟨⟨rfl, rfl⟩,
     by
       change (iterMap (gainLoopStep γ₁ γ₂) (n + 1) x₀).1 =
         γ₁ * (iterMap (gainLoopStep γ₁ γ₂) n x₀).2
       rw [iterMapSuccApply]
       rfl,
     by
       change (iterMap (gainLoopStep γ₁ γ₂) (n + 1) x₀).2 =
         γ₂ * (iterMap (gainLoopStep γ₁ γ₂) n x₀).1
       rw [iterMapSuccApply]
       rfl⟩

theorem gainLoopStateTwoMul (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) :
    ∀ k : Nat, gainLoopState γ₁ γ₂ x₀ (2 * k) = ((γ₁ * γ₂) ^ k * x₀.1, (γ₁ * γ₂) ^ k * x₀.2)
  | 0 => by simp [gainLoopState, iterMap]
  | k + 1 => by
    have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hidx, gainLoopState, iterMapSuccApply, iterMapSuccApply]
    change gainLoopStep γ₁ γ₂ (gainLoopStep γ₁ γ₂ (gainLoopState γ₁ γ₂ x₀ (2 * k))) = _
    rw [gainLoopStateTwoMul γ₁ γ₂ x₀ k]
    simp only [gainLoopStep, pow_succ]
    ext <;> ring

theorem oneAddMulLePowReal {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : Nat, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := oneAddMulLePowReal hδ k
    have hmul : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (k : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)
    push_cast
    rw [pow_succ]
    linarith

/-- Sharpness of `quadraticSmallGain`: whenever `1 < γ₁ * γ₂` (`γ₁, γ₂ > 0`), any nonzero
initial state `x₀` escapes every finite positive-weighted storage sublevel `R`. -/
theorem smallGainGtOneEscapes
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hProd : 1 < γ₁ * γ₂)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (R : ℝ) :
    (∃ k : Nat,
      Reach (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) x₀
        ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)) ∧
      R < w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).1 +
          w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).2) ∧
    ¬ ViabilityKernel (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂))
        (fun x => w₁ * (gainComp γ₁).storage x.1 + w₂ * (gainComp γ₂).storage x.2 ≤ R) x₀ := by
  have hE₀ : 0 < w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2 := by
    by_cases h1 : x₀.1 = 0
    · have h2 : x₀.2 ≠ 0 := fun h2 => hx₀ (Prod.ext h1 h2)
      have h2pos : 0 < x₀.2 ^ 2 := sq_pos_of_ne_zero h2
      have h1nonneg : 0 ≤ w₁ * x₀.1 ^ 2 := mul_nonneg (le_of_lt hw₁) (sq_nonneg x₀.1)
      nlinarith
    · have h1pos : 0 < x₀.1 ^ 2 := sq_pos_of_ne_zero h1
      have h2nonneg : 0 ≤ w₂ * x₀.2 ^ 2 := mul_nonneg (le_of_lt hw₂) (sq_nonneg x₀.2)
      nlinarith
  have hSq : 1 < (γ₁ * γ₂) ^ 2 := calc
    (1 : ℝ) < γ₁ * γ₂ := hProd
    _ = 1 * (γ₁ * γ₂) := (one_mul _).symm
    _ < (γ₁ * γ₂) * (γ₁ * γ₂) := mul_lt_mul_of_pos_right hProd (mul_pos hγ₁ hγ₂)
    _ = (γ₁ * γ₂) ^ 2 := (sq _).symm
  let energy (x : ℝ × ℝ) := w₁ * x.1 ^ 2 + w₂ * x.2 ^ 2
  let state (i : ℕ) := (gainLoopRun γ₁ γ₂ x₀).state (2 * i)
  let factor := (γ₁ * γ₂) ^ 2
  obtain ⟨δ, hδ, gain, n, crosses⟩ :=
    Dao.Analysis.Dynamics.Envelopes.geometricUniformIncrement hE₀ hSq R
  have hTwo (i : ℕ) : energy (state (i + 1)) = factor * energy (state i) := by
    change energy (iterMap _ (2 * (i + 1)) x₀) = factor * energy (iterMap _ (2 * i) x₀)
    rw [Nat.mul_succ, iterMapSuccApply, iterMapSuccApply]
    dsimp only [gainLoopStep, energy, factor]
    ring
  obtain ⟨⟨i, path, out⟩, escape⟩ := Dao.Core.Dissipation.StorageEscape.uniformIncrementEscape
    (P := crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) realOrderedScale
    (fun x => energy x ≤ R) energy state δ R hδ.le
    (fun i => by simpa only [state, Nat.mul_succ] using (gainLoopRun γ₁ γ₂ x₀).reach (2 * i) 2)
    (fun i _ h => (gain _ h).trans_eq (hTwo i).symm)
    (fun _ h => h) ⟨n, not_le.mpr crosses⟩
  exact ⟨⟨i, path, lt_of_not_ge out⟩, escape⟩

/-! ### DPI as Zero-Supply Dissipativity -/

def pairStep {S : Type u} {U : Type v} (f : U → S → S) (p : S × S) (u : U) : S × S :=
  (f u p.1, f u p.2)

def allInputs {X : Type u} {U : Type v} : X → U → Prop :=
  fun _ _ => True

/-- The pair Willems system of a family of `IsScaleDPI` self-maps with zero supply rate. -/
noncomputable def pairSystem {S : Type u} {U : Type v} (dS : QuasiDist realOrderedScale S)
    (f : U → S → S) (hf : ∀ u, IsScaleDPI dS dS (f u)) :
    WillemsDissipative (S × S) U Unit :=
  WillemsDissipative.ofDet (pairStep f) (fun _ _ => ()) (fun p => dS.d p.1 p.2) (fun _ _ => 0)
    (fun p u => sub_nonpos.mpr (hf u p.1 p.2))

/-- Pair system induced by a family of `PositiveUnitMap` endomorphisms on `BaseNormSpace V`. -/
noncomputable def mapPairSystem {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {U : Type v} (Φ : U → PositiveUnitMap B B) :
    WillemsDissipative (V × V) U Unit :=
  pairSystem B.toQuasiDist (fun u => (Φ u).map) (fun u => baseDistVecDpi (Φ u))

/-- **Data-Processing Inequality as Zero-Supply Dissipativity (P2 construction):**
every family of positive unit endomorphisms forms a zero-supply `WillemsDissipative` pair system
whose `ε`-distance sublevels are closed under `neutralPairInvariant`. -/
@[pillar P2 construction, refines Dao.Core.Dissipation.OrderedScale.neutralPairInvariant]
theorem dpiIsZeroSupplyDissipativity {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {U : Type v} (Φ : U → PositiveUnitMap B B) :
    ∃ C : WillemsDissipative (V × V) U Unit,
      (∀ p u p', C.step p u p' ↔ p' = ((Φ u).map p.1, (Φ u).map p.2)) ∧
      (∀ p, C.storage p = B.baseDist p.1 p.2) ∧
      (∀ u y, C.supplyRate u y = 0) ∧
      (∀ ε : ℝ, Closed (stepRel (C.toProcess allInputs)) (fun q => B.baseDist q.1 q.2 ≤ ε)) :=
  ⟨mapPairSystem Φ,
   fun _ _ _ => Iff.rfl,
   fun _ => rfl,
   fun _ _ => rfl,
   fun ε => neutralPairInvariant (mapPairSystem Φ).toKernel (Allowed := allInputs) ε
     realOrderedScaleRightCancellative (fun _ _ _ => le_rfl)⟩

/-- Converse equivalence: zero-supply dissipativity of the pair system is exact `IsScaleDPI`. -/
theorem pairDissipativeIffNonExpansive {S : Type u} {U : Type v}
    (dS : QuasiDist realOrderedScale S) (f : U → S → S) :
    (∃ C : WillemsDissipative (S × S) U Unit,
      (∀ p u p', C.step p u p' ↔ p' = pairStep f p u) ∧
      (∀ p, C.storage p = dS.d p.1 p.2) ∧
      (∀ u y, C.supplyRate u y = 0)) ↔
    ∀ u, IsScaleDPI dS dS (f u) := by
  constructor
  · rintro ⟨C, hstep, hstor, hsup⟩ u x y
    have h := C.dissipative (x, y) u (pairStep f (x, y) u) ((hstep _ _ _).mpr rfl)
    rw [hstor, hstor, hsup] at h
    exact sub_nonpos.mp h
  · intro hf
    exact ⟨pairSystem dS f hf, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩


end Dao.Analysis.Dynamics.WillemsDissipative
