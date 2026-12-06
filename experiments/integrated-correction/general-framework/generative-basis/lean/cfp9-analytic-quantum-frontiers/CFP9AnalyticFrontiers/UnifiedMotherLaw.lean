import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import ScaleRenormalization
import OverlapGapGluing
import InevitableLaws
import QuantumFrontierFoundations.AlgebraicQFTAndModularFlow
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import CausalSpaceProjection
import QuantumDeepFoundations.SpatialCollapseAndMicrocausality
import ConstructiveSynthesis.WaldChernoffDetection
import CFP9AnalyticFrontiers.PowersTypeIIIFactors
import CFP9AnalyticFrontiers.LatticeYMAreaLawAnd2DYM
import CFP9AnalyticFrontiers.NonPerturbative2DJTAndPageCurve
import Mathlib.Tactic

/-!
# Unified Mother Law Across Renormalization, Gauge Gluing & Gravitational Dressing (`CFP9AnalyticFrontiers.UnifiedMotherLaw`)

Pillar `M4` of `CFP9AnalyticFrontiers` (`CFP9b`, analytic Mathlib lane, strictly decoupled from
`CFP9DiscreteGaugeGravity` and `UniversalKernel`).

Proves that three seemingly distinct mechanisms across quantum foundations and gauge/gravity
frontiers—together with `M1` (`PowersTypeIIIFactors`), `M2` (`LatticeYMAreaLawAnd2DYM`), and `M3`
(`NonPerturbative2DJTAndPageCurve`)—share **one common mathematical mother structure**
(`MotherSystem` and `MotherLawProperties`):

1. **Fiber-Gluing & Quotient Exactness (`FiberRel`, `FiberSplit`, `Closed`):**
   A summary-level certificate `C : Summary → Prop` recovers a state-level predicate `P`
   pointwise (`∀ s, C (proj s) ↔ P s`) **if and only if** `P` is `Closed` under the projection
   fiber equivalence `FiberRel proj` (`mother_fiber_exactness_iff`), equivalently admitting no
   `FiberSplit`; any `FiberSplit` refutes every fiber-closed certificate
   (`mother_fiber_split_refutes_global_cert`).
2. **Bidirectional Step Compatibility (`forward_sound` & `backward_lift`):**
   Every `MotherSystem` induces a stride-`1` `ScaleRenormalization.RenormalizationCore.RGMorphism`
   obeying `ExactLifting` (`toRGMorphism`, `toExactLifting`), transporting eternal `Gfp` viability
   (`mother_bidirectional_preserves_gfp`) and `OpenFuture` (`AG EF`,
   `mother_bidirectional_preserves_open_future`) identically between micro and macro layers.
3. **Scale / Relational Anchor Independence (`deltaInvariant`, `ParamIndep`):**
   Relative observables `deltaInvariant` remain strictly invariant across all anchor choices
   (`anchor_invariant`), while the descriptive anchor law obeys `Becoming.Kernel.Modal.ParamIndep`
   and therefore never entails a privileged zero-point normalization (`mother_anchor_non_entails_target`).

Concrete domain witnesses instantiate `MotherSystem` directly:
- **Renormalization Coarse-Graining + Scale Anchor (`rgMotherSystem`, `rgCanonicalMotherSystem`):**
  Unites `ScaleRenormalization.RenormalizationCore` (`ExactLifting`) with `BilateralTower`
  (`OriginAligned` vs. `shiftBilateralTower`) and `UnifiedScaleRenormalizationLaw`.
- **Gauge Fiber Gluing & Gribov Obstruction (`gaugeOrbitMotherSystem`, `gribovCopyMotherSystem`,
  `latticeGribovMotherSystem`):**
  Unites `OverlapGapGluing.LocalContextNet` / `parityContextNet` gluing vs. parity contradiction,
  `ThreeLayerUnification`, and `M2` `z2OrbitSummary` / `localBaseLinkIsOne` Gribov `FiberSplit`.
- **Gravitational Relational Dressing & Crossed-Product Backreaction (`gravityDressingMotherSystem`,
  `gravityCanonicalMotherSystem`, `jtRenormMotherSystem`):**
  Unites `QuantumFrontierFoundations.ObserverClockAlgebra` modular dressing
  (`modularDressingUnitary`), `CausalFlowPhysics.vonNeumannEnt_unitary_invariant`,
  `CrossedProductDynamicsLaw` (`ParamIndep` zero-point shift `c : ℝ`), `M3` `JTRenormTransitionLaw`
  & `jtRenorm_deltaS_invariant`, and `InevitableLaws.horizon_crossing_positive_entropy_production`.
- **Powers `R_λ` Cylinder Prefix Projection (`powersCylinderMotherSystem`):**
  Unites `M1` `PowersTypeIIILaw` and finite-cylinder projection `N` with `FiberSplit` obstruction
  (`powers_cylinder_mother_fiber_split`).

Alongside the unified mother law sit the two proved non-entailment boundaries:
- **Boundary 1 — Model–World Boundary (`验 ⊭`, `unified_mother_finite_prefix_wall`,
  `unified_mother_empirical_boundary`):** Finite-prefix agreement refutes sound-and-complete
  certificates; joins `CFP8` finite-`N` Wald–Chernoff CSL undetectability, `ScaleRenormalization`
  continuous finite-horizon power-law cutoff, and `OverlapGapGluing` late-shattering monitor walls.
- **Boundary 2 — Is–Ought Boundary (`独 ⊭`, `unified_mother_evaluative_non_entails`,
  `unified_mother_cannot_entail_target`):** Via `OperationalSpace.metaethical_firewall_universal`
  and `Becoming.Kernel.Modal.ParamIndep`, `UnifiedMotherLaw` never entails `Becoming.Unrestricted`
  or any evaluative target falsified at a counter-parameter.

## Explicit Scope & Limitations (`Not proved`)
- This module does **not** prove existence or mass gap of 4D continuum interacting Yang–Mills
  (`a → 0`), does **not** prove full 4D non-perturbative curved-spacetime quantum gravity, does
  **not** construct general unbounded Tomita–Takesaki theory beyond the Powers cylinder core, and
  does **not** certify `Γ = 0`, `δ = 0`, or eternal physical invariance from finite logs.
- Zero `UniversalKernel` imports and zero `CFP9DiscreteGaugeGravity` imports.
-/

namespace CFP9AnalyticFrontiers

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open ScaleRenormalization
open ScaleRenormalization.RenormalizationCore
open ScaleRenormalization.BilateralTower
open ScaleRenormalization.ContinuousTimeScaling
open OverlapGapGluing
open InevitableLaws
open QuantumFrontierFoundations
open QuantumOperatorLayer
open QuantumMultiBody
open CausalFlowPhysics
open QuantumDeepFoundations
open ConstructiveSynthesis.WaldChernoff

/-! ## Section 1: Abstract `MotherSystem` & Universal Mother-Law Theorems -/

set_option genSizeOfSpec false in
/-- Common mother structure unifying renormalization coarse-graining + scale anchor,
gauge fiber gluing / copy projection, and gravitational modular dressing + relational anchor. -/
structure MotherSystem where
  State : Type
  Summary : Type
  Anchor : Type
  proj : State → Summary
  microStep : State → State → Prop
  macroStep : Summary → Summary → Prop
  live : State → Prop
  forward_sound : ∀ s t, microStep s t → macroStep (proj s) (proj t)
  backward_lift : ∀ s q', macroStep (proj s) q' → ∃ t, microStep s t ∧ proj t = q'
  deltaInvariant : State → State → Anchor → ℝ
  anchor_invariant : ∀ s₁ s₂ a₁ a₂, deltaInvariant s₁ s₂ a₁ = deltaInvariant s₁ s₂ a₂
  anchorLaw : State → Anchor → Prop
  anchor_law_indep : ParamIndep anchorLaw

/-- Canonical stride-`1` renormalization morphism induced by any `MotherSystem`. -/
def MotherSystem.toRGMorphism (M : MotherSystem) :
    RGMorphism ⟨M.microStep⟩ ⟨M.macroStep⟩ where
  stride := 1
  stride_pos := Nat.zero_lt_succ 0
  proj := M.proj
  forward_sound := fun s t h => M.forward_sound s t ((stepPow_one_iff M.microStep s t).mp h)

/-- Every `MotherSystem` satisfies `ExactLifting` on its induced `toRGMorphism` via
`backward_lift`. -/
theorem MotherSystem.toExactLifting (M : MotherSystem) :
    ExactLifting M.toRGMorphism := by
  intro s q' hStep
  obtain ⟨t, htStep, htProj⟩ := M.backward_lift s q' hStep
  exact ⟨t, (stepPow_one_iff M.microStep s t).mpr htStep, htProj⟩

theorem MotherSystem.gfp_iff_stepPow_one (M : MotherSystem) (g₁ : M.State → Prop) (s : M.State) :
    Gfp (guardBoxOp (stepPow M.microStep 1) g₁) s ↔
    Gfp (guardBoxOp M.microStep g₁) s := by
  constructor
  · exact gfp_mono (fun P x ⟨hg, hBox⟩ =>
      ⟨hg, box_antitone_rel (fun a b h => (stepPow_one_iff M.microStep a b).mpr h) hBox⟩) s
  · exact gfp_mono (fun P x ⟨hg, hBox⟩ =>
      ⟨hg, box_antitone_rel (fun a b h => (stepPow_one_iff M.microStep a b).mp h) hBox⟩) s

theorem MotherSystem.openFuture_iff_stepPow_one (M : MotherSystem)
    (live₁ : M.State → Prop) (s : M.State) :
    OpenFuture (stepPow M.microStep 1) live₁ s ↔ OpenFuture M.microStep live₁ s := by
  have hTo : ∀ a b, Becoming.«所闭» (stepPow M.microStep 1) a b →
      Becoming.«所闭» M.microStep a b :=
    Becoming.«所闭之单调» (fun a b h => (stepPow_one_iff M.microStep a b).mp h)
  have hFrom : ∀ a b, Becoming.«所闭» M.microStep a b →
      Becoming.«所闭» (stepPow M.microStep 1) a b :=
    Becoming.«所闭之单调» (fun a b h => (stepPow_one_iff M.microStep a b).mpr h)
  constructor
  · intro hOpen t hReach
    obtain ⟨u, hTU, huLive⟩ := hOpen t (hFrom s t hReach)
    exact ⟨u, hTo t u hTU, huLive⟩
  · intro hOpen t hReach
    obtain ⟨u, hTU, huLive⟩ := hOpen t (hTo s t hReach)
    exact ⟨u, hFrom t u hTU, huLive⟩

/-- **Mother Bidirectional `Gfp` Transport (`mother_bidirectional_preserves_gfp`):**
Under compatible micro/macro guards (`∀ s, g₁ s ↔ g₂ (M.proj s)`), eternal viability `Gfp`
transfers identically across `M.proj`. -/
theorem mother_bidirectional_preserves_gfp (M : MotherSystem)
    {g₁ : M.State → Prop} {g₂ : M.Summary → Prop}
    (hGuard : ∀ s, g₁ s ↔ g₂ (M.proj s)) (s : M.State) :
    Gfp (guardBoxOp M.microStep g₁) s ↔
    Gfp (guardBoxOp M.macroStep g₂) (M.proj s) :=
  (M.gfp_iff_stepPow_one g₁ s).symm.trans
    (rg_exact_preserves_gfp_viability M.toRGMorphism M.toExactLifting hGuard s)

/-- **Mother Bidirectional `OpenFuture` Transport (`mother_bidirectional_preserves_open_future`):**
Under compatible micro/macro liveness (`∀ s, live₁ s ↔ live₂ (M.proj s)`), `OpenFuture` (`AG EF`)
transfers identically across `M.proj`. -/
theorem mother_bidirectional_preserves_open_future (M : MotherSystem)
    {live₁ : M.State → Prop} {live₂ : M.Summary → Prop}
    (hLive : ∀ s, live₁ s ↔ live₂ (M.proj s)) (s : M.State) :
    OpenFuture M.microStep live₁ s ↔
    OpenFuture M.macroStep live₂ (M.proj s) :=
  (M.openFuture_iff_stepPow_one live₁ s).symm.trans
    (rg_exact_preserves_open_future M.toRGMorphism M.toExactLifting hLive s)

/-- **Mother Fiber-Gluing Exactness (`mother_fiber_exactness_iff`):**
A summary decoder `C : M.Summary → Prop` recovers `P` pointwise iff `P` is closed under
`FiberRel M.proj`, iff `P` admits no `FiberSplit` along `M.proj`. -/
theorem mother_fiber_exactness_iff (M : MotherSystem) (P : M.State → Prop) :
    ((∃ C : M.Summary → Prop, ∀ s, C (M.proj s) ↔ P s) ↔ Closed (FiberRel M.proj) P) ∧
    (Closed (FiberRel M.proj) P ↔ ¬ FiberSplit M.proj P) := by
  have hDec : (∃ C : M.Summary → Prop, ∀ s, C (M.proj s) ↔ P s) ↔ Closed (FiberRel M.proj) P := by
    have hFib := reads_off_iff_fibers M.proj P
    constructor
    · rintro ⟨C, hC⟩
      have hBack : ∃ d : M.Summary → Prop, ∀ s, P s ↔ d (M.proj s) :=
        ⟨C, fun s => (hC s).symm⟩
      exact fun x hx y hEq => ((hFib.mp hBack) x y hEq).mp hx
    · intro hCl
      have hEqRel : ∀ x y, M.proj x = M.proj y → (P x ↔ P y) :=
        fun x y hEq => ⟨fun hx => hCl x hx y hEq, fun hy => hCl y hy x hEq.symm⟩
      obtain ⟨d, hd⟩ := hFib.mpr hEqRel
      exact ⟨d, fun s => (hd s).symm⟩
  have hSplit : Closed (FiberRel M.proj) P ↔ ¬ FiberSplit M.proj P := by
    constructor
    · intro hCl ⟨x, y, hEq, hx, hy⟩
      exact hy (hCl x hx y hEq)
    · intro hNo x hx y hEq
      by_contra hy
      exact hNo ⟨x, y, hEq, hx, hy⟩
  exact ⟨hDec, hSplit⟩

/-- **Mother Fiber-Split Obstruction (`mother_fiber_split_refutes_global_cert`):**
Any `FiberSplit` of `P` along `M.proj` refutes every `FiberRel M.proj`-closed certificate `cert`
from being both sound and complete for `P`. -/
theorem mother_fiber_split_refutes_global_cert (M : MotherSystem)
    {P : M.State → Prop} (hSplit : FiberSplit M.proj P)
    (cert : M.State → Prop) (hClosed : Closed (FiberRel M.proj) cert) :
    ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s)) :=
  rg_fiber_split_refutes_macro_cert M.toRGMorphism hSplit cert hClosed

/-- **Mother Anchor Non-Entailment (`mother_anchor_non_entails_target`):**
Because `M.anchorLaw` obeys `ParamIndep`, any satisfiable `M.anchorLaw s₀ a₀` leaves every
anchor-dependent `Target` with a counter-anchor `a₁` unentailed, while `M.deltaInvariant` stays
invariant across anchors (`M.anchor_invariant`). -/
theorem mother_anchor_non_entails_target (M : MotherSystem)
    {s₀ : M.State} {a₀ : M.Anchor} (hHold : M.anchorLaw s₀ a₀)
    (Target : M.Anchor → Prop) {a₁ : M.Anchor} (hFail : ¬ Target a₁) :
    (∀ x y c₁ c₂, M.deltaInvariant x y c₁ = M.deltaInvariant x y c₂) ∧
    ¬ (∀ s a, M.anchorLaw s a → Target a) :=
  ⟨M.anchor_invariant, M.anchor_law_indep.cannot_entail hHold hFail⟩

/-- Named `Prop`-valued bundle of all five universal `MotherSystem` structural laws (avoiding raw
tuple conjunctions under Gate 3b). -/
structure MotherLawProperties (M : MotherSystem) : Prop where
  gfpTransport :
    ∀ {g₁ : M.State → Prop} {g₂ : M.Summary → Prop},
      (∀ s, g₁ s ↔ g₂ (M.proj s)) →
      ∀ s, Gfp (guardBoxOp M.microStep g₁) s ↔ Gfp (guardBoxOp M.macroStep g₂) (M.proj s)
  openFutureTransport :
    ∀ {live₁ : M.State → Prop} {live₂ : M.Summary → Prop},
      (∀ s, live₁ s ↔ live₂ (M.proj s)) →
      ∀ s, OpenFuture M.microStep live₁ s ↔ OpenFuture M.macroStep live₂ (M.proj s)
  fiberExactness :
    ∀ P : M.State → Prop,
      (∃ C : M.Summary → Prop, ∀ s, C (M.proj s) ↔ P s) ↔ Closed (FiberRel M.proj) P
  fiberSplitWall :
    ∀ {P : M.State → Prop}, FiberSplit M.proj P →
      ∀ cert : M.State → Prop, Closed (FiberRel M.proj) cert →
        ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s))
  anchorNonEntails :
    ∀ {s₀ : M.State} {a₀ : M.Anchor}, M.anchorLaw s₀ a₀ →
      ∀ (Target : M.Anchor → Prop) {a₁ : M.Anchor}, ¬ Target a₁ →
        ¬ (∀ s a, M.anchorLaw s a → Target a)

theorem motherLawProperties_holds (M : MotherSystem) : MotherLawProperties M where
  gfpTransport hGuard s := mother_bidirectional_preserves_gfp M hGuard s
  openFutureTransport hLive s := mother_bidirectional_preserves_open_future M hLive s
  fiberExactness P := (mother_fiber_exactness_iff M P).1
  fiberSplitWall hSplit cert hClosed := mother_fiber_split_refutes_global_cert M hSplit cert hClosed
  anchorNonEntails := @fun _ _ hHold Target _ hFail =>
    (mother_anchor_non_entails_target M hHold Target hFail).2

/-! ## Section 2: Concrete Realizations Across Renormalization, Gauge, Gravity & `M1–M3` -/

/-- **Realization 1 — Renormalization Coarse-Graining + Scale Anchor (`rgMotherSystem`):**
Instantiates `MotherSystem` from any `R : RGMorphism U₁ U₂` with `ExactLifting R`, guard `guard₁`,
and observable `obs : S₁ → ℝ`, anchored by `UnifiedScaleRenormalizationLaw ()` over real shift `ℝ`. -/
def rgMotherSystem {S₁ S₂ : Type} (U₁ : Unfolding S₁) (U₂ : Unfolding S₂)
    (R : RGMorphism U₁ U₂) (hExact : ExactLifting R)
    (guard₁ : S₁ → Prop) (obs : S₁ → ℝ) : MotherSystem where
  State := S₁
  Summary := S₂
  Anchor := ℝ
  proj := R.proj
  microStep := stepPow U₁.step R.stride
  macroStep := U₂.step
  live := Gfp (guardBoxOp (stepPow U₁.step R.stride) guard₁)
  forward_sound := R.forward_sound
  backward_lift := hExact
  deltaInvariant := fun s₁ s₂ _ => obs s₂ - obs s₁
  anchor_invariant := fun _ _ _ _ => rfl
  anchorLaw := fun _ _ => UnifiedScaleRenormalizationLaw ()
  anchor_law_indep := fun _ _ _ h => h

/-- Canonical inhabited renormalization `MotherSystem` over `Bool` (`rg_id` on constant-`True`
unfolding), satisfying `MotherLawProperties` and `anchorLaw`. -/
def rgCanonicalMotherSystem : MotherSystem :=
  rgMotherSystem ⟨fun _ _ => True⟩ ⟨fun _ _ => True⟩
    (rg_id ⟨fun _ _ => True⟩)
    (fun _ q' _ => ⟨q', (stepPow_one_iff (fun _ _ : Bool => True) _ q').mpr trivial, rfl⟩)
    (fun b => b = true)
    (fun b => if b then 1 else 0)

theorem rgCanonicalMotherSystem_holds :
    MotherLawProperties rgCanonicalMotherSystem ∧
    rgCanonicalMotherSystem.anchorLaw true (0 : ℝ) :=
  ⟨motherLawProperties_holds rgCanonicalMotherSystem, unifiedWitness⟩

/-- **Realization 2 — Gauge Fiber Gluing & Orbit Projection (`gaugeOrbitMotherSystem`):**
Instantiates `MotherSystem` from any `OverlapGapGluing.LocalContextNet K C` by projecting global
assignments `g : C → Bool` to their local patch satisfaction vector `k ↦ net.localAllowed k g`
along gauge-equivalence orbits (`proj g = proj g'`), anchored by `OGPLaw ogpWitnessParam`. -/
def gaugeOrbitMotherSystem {K C : Type} (net : LocalContextNet K C) : MotherSystem where
  State := C → Bool
  Summary := K → Bool
  Anchor := ℝ
  proj := fun g k => net.localAllowed k g
  microStep := fun g g' => (fun k => net.localAllowed k g) = (fun k => net.localAllowed k g')
  macroStep := fun q q' => q = q'
  live := fun g => ∀ k, k ∈ net.contexts → net.localAllowed k g = true
  forward_sound := fun _ _ h => h
  backward_lift := fun g _ h => ⟨g, rfl, h⟩
  deltaInvariant := fun _ _ _ => 0
  anchor_invariant := fun _ _ _ _ => rfl
  anchorLaw := fun _ _ => OGPLaw ogpWitnessParam
  anchor_law_indep := fun _ _ _ h => h

/-- Trivial single-patch gauge net admitting global sections. -/
def canonicalGaugeNet : LocalContextNet Unit Bool where
  contexts := [()]
  localAllowed := fun _ g => g true

/-- Named `Prop`-valued summary for the canonical gauge-orbit `MotherSystem` witness. -/
structure GaugeCanonicalMotherLaw : Prop where
  motherHolds : MotherLawProperties (gaugeOrbitMotherSystem canonicalGaugeNet)
  parityDichotomy :
    ∀ {K C : Type} [DecidableEq C] (S : Becoming.ParitySystem K C),
      Becoming.Distinct S.claims → ∀ all : List K,
        (parityContextNet S all).HasGlobalSection ∨
          ∃ ks, (∀ k, k ∈ ks → k ∈ all) ∧ S.Contradicts ks
  anchorLawHolds : (gaugeOrbitMotherSystem canonicalGaugeNet).anchorLaw (fun _ => true) (0 : ℝ)

theorem gaugeCanonicalMotherSystem_holds : GaugeCanonicalMotherLaw where
  motherHolds := motherLawProperties_holds (gaugeOrbitMotherSystem canonicalGaugeNet)
  parityDichotomy := parity_glues_or_contradicts
  anchorLawHolds := ogpWitnessParam_holds

/-- Explicit Gribov / hidden-holonomy copy `MotherSystem` (`proj : Bool × Bool → Bool := Prod.fst`):
two gauge copies `(false, true)` and `(false, false)` share the exact local readout `false` while
splitting the global holonomy predicate `Prod.snd = true`. -/
def gribovCopyMotherSystem : MotherSystem where
  State := Bool × Bool
  Summary := Bool
  Anchor := ℝ
  proj := Prod.fst
  microStep := fun x y => x.1 = y.1
  macroStep := fun a b => a = b
  live := fun x => x.2 = true
  forward_sound := fun _ _ h => h
  backward_lift := fun x _ h => ⟨x, rfl, h⟩
  deltaInvariant := fun _ _ _ => 0
  anchor_invariant := fun _ _ _ _ => rfl
  anchorLaw := fun _ _ => OGPLaw ogpWitnessParam
  anchor_law_indep := fun _ _ _ h => h

/-- **Gribov Copy Obstruction Theorem (`gribov_copy_mother_fiber_split`):**
Inside `gribovCopyMotherSystem`, `live` splits a fiber of `proj`, refuting every local-summary
certificate `cert` closed under `FiberRel gribovCopyMotherSystem.proj`. -/
theorem gribov_copy_mother_fiber_split :
    FiberSplit gribovCopyMotherSystem.proj gribovCopyMotherSystem.live ∧
    ∀ cert : (Bool × Bool) → Prop,
      Closed (FiberRel gribovCopyMotherSystem.proj) cert →
      ¬ ((∀ s, gribovCopyMotherSystem.live s → cert s) ∧
         (∀ s, cert s → gribovCopyMotherSystem.live s)) := by
  have hSplit : FiberSplit gribovCopyMotherSystem.proj gribovCopyMotherSystem.live :=
    ⟨(false, true), (false, false), rfl, rfl, Bool.noConfusion⟩
  exact ⟨hSplit, fun cert hClosed =>
    mother_fiber_split_refutes_global_cert gribovCopyMotherSystem hSplit cert hClosed⟩

/-- **Realization 2b — Pillar `M2` Lattice Gauge Orbit `MotherSystem` (`latticeGribovMotherSystem`):**
Instantiates `MotherSystem` directly on `GaugeConfig L ℤˣ` projected by `z2OrbitSummary` (all
gauge-invariant Wilson loops), anchored by `LatticeYM2DYMLaw` over `ContinuumYMClaim`. -/
noncomputable def latticeGribovMotherSystem (L : ℕ) : MotherSystem where
  State := GaugeConfig L ℤˣ
  Summary := ClosedLoop L → ℝ
  Anchor := ContinuumYMClaim
  proj := @z2OrbitSummary L
  microStep := fun U V => z2OrbitSummary U = z2OrbitSummary V
  macroStep := fun q₁ q₂ => q₁ = q₂
  live := @localBaseLinkIsOne L
  forward_sound := fun _ _ h => h
  backward_lift := fun U _ h => ⟨U, rfl, h⟩
  deltaInvariant := fun _ _ _ => 0
  anchor_invariant := fun _ _ _ _ => rfl
  anchorLaw := fun _ _ => LatticeYM2DYMLaw latticeYM2DYMConfigWitness
  anchor_law_indep := fun _ _ _ h => h

/-- **Pillar `M2` Gribov + Unproved 4D Continuum Corollary via `MotherSystem` (`lattice_gribov_mother_wall`):**
Derives both the `L ≥ 1` Wilson-loop Gribov selector refutation and the `ContinuumYMClaim`
non-entailment directly from `MotherSystem` universal theorems. -/
theorem lattice_gribov_mother_wall (L : ℕ) (hL : 1 ≤ L) :
    MotherLawProperties (latticeGribovMotherSystem L) ∧
    (∀ cert : GaugeConfig L ℤˣ → Prop,
      Closed (FiberRel (latticeGribovMotherSystem L).proj) cert →
      ¬ ((∀ U, localBaseLinkIsOne U → cert U) ∧ (∀ U, cert U → localBaseLinkIsOne U))) ∧
    ¬ (∀ s v, (latticeGribovMotherSystem L).anchorLaw s v → ContinuumResolvedTarget v) := by
  have hProp := motherLawProperties_holds (latticeGribovMotherSystem L)
  have hSplit : FiberSplit (latticeGribovMotherSystem L).proj (latticeGribovMotherSystem L).live :=
    gribov_orbit_fiber_split L hL
  have hNoCert : ∀ cert : GaugeConfig L ℤˣ → Prop,
      Closed (FiberRel (latticeGribovMotherSystem L).proj) cert →
      ¬ ((∀ U, localBaseLinkIsOne U → cert U) ∧ (∀ U, cert U → localBaseLinkIsOne U)) :=
    fun cert hCl => mother_fiber_split_refutes_global_cert (latticeGribovMotherSystem L) hSplit cert hCl
  have hAnchor := (mother_anchor_non_entails_target (latticeGribovMotherSystem L)
    (s₀ := fun _ => 1) (a₀ := unprovedContinuumClaim)
    (latticeYM2DYMLaw_holds latticeYM2DYMConfigWitness)
    ContinuumResolvedTarget unprovedContinuumClaim_fails).2
  exact ⟨hProp, hNoCert, hAnchor⟩

/-- **Realization 3 — Gravitational Relational Dressing & Crossed-Product Anchor (`gravityDressingMotherSystem`):**
Instantiates `MotherSystem` from `ObserverClockAlgebra s` and `CrossedProductStateData`:
- `State := DensityState s`, `Summary := ℝ` (`vonNeumannEnt ρ`), `Anchor := ℝ` (`cShift`),
- `microStep`: unitary modular dressing by `modularDressingUnitary w p` (preserving `vonNeumannEnt`
  via `CausalFlowPhysics.vonNeumannEnt_unitary_invariant`),
- `deltaInvariant`: Type II renormalized entropy difference `ΔS_τ`, invariant across all shifts `c`,
- `anchorLaw`: `CrossedProductDynamicsLaw data c` (`ParamIndep`). -/
noncomputable def gravityDressingMotherSystem {s : Type} [Fintype s] [DecidableEq s]
    (alg : ObserverClockAlgebra s) (data : CrossedProductStateData) : MotherSystem where
  State := DensityState s
  Summary := ℝ
  Anchor := ℝ
  proj := fun ρ => vonNeumannEnt ρ
  microStep := fun ρ₁ ρ₂ =>
    ∃ p : ℝ,
      ρ₂ = (unitaryKrausChannel
        (modularDressingUnitary (SpectralWitness.ofHermitian alg.hH_mod) p)
        (modularDressingUnitary_isUnitary (SpectralWitness.ofHermitian alg.hH_mod) p).1).applyDensity ρ₁
  macroStep := fun e₁ e₂ => e₁ = e₂
  live := fun ρ => 0 ≤ vonNeumannEnt ρ
  forward_sound := by
    intro ρ₁ ρ₂ ⟨p, hp⟩
    rw [hp]
    exact (vonNeumannEnt_unitary_invariant _
      (modularDressingUnitary_isUnitary (SpectralWitness.ofHermitian alg.hH_mod) p) ρ₁).symm
  backward_lift := by
    intro ρ₁ q' hEq
    let w := SpectralWitness.ofHermitian alg.hH_mod
    let U := modularDressingUnitary w 0
    let hU := modularDressingUnitary_isUnitary w 0
    refine ⟨(unitaryKrausChannel U hU.1).applyDensity ρ₁, ⟨0, rfl⟩, ?_⟩
    exact (vonNeumannEnt_unitary_invariant U hU ρ₁).trans hEq
  deltaInvariant := fun ρ₁ ρ₂ c =>
    typeIIRenormalizedEntropy c ρ₂ alg.clockTerm -
      typeIIRenormalizedEntropy c ρ₁ alg.clockTerm
  anchor_invariant := fun ρ₁ ρ₂ c₁ c₂ =>
    typeIIRenormalizedEntropy_diff_invariant c₁ c₂ ρ₁ ρ₂ alg.clockTerm alg.clockTerm
  anchorLaw := fun _ c => CrossedProductDynamicsLaw data c
  anchor_law_indep := fun _ c c' h => crossed_product_law_paramIndep data c c' h

/-- Concrete `Fin 2` observer-clock algebra witness built on `DensityState.maxMixed (Fin 2)`. -/
noncomputable def canonicalObserverClockAlgebra : ObserverClockAlgebra (Fin 2) where
  ρMat := DensityState.maxMixed (Fin 2)
  H_mod := (DensityState.maxMixed (Fin 2)).mat
  hH_mod := (DensityState.maxMixed (Fin 2)).isHermitian
  qMin := 0
  clockTerm := 0
  shiftConst := 0

/-- Canonical inhabited gravitational modular-dressing `MotherSystem` witness. -/
noncomputable def gravityCanonicalMotherSystem : MotherSystem :=
  gravityDressingMotherSystem canonicalObserverClockAlgebra canonicalCrossedProductData

theorem gravityCanonicalMotherSystem_holds (c₀ : ℝ) :
    MotherLawProperties gravityCanonicalMotherSystem ∧
    gravityCanonicalMotherSystem.anchorLaw canonicalObserverClockAlgebra.ρMat c₀ ∧
    (¬ ∀ s c, gravityCanonicalMotherSystem.anchorLaw s c → c = c₀) := by
  have hProp := motherLawProperties_holds gravityCanonicalMotherSystem
  have hLaw : gravityCanonicalMotherSystem.anchorLaw canonicalObserverClockAlgebra.ρMat c₀ :=
    crossed_product_law_holds canonicalCrossedProductData c₀
  have hInd := mother_anchor_non_entails_target gravityCanonicalMotherSystem hLaw
    (fun c : ℝ => c = c₀) (a₁ := c₀ + (1 : ℝ))
    (fun h => by have h0 := congrArg (· - c₀) h; norm_num at h0)
  exact ⟨hProp, hLaw, hInd.2⟩

/-- **Realization 3b — Pillar `M3` JT Page-Curve Renormalized `MotherSystem` (`jtRenormMotherSystem`):**
Instantiates `MotherSystem` over evaporation times `t : ℝ` projected to `jtPageEntropy cfg.params t`,
with shift-invariant entropy difference `deltaInvariant` (`jtRenorm_deltaS_invariant`) and
`ParamIndep` law `JTRenormTransitionLaw cfg cShift`. -/
noncomputable def jtRenormMotherSystem (cfg : JTRenormConfig) : MotherSystem where
  State := ℝ
  Summary := ℝ
  Anchor := ℝ
  proj := fun t => jtPageEntropy cfg.params t
  microStep := fun t₁ t₂ => jtPageEntropy cfg.params t₁ = jtPageEntropy cfg.params t₂
  macroStep := fun e₁ e₂ => e₁ = e₂
  live := fun t => jtPageEntropy cfg.params t ≤ jtTotalBHBound cfg.params
  forward_sound := fun _ _ h => h
  backward_lift := fun t _ h => ⟨t, rfl, h⟩
  deltaInvariant := fun t₁ t₂ cShift =>
    jtRenormPageEntropy cfg.params cfg.clockTerm cShift t₂ -
      jtRenormPageEntropy cfg.params cfg.clockTerm cShift t₁
  anchor_invariant := fun t₁ t₂ c₁ c₂ =>
    jtRenorm_deltaS_invariant cfg.params cfg.clockTerm cfg.clockTerm c₁ c₂ t₁ t₂
  anchorLaw := fun _ cShift => JTRenormTransitionLaw cfg cShift
  anchor_law_indep := fun _ c₁ c₂ h => jtRenormTransitionLaw_paramIndep cfg c₁ c₂ h

theorem jt_renorm_mother_holds (cfg : JTRenormConfig) (c₀ : ℝ) :
    MotherLawProperties (jtRenormMotherSystem cfg) ∧
    (∀ t₁ t₂ c₁ c₂,
      (jtRenormMotherSystem cfg).deltaInvariant t₁ t₂ c₁ =
        (jtRenormMotherSystem cfg).deltaInvariant t₁ t₂ c₂) ∧
    ¬ (∀ s c, (jtRenormMotherSystem cfg).anchorLaw s c → c = c₀) := by
  have hProp := motherLawProperties_holds (jtRenormMotherSystem cfg)
  have hAnc := mother_anchor_non_entails_target (jtRenormMotherSystem cfg)
    (s₀ := cfg.t₁) (a₀ := c₀) (jtRenormTransitionLaw_holds cfg c₀)
    (fun c : ℝ => c = c₀) (a₁ := c₀ + (1 : ℝ))
    (fun h => by have h0 := congrArg (· - c₀) h; norm_num at h0)
  exact ⟨hProp, hAnc.1, hAnc.2⟩

/-- Canonical inhabited Pillar `M1` `PowersTypeIIIModel` (`λ = 1/2`, `k = 1`). -/
noncomputable def canonicalPowersModel : PowersTypeIIIModel where
  lam := 1 / 2
  h0 := by norm_num
  h1 := by norm_num
  k := 1
  φk := powersCylinderState (1 / 2) (by norm_num) 1

/-- **Realization 4 — Pillar `M1` Powers `R_λ` Cylinder Projection `MotherSystem` (`powersCylinderMotherSystem`):**
Projects infinite cylinder state sequences `φ : CylinderStateSeq` onto their `N`-site marginal
matrix `(φ.state N).mat`, anchored by `PowersTypeIIILaw m` over `ℝ`. -/
noncomputable def powersCylinderMotherSystem (N : ℕ) (m : PowersTypeIIIModel) : MotherSystem where
  State := CylinderStateSeq
  Summary := Matrix (QubitConfig N) (QubitConfig N) ℂ
  Anchor := ℝ
  proj := fun φ => (φ.state N).mat
  microStep := fun φ ψ => (φ.state N).mat = (ψ.state N).mat
  macroStep := fun A B => A = B
  live := MatchesPowersLimit m.lam m.h0
  forward_sound := fun _ _ h => h
  backward_lift := fun φ _ h => ⟨φ, rfl, h⟩
  deltaInvariant := fun _ _ _ => 0
  anchor_invariant := fun _ _ _ _ => rfl
  anchorLaw := fun _ _ => PowersTypeIIILaw m
  anchor_law_indep := fun _ _ _ h => h

/-- **Pillar `M1` Finite-Cylinder `FiberSplit` via `MotherSystem` (`powers_cylinder_mother_fiber_split`):**
Finite-cylinder truncation at `N` admits a `FiberSplit` on `MatchesPowersLimit`, refuting every
cylinder-`N`-closed certificate via `mother_fiber_split_refutes_global_cert`. -/
theorem powers_cylinder_mother_fiber_split (N : ℕ) (m : PowersTypeIIIModel) :
    MotherLawProperties (powersCylinderMotherSystem N m) ∧
    FiberSplit (powersCylinderMotherSystem N m).proj (powersCylinderMotherSystem N m).live ∧
    ∀ cert : CylinderStateSeq → Prop,
      Closed (FiberRel (powersCylinderMotherSystem N m).proj) cert →
      ¬ ((∀ s, (powersCylinderMotherSystem N m).live s → cert s) ∧
         (∀ s, cert s → (powersCylinderMotherSystem N m).live s)) := by
  have hProp := motherLawProperties_holds (powersCylinderMotherSystem N m)
  have hFin := powers_finite_prefix_not_entails_infinite_alignment N m.h0
  dsimp only at hFin
  have hProjEq : (powersCylinderMotherSystem N m).proj (powersCylinderSeq m.lam m.h0) =
      (powersCylinderMotherSystem N m).proj
        (localPerturbSeq m.lam m.h0 (N + 1) _) :=
    hFin.1 N (le_refl N)
  have hSplit : FiberSplit (powersCylinderMotherSystem N m).proj
      (powersCylinderMotherSystem N m).live :=
    ⟨powersCylinderSeq m.lam m.h0, _, hProjEq, hFin.2.1, hFin.2.2.1⟩
  exact ⟨hProp, hSplit, fun cert hCl =>
    mother_fiber_split_refutes_global_cert (powersCylinderMotherSystem N m) hSplit cert hCl⟩

/-! ## Section 3: Joined `UnifiedMotherConfig`, `UnifiedMotherLaw` & Inhabited Witness -/

set_option genSizeOfSpec false in
/-- Inhabited configuration uniting:
1. Renormalization & scale-anchor parameters (`scaleUnit : Unit`),
2. Gauge / overlap-gap parameters (`ogpParam : OGPSystemParam`),
3. Crossed-product gravitational parameters (`crossedData : CrossedProductStateData`,
   `cShift : ℝ`),
4. Five-domain `InevitableLawsSystem` (`inevSys : InevitableLawsSystem`), and
5. `M1–M3` configurations (`powersModel`, `latticeCfg`, `jtParams`, `jtRenormCfg`). -/
structure UnifiedMotherConfig where
  scaleUnit : Unit
  ogpParam : OGPSystemParam
  crossedData : CrossedProductStateData
  cShift : ℝ
  inevSys : InevitableLawsSystem
  powersModel : PowersTypeIIIModel
  latticeCfg : LatticeYM2DYMConfig
  jtParams : JTGravityParams
  jtRenormCfg : JTRenormConfig

/-- Named `Prop`-valued unification law asserting that all domain pillars (`RG`, `Gauge/Gribov`,
`Gravity/CLPW`, and `M1–M3`) instantiate `MotherLawProperties` AND satisfy their full domain laws. -/
structure UnifiedMotherLaw (cfg : UnifiedMotherConfig) : Prop where
  rgMotherHolds : MotherLawProperties rgCanonicalMotherSystem
  rgUnifiedLaw : UnifiedScaleRenormalizationLaw cfg.scaleUnit
  gaugeMotherHolds : MotherLawProperties (gaugeOrbitMotherSystem canonicalGaugeNet)
  gaugeThreeLayer : ThreeLayerUnification
  gaugeOgpLaw : OGPLaw cfg.ogpParam
  gravityMotherHolds :
    MotherLawProperties (gravityDressingMotherSystem canonicalObserverClockAlgebra cfg.crossedData)
  gravityCrossedLaw : CrossedProductDynamicsLaw cfg.crossedData cfg.cShift
  inevitableLawsHold : InevitableLawsDomainLaws cfg.inevSys
  powersMotherHolds : MotherLawProperties (powersCylinderMotherSystem 1 cfg.powersModel)
  powersLaw : PowersTypeIIILaw cfg.powersModel
  latticeMotherHolds : MotherLawProperties (latticeGribovMotherSystem 1)
  latticeLaw : LatticeYM2DYMLaw cfg.latticeCfg
  jtMotherHolds : MotherLawProperties (jtRenormMotherSystem cfg.jtRenormCfg)
  jtPageLaw : JTPageCurveLaw cfg.jtParams
  jtRenormLaw : JTRenormTransitionLaw cfg.jtRenormCfg cfg.cShift

theorem unifiedMotherLaw_holds (cfg : UnifiedMotherConfig) : UnifiedMotherLaw cfg where
  rgMotherHolds := motherLawProperties_holds rgCanonicalMotherSystem
  rgUnifiedLaw := by
    cases cfg.scaleUnit
    exact unifiedWitness
  gaugeMotherHolds := motherLawProperties_holds (gaugeOrbitMotherSystem canonicalGaugeNet)
  gaugeThreeLayer := ogp_three_layer_unification
  gaugeOgpLaw := ogpLaw_holds cfg.ogpParam
  gravityMotherHolds :=
    motherLawProperties_holds (gravityDressingMotherSystem canonicalObserverClockAlgebra cfg.crossedData)
  gravityCrossedLaw := crossed_product_law_holds cfg.crossedData cfg.cShift
  inevitableLawsHold := inevitableLawsDomainLaws_hold cfg.inevSys
  powersMotherHolds := motherLawProperties_holds (powersCylinderMotherSystem 1 cfg.powersModel)
  powersLaw := powers_typeIII_synthesis cfg.powersModel
  latticeMotherHolds := motherLawProperties_holds (latticeGribovMotherSystem 1)
  latticeLaw := latticeYM2DYMLaw_holds cfg.latticeCfg
  jtMotherHolds := motherLawProperties_holds (jtRenormMotherSystem cfg.jtRenormCfg)
  jtPageLaw := jtPageCurveLaw_holds cfg.jtParams
  jtRenormLaw := jtRenormTransitionLaw_holds cfg.jtRenormCfg cfg.cShift

/-- Concrete inhabited witness configuration for `UnifiedMotherLaw`. -/
noncomputable def unifiedMotherConfigWitness : UnifiedMotherConfig where
  scaleUnit := ()
  ogpParam := ogpWitnessParam
  crossedData := canonicalCrossedProductData
  cShift := 0
  inevSys := (inevitableLawsWitness () ()).d
  powersModel := canonicalPowersModel
  latticeCfg := latticeYM2DYMConfigWitness
  jtParams := canonicalJTParams
  jtRenormCfg := canonicalJTRenormConfig

theorem unifiedMotherLaw_inhabited : UnifiedMotherLaw unifiedMotherConfigWitness :=
  unifiedMotherLaw_holds unifiedMotherConfigWitness

/-! ## Section 4: Boundary 1 (Model–World `验 ⊭`) & Boundary 2 (Is–Ought `独 ⊭`) -/

/-- **Boundary 1 (General Finite-Prefix Certification Wall, `unified_mother_finite_prefix_wall`):**
For any trace carrier `Tr`, finite-prefix map `prefixOf : ℕ → Tr → Q`, horizon `T`, and tail property
`TailProp` with prefix-agreeing `tGood` (`TailProp tGood`) and `tBad` (`¬ TailProp tBad`):
1. Every `T`-prefix-closed certificate `cert` fails to be both sound and complete for `TailProp`, and
2. Every sound `T`-prefix Boolean refuter passes `tBad` (`refutes (prefixOf T tBad) = false`). -/
theorem unified_mother_finite_prefix_wall {Tr Q : Type}
    (prefixOf : ℕ → Tr → Q) (T : ℕ) {TailProp : Tr → Prop}
    {tGood tBad : Tr} (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hGood : TailProp tGood) (hBad : ¬ TailProp tBad)
    (cert : Tr → Prop) (hClosed : Closed (fun a b => prefixOf T a = prefixOf T b) cert)
    (refutes : Q → Bool) (hSound : ∀ tr, TailProp tr → refutes (prefixOf T tr) = false) :
    ¬ ((∀ tr, TailProp tr → cert tr) ∧ (∀ tr, cert tr → TailProp tr)) ∧
    refutes (prefixOf T tBad) = false :=
  ⟨(agree_refutes_exact_classifier (Agree := fun a b => prefixOf T a = prefixOf T b)
      (TailProp := TailProp) hAgree hGood hBad cert hClosed).2.2,
   sound_prefix_monitor_passes_bad prefixOf T hAgree hGood refutes hSound⟩

/-- Named `Prop`-valued Boundary 1 bundle joining the finite-prefix CSL + Wald–Chernoff
undetectability window (`CFP8`), continuous finite-horizon power-law cutoff (`ScaleRenormalization`),
and late-shattering prefix monitor wall (`OverlapGapGluing`). -/
structure UnifiedEmpiricalBoundary (T N : ℕ) (refutes : List (DensityState (Fin 2)) → Bool)
    (cert : List (DensityState (Fin 2)) → Prop) (α : ℝ)
    (m : ℝ) (hm : 0 < m) (hbar : ℝ) (hhbar : 0 < hbar) (t dx ε_P : ℝ)
    (D_KL : ℝ → ℝ) (x₀ C₁ C₂ : ℝ)
    (T_cont H : ℝ) (refutesOgp : (ℕ → Bool) → Bool) : Prop where
  cslPrefixAndWindow :
    (refutes (CausalFlowPhysics.prefixOf T (CausalFlowPhysics.bellReleaseTrace T)) = false ∧
     ¬ CausalFlowPhysics.AlwaysProductIsolated (CausalFlowPhysics.bellReleaseTrace T) ∧
     ¬ ((∀ tr, CausalFlowPhysics.AlwaysProductIsolated tr →
           cert (CausalFlowPhysics.prefixOf T tr)) ∧
        (∀ tr, cert (CausalFlowPhysics.prefixOf T tr) →
           CausalFlowPhysics.AlwaysProductIsolated tr))) ∧
    (∃ (lam rC : ℝ) (hlam : 0 < lam) (hrC : 0 < rC),
      let p : QuantumDeepFoundations.SpatialCSLParams := ⟨lam, hlam, rC, hrC, m, hm, hbar, hhbar, dx⟩
      (N : ℝ) * D_KL (QuantumDeepFoundations.spatialCollapseRate p * t) < Real.log (1 / α) ∧
      QuantumDeepFoundations.spatialHeatingPower p < ε_P)
  continuousPowerLawCutoff :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ioi 0) ∧
      (∀ s : ℝ, 0 < s → s ≤ T_cont → f s = s ^ H) ∧ f (2 * T_cont) ≠ (2 : ℝ) ^ H * f T_cont
  ogpLateShatteringWall :
    refutesOgp (OverlapGapGluing.prefixTrace T (OverlapGapGluing.lateShatterTrace T)) = false ∧
    ¬ OverlapGapGluing.AlwaysUnshattered (OverlapGapGluing.lateShatterTrace T)

/-- **Boundary 1 (Joined Empirical Correspondence Wall, `unified_mother_empirical_boundary`):**
Establishes simultaneously that finite logs never certify `Γ = 0` (Wald–Chernoff + CSL window),
continuous finite-horizon scaling matches never certify eternal power laws, and sound OGP prefix
monitors pass late-shattering trajectories. -/
theorem unified_mother_empirical_boundary
    (T N : ℕ) (refutes : List (DensityState (Fin 2)) → Bool)
    (hSound : ∀ tr, CausalFlowPhysics.AlwaysProductIsolated tr →
      refutes (CausalFlowPhysics.prefixOf T tr) = false)
    (cert : List (DensityState (Fin 2)) → Prop)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (m : ℝ) (hm : 0 < m) (hbar : ℝ) (hhbar : 0 < hbar) (t : ℝ) (ht : 0 < t) (dx : ℝ)
    (ε_P : ℝ) (hεP : 0 < ε_P)
    (D_KL : ℝ → ℝ) (x₀ C₁ C₂ : ℝ) (hx₀ : 0 < x₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hScale : ∀ x : ℝ, 0 ≤ x → x ≤ x₀ → D_KL x ≤ C₁ * x + C₂ * x ^ 2)
    (T_cont H : ℝ) (hT : 0 < T_cont) (hH : H ≠ 0)
    (refutesOgp : (ℕ → Bool) → Bool)
    (hOgpSound : ∀ tr, OverlapGapGluing.AlwaysUnshattered tr →
      refutesOgp (OverlapGapGluing.prefixTrace T tr) = false) :
    UnifiedEmpiricalBoundary T N refutes cert α m hm hbar hhbar t dx ε_P D_KL x₀ C₁ C₂
      T_cont H refutesOgp where
  cslPrefixAndWindow := by
    have hpref :=
      CausalSpaceProjection.causal_space_projection_firewall1_prefix_wall T refutes hSound cert
    have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
    let M : ℝ := C₁ + C₂ * x₀ + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let denom : ℝ := ((N : ℝ) + 1) * M * t
    have hdenom : 0 < denom := by dsimp [denom]; positivity
    let lam : ℝ := min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) / 2
    have hlam : 0 < lam := by
      dsimp [lam]
      exact half_pos (lt_min (lt_min (div_pos hx₀ ht) (div_pos hlog_pos hdenom)) (by positivity))
    let p : SpatialCSLParams := ⟨lam, hlam, 1, one_pos, m, hm, hbar, hhbar, dx⟩
    have hposMin : 0 < min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) :=
      lt_min (lt_min (div_pos hx₀ ht) (div_pos hlog_pos hdenom)) (by positivity)
    have hlam_x₀ : lam < x₀ / t := by
      have h1 : min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) ≤ x₀ / t :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp [lam]
      linarith
    have hlam_log : lam < Real.log (1 / α) / denom := by
      have h1 : min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) ≤
          Real.log (1 / α) / denom :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp [lam]
      linarith
    have hlam_P : lam < 4 * m * ε_P / hbar ^ 2 := by
      have h1 : min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) ≤
          4 * m * ε_P / hbar ^ 2 :=
        min_le_right _ _
      dsimp [lam]
      linarith
    have hgamma_nn : 0 ≤ spatialCollapseRate p * t :=
      mul_nonneg (spatialCollapseRate_nonneg p) ht.le
    have hgamma_lt_lamt : spatialCollapseRate p * t < lam * t :=
      mul_lt_mul_of_pos_right (spatialCollapseRate_lt_lam p) ht
    have hlamt_lt_x₀ : lam * t < x₀ := (lt_div_iff₀ ht).mp hlam_x₀
    have hgamma_le_x₀ : spatialCollapseRate p * t ≤ x₀ := le_trans hgamma_lt_lamt.le hlamt_lt_x₀.le
    have hDKL_lt : (N : ℝ) * D_KL (spatialCollapseRate p * t) < Real.log (1 / α) := by
      have hsc := hScale (spatialCollapseRate p * t) hgamma_nn hgamma_le_x₀
      have hsq_le : (spatialCollapseRate p * t) ^ 2 ≤ x₀ * (spatialCollapseRate p * t) := by
        nlinarith
      have hC_nn : 0 ≤ C₁ + C₂ * x₀ := add_nonneg hC₁ (mul_nonneg hC₂ hx₀.le)
      have hCM : C₁ + C₂ * x₀ ≤ M := by dsimp [M]; linarith
      have hDKL_le : D_KL (spatialCollapseRate p * t) ≤ M * (lam * t) := by
        calc
          D_KL (spatialCollapseRate p * t)
              ≤ C₁ * (spatialCollapseRate p * t) + C₂ * (spatialCollapseRate p * t) ^ 2 := hsc
          _ ≤ (C₁ + C₂ * x₀) * (spatialCollapseRate p * t) := by nlinarith
          _ ≤ (C₁ + C₂ * x₀) * (lam * t) := mul_le_mul_of_nonneg_left hgamma_lt_lamt.le hC_nn
          _ ≤ M * (lam * t) := mul_le_mul_of_nonneg_right hCM (mul_pos hlam ht).le
      have hmul : lam * denom < Real.log (1 / α) := (lt_div_iff₀ hdenom).mp hlam_log
      have hpos_Mlamt : 0 < M * (lam * t) := mul_pos hM (mul_pos hlam ht)
      have hN_lt : (N : ℝ) * M * (lam * t) < Real.log (1 / α) := by
        dsimp [denom] at hmul
        nlinarith
      calc
        (N : ℝ) * D_KL (spatialCollapseRate p * t)
            ≤ (N : ℝ) * (M * (lam * t)) := mul_le_mul_of_nonneg_left hDKL_le (Nat.cast_nonneg N)
        _ = (N : ℝ) * M * (lam * t) := by ring
        _ < Real.log (1 / α) := hN_lt
    have hheat_lt : spatialHeatingPower p < ε_P := by
      have hbar_sq : 0 < hbar ^ 2 := sq_pos_of_ne_zero hhbar.ne'
      have hmul : hbar ^ 2 * lam < 4 * m * ε_P := by
        simpa [mul_comm] using (lt_div_iff₀ hbar_sq).mp hlam_P
      have hden : 0 < 4 * m * (1 : ℝ) ^ 2 := by positivity
      change hbar ^ 2 * lam / (4 * m * (1 : ℝ) ^ 2) < ε_P
      rw [div_lt_iff₀ hden]
      linarith
    exact ⟨hpref, ⟨lam, 1, hlam, one_pos, hDKL_lt, hheat_lt⟩⟩
  continuousPowerLawCutoff := continuous_finite_horizon_cutoff_wall hT hH
  ogpLateShatteringWall := ogp_sound_monitor_passes_late_shattering T refutesOgp hOgpSound

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `UnifiedMotherConfig`. -/
noncomputable def unifiedMotherEvaluativeWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F UnifiedMotherConfig where
  Law := UnifiedMotherLaw
  d := unifiedMotherConfigWitness
  holds := unifiedMotherLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Boundary 2 (Is–Ought Separation, `unified_mother_evaluative_non_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, `UnifiedMotherLaw` never entails
`Becoming.Unrestricted`, and `adverseEval` explicitly falsifies `Becoming.Unrestricted`. -/
theorem unified_mother_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := unifiedMotherEvaluativeWitness p f
    ¬ (∀ cfg' (sig : Pos → Nat → F → Prop), w.Law cfg' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval := by
  have h := OperationalSpace.metaethical_firewall_universal (unifiedMotherEvaluativeWitness p f)
  exact ⟨h.1, h.2⟩

/-- **Boundary 2 (Parameter Independence, `unified_mother_cannot_entail_target`):**
Via `Becoming.Kernel.Modal.ParamIndep`, `UnifiedMotherLaw` cannot entail any evaluative target
falsified at a counter-parameter `v₀ : Eval`. -/
theorem unified_mother_cannot_entail_target {Eval : Type}
    (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (cfg : UnifiedMotherConfig) (_ : Eval) => UnifiedMotherLaw cfg) ∧
    ¬ ∀ cfg e, UnifiedMotherLaw cfg → target e := by
  let indLaw : UnifiedMotherConfig → Eval → Prop := fun cfg _ => UnifiedMotherLaw cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw unifiedMotherConfigWitness v := unifiedMotherLaw_inhabited
  exact ⟨hInd, hInd.cannot_entail (d := unifiedMotherConfigWitness) (v := v) (v₀ := v₀) hWit hFail⟩

end CFP9AnalyticFrontiers
