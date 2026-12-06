import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.Grammar

/-!
# BipolarOpenTower.Core — Stratified 4-Layer Bipolar Open-System Tower (`L1`, `0` axioms)

AI-written (Row BOT1, 7 December 2026). Pure `0`-axiom, `Init`-only stratified framework
extending `Becoming` without axioms, `propext`, `Classical.choice`, or `Quot.sound`.

Formalizes:
1. **4-Layer Stratified Tower (`CarrierLayer`, `DissipativeLayer`, `InvarianceLayer`,
   `AgencyUnfoldingLayer`, `BipolarTower`):** Unifies concrete carrier instantiation,
   paired-additive open dissipative flux (`Becoming.Kernel.DissipativeOpen.DiscreteDissipative`),
   equivalence quotient/context (`Rel : Becoming.«际» X` / `Becoming.«类» Rel`), and
   bounded local quotient policy vs. unenclosed diagonal unfolding
   (`Becoming.Kernel.Diagonal.Unfolds`).
2. **Downward Forgetful Projections (`toCarrier`, `toDissipative`, `toInvariance`):** Project
   upper layers cleanly down to lower layers while establishing constructive no-global-section
   separation theorems (`carrier_not_determines_dissipative`,
   `dissipative_not_determines_invariance`, `invariance_not_determines_agency`,
   `disembodied_agency_bypasses_mutual_renewal`).
3. **External Stance Boundary (`ExternalStance`, `tower_leaves_external_stance_open`):** Defines
   `ExternalStance := towardOpenness | againstOpenness` strictly outside `BipolarTower` and
   proves non-entailment via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`.

What is not proved and outside this module (`AGENTS.md` Rule 2 limitations): empirical
instantiation on physical, biological, or neural-network weights; eternal safety certification
from finite observations; or derivation of normative stances from dynamical structure.
-/

namespace BipolarOpenTower

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal

/-! ## 1. The 4-Layer Stratified Tower -/

/-- Layer 1: Concrete carrier instantiation for states, controls, observations, and ordered scale. -/
structure CarrierLayer : Type 1 where
  X : Type
  U : Type
  Y : Type
  V : Type
  scale : OrderedScale V
  baseState : X
  baseInput : U

/-- Layer 2: Discrete dissipative open flux over a carrier layer. -/
structure DissipativeLayer : Type 1 where
  carrier : CarrierLayer
  sys : DiscreteDissipative carrier.V carrier.scale carrier.X carrier.U carrier.Y
  Allowed : carrier.X → carrier.U → Prop
  threshold : carrier.V
  baseAllowed : Allowed carrier.baseState carrier.baseInput
  baseBounded : sys.sublevel threshold carrier.baseState

/-- Paired-additive neutrality predicate on a dissipative layer (`inRate ≤ outRate`). -/
def DissipativeLayer.IsNeutral (D : DissipativeLayer) : Prop :=
  ∀ x u, D.Allowed x u →
    D.carrier.scale.le (D.sys.inRate u (D.sys.out x u)) (D.sys.outRate u (D.sys.out x u))

/-- Sublevel modal closure under allowed transitions on a dissipative layer. -/
def DissipativeLayer.IsSublevelClosed (D : DissipativeLayer) : Prop :=
  Closed (D.sys.allowedStepRel D.Allowed) (D.sys.sublevel D.threshold)

/-- Neutrality and right-cancellation close the storage sublevel under allowed steps. -/
theorem DissipativeLayer.neutral_closes_sublevel (D : DissipativeLayer)
    (hCancel : RightCancellative D.carrier.scale) (hNeu : D.IsNeutral) :
    D.IsSublevelClosed :=
  neutral_pair_invariant D.sys D.threshold hCancel hNeu

/-- Layer 3: Equivalence quotient and contextual invariance structure over a dissipative layer. -/
structure InvarianceLayer : Type 1 where
  dissipative : DissipativeLayer
  Rel : Becoming.«际» dissipative.carrier.X
  relClass : Becoming.«类» Rel
  Q : Type
  proj : dissipative.carrier.X → Q
  rel_kernel : ∀ x y, Rel x y ↔ proj x = proj y
  target : dissipative.carrier.X → Prop

/-- Whether the target predicate is exactly readable from the quotient `Q`. -/
def InvarianceLayer.HasExactTargetReadout (I : InvarianceLayer) : Prop :=
  ∃ d : I.Q → Prop, ∀ x, I.target x ↔ d (I.proj x)

/-- Exact quotient readability is equivalent to `Rel`-fiber agreement (`Modal.reads_off_iff_fibers`). -/
theorem InvarianceLayer.exactReadout_iff_rel_respects (I : InvarianceLayer) :
    I.HasExactTargetReadout ↔ ∀ x y, I.Rel x y → (I.target x ↔ I.target y) :=
  (reads_off_iff_fibers I.proj I.target).trans
    ⟨fun h x y hRel => h x y ((I.rel_kernel x y).mp hRel),
     fun h x y hProj => h x y ((I.rel_kernel x y).mpr hProj)⟩

/-- Constancy (`Becoming.«有常»`) of the equivalence class under allowed transitions is equivalent
to coarse-net closure (`Becoming.«闭合当且仅当有常»`). -/
theorem InvarianceLayer.constancy_iff_coarse_closed (I : InvarianceLayer) :
    Becoming.«有常» (I.dissipative.sys.allowedStepRel I.dissipative.Allowed) I.Rel ↔
      Becoming.«则»
        (Becoming.«而» (Becoming.«而» I.Rel (I.dissipative.sys.allowedStepRel I.dissipative.Allowed)) I.Rel)
        (Becoming.«而» (I.dissipative.sys.allowedStepRel I.dissipative.Allowed) I.Rel) :=
  Becoming.«闭合当且仅当有常» (I.dissipative.sys.allowedStepRel I.dissipative.Allowed) I.relClass

/-- Layer 4: Bounded local readout policy over quotient `Q` paired with unenclosed diagonal unfolding. -/
structure AgencyUnfoldingLayer : Type 1 where
  invariance : InvarianceLayer
  A : Type
  B : Type
  same : B → B → Prop
  shift : B → B
  shiftMoves : Moves same shift
  family : Nat → A → A → B
  unfolds : Unfolds same shift family
  localStage : Nat
  policy : invariance.Q → invariance.dissipative.carrier.U

/-- Stratified 4-layer bipolar open-system tower. -/
structure BipolarTower : Type 1 where
  agency : AgencyUnfoldingLayer

/-! ## 2. Downward Forgetful Projections & Core Tower Properties -/

/-- Forgetful projection from `BipolarTower` to `InvarianceLayer`. -/
abbrev BipolarTower.toInvariance (T : BipolarTower) : InvarianceLayer :=
  T.agency.invariance

/-- Forgetful projection from `BipolarTower` to `DissipativeLayer`. -/
abbrev BipolarTower.toDissipative (T : BipolarTower) : DissipativeLayer :=
  T.toInvariance.dissipative

/-- Forgetful projection from `BipolarTower` to `CarrierLayer`. -/
abbrev BipolarTower.toCarrier (T : BipolarTower) : CarrierLayer :=
  T.toDissipative.carrier

/-- Package-level alias for downward projection to `InvarianceLayer`. -/
abbrev toInvariance (T : BipolarTower) : InvarianceLayer :=
  T.toInvariance

/-- Package-level alias for downward projection to `DissipativeLayer`. -/
abbrev toDissipative (T : BipolarTower) : DissipativeLayer :=
  T.toDissipative

/-- Package-level alias for downward projection to `CarrierLayer`. -/
abbrev toCarrier (T : BipolarTower) : CarrierLayer :=
  T.toCarrier

/-- Allowed step relation induced by a `BipolarTower`. -/
def BipolarTower.stepRel (T : BipolarTower) : Becoming.«际» T.toCarrier.X :=
  T.toDissipative.sys.allowedStepRel T.toDissipative.Allowed

/-- Whether a tower's quotient-driven policy always selects an allowed input. -/
def BipolarTower.PolicyPreservesAllowed (T : BipolarTower) : Prop :=
  ∀ x, T.toDissipative.Allowed x (T.agency.policy (T.toInvariance.proj x))

/-- Under neutrality and right-cancellation, a tower's storage sublevel yields `Modal.Gfp`
viability certificates for every guard implied by the sublevel. -/
theorem BipolarTower.gfp_viability_of_neutral (T : BipolarTower)
    (hCancel : RightCancellative T.toCarrier.scale)
    (hNeu : T.toDissipative.IsNeutral)
    {guard : T.toCarrier.X → Prop}
    (hSound : ∀ x, T.toDissipative.sys.sublevel T.toDissipative.threshold x → guard x)
    {x : T.toCarrier.X} (hx : T.toDissipative.sys.sublevel T.toDissipative.threshold x) :
    Gfp (guardBoxOp T.stepRel guard) x ∧
      (∀ x', (∃ us, Trace (T.toDissipative.sys.toProcess T.toDissipative.Allowed) x us x') → guard x') :=
  neutral_pair_gfp_viability T.toDissipative.sys T.toDissipative.threshold hCancel hNeu hSound hx

/-- At every bounded local stage `T.agency.localStage`, the tower's diagonal unfolding leaves its
own gap unsaid, misses future gaps, and never returns to an earlier expressive scope. -/
theorem BipolarTower.unfolding_never_closes (T : BipolarTower) (k : Nat) :
    ¬ Says T.agency.same (T.agency.family T.agency.localStage)
        (gap T.agency.shift (T.agency.family T.agency.localStage)) ∧
    ¬ Says T.agency.same (T.agency.family T.agency.localStage)
        (gap T.agency.shift (T.agency.family (T.agency.localStage + k))) ∧
    ¬ ∀ g, Says T.agency.same (T.agency.family (T.agency.localStage + 1 + k)) g →
        Says T.agency.same (T.agency.family T.agency.localStage) g :=
  ⟨T.agency.unfolds.incomplete T.agency.shiftMoves T.agency.localStage,
   T.agency.unfolds.gap_new T.agency.shiftMoves T.agency.localStage k,
   T.agency.unfolds.never_returns T.agency.shiftMoves T.agency.localStage k⟩

/-! ## 3. Constructive No-Global-Section Separation Theorems -/

/-- Witness carrier on `Nat` for `carrier_not_determines_dissipative`. -/
abbrev natCarrierWitness : CarrierLayer where
  X := Nat
  U := Unit
  Y := Unit
  V := Nat
  scale := natOrderedScale
  baseState := 1
  baseInput := ()

/-- Neutral identity dissipative layer over `natCarrierWitness`. -/
abbrev neutralNatDissipative : DissipativeLayer where
  carrier := natCarrierWitness
  sys := DiscreteDissipative.ofDet (fun x _ => x) (fun _ _ => ()) (fun x => x)
    (fun _ _ => 0) (fun _ _ => 0) (fun x _ => Nat.le_refl (x + 0))
  Allowed := fun _ _ => True
  threshold := 1
  baseAllowed := trivial
  baseBounded := Nat.le_refl 1

/-- Strictly growing (non-neutral) dissipative layer over `natCarrierWitness`. -/
abbrev runawayNatDissipative : DissipativeLayer where
  carrier := natCarrierWitness
  sys := DiscreteDissipative.ofDet (fun x _ => x + 1) (fun _ _ => ()) (fun x => x)
    (fun _ _ => 1) (fun _ _ => 0) (fun x _ => Nat.le_refl ((x + 1) + 0))
  Allowed := fun _ _ => True
  threshold := 1
  baseAllowed := trivial
  baseBounded := Nat.le_refl 1

/-- **Separation 1 (`carrier_not_determines_dissipative`):**
A single `CarrierLayer` admits two `DissipativeLayer` completions with opposite sublevel-closure
behavior, so `toCarrier` has no global section. -/
theorem carrier_not_determines_dissipative :
    ∃ D₁ D₂ : DissipativeLayer,
      D₁.carrier = D₂.carrier ∧ D₁.IsSublevelClosed ∧ ¬ D₂.IsSublevelClosed := by
  have hClosed : neutralNatDissipative.IsSublevelClosed :=
    neutralNatDissipative.neutral_closes_sublevel natOrderedScale_rightCancellative
      (fun _ _ _ => Nat.le_refl 0)
  have hNotClosed : ¬ runawayNatDissipative.IsSublevelClosed := by
    intro hC
    have hTwo : runawayNatDissipative.sys.sublevel 1 2 :=
      hC 1 (Nat.le_refl 1) 2 ⟨(), trivial, rfl⟩
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hTwo)
  exact ⟨neutralNatDissipative, runawayNatDissipative, rfl, hClosed, hNotClosed⟩

/-- Witness carrier on `Bool` for `dissipative_not_determines_invariance`. -/
abbrev boolCarrierWitness : CarrierLayer where
  X := Bool
  U := Unit
  Y := Unit
  V := Nat
  scale := natOrderedScale
  baseState := false
  baseInput := ()

/-- Dissipative layer on `Bool` whose storage separates `false` (`0`) from `true` (`1`). -/
abbrev boolDissipativeWitness : DissipativeLayer where
  carrier := boolCarrierWitness
  sys := DiscreteDissipative.ofDet (fun x _ => x) (fun _ _ => ())
    (fun b => match b with | false => 0 | true => 1)
    (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => Nat.le_refl _)
  Allowed := fun _ _ => True
  threshold := 0
  baseAllowed := trivial
  baseBounded := Nat.le_refl 0

/-- Exact `Eq` quotient over `boolDissipativeWitness`. -/
abbrev exactBoolInvariance : InvarianceLayer where
  dissipative := boolDissipativeWitness
  Rel := Becoming.«静»
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := Bool
  proj := fun b => b
  rel_kernel := fun _ _ => Iff.rfl
  target := boolDissipativeWitness.sys.sublevel boolDissipativeWitness.threshold

/-- Collapsed `Unit` quotient over `boolDissipativeWitness`. -/
abbrev collapsedBoolInvariance : InvarianceLayer where
  dissipative := boolDissipativeWitness
  Rel := Becoming.«一»
  relClass := Becoming.«一为类»
  Q := Unit
  proj := fun _ => ()
  rel_kernel := fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩
  target := boolDissipativeWitness.sys.sublevel boolDissipativeWitness.threshold

/-- **Separation 2 (`dissipative_not_determines_invariance`):**
A single `DissipativeLayer` admits both an exact quotient readout of `sublevel` and a blind
quotient readout (`Modal.reads_off_iff_fibers`), so `toDissipative` has no global section. -/
theorem dissipative_not_determines_invariance :
    ∃ I₁ I₂ : InvarianceLayer,
      I₁.dissipative = I₂.dissipative ∧
      I₁.HasExactTargetReadout ∧
      ¬ I₂.HasExactTargetReadout := by
  have hExact : exactBoolInvariance.HasExactTargetReadout :=
    ⟨exactBoolInvariance.target, fun _ => Iff.rfl⟩
  have hBlind : ¬ collapsedBoolInvariance.HasExactTargetReadout := by
    intro hRead
    have hFib := (collapsedBoolInvariance.exactReadout_iff_rel_respects).mp hRead false true trivial
    exact Nat.not_succ_le_zero 0 (hFib.mp (Nat.le_refl 0))
  exact ⟨exactBoolInvariance, collapsedBoolInvariance, rfl, hExact, hBlind⟩

/-- Carrier with two control inputs (`true` admissible, `false` inadmissible). -/
abbrev gatedCarrierWitness : CarrierLayer where
  X := Nat
  U := Bool
  Y := Unit
  V := Nat
  scale := natOrderedScale
  baseState := 1
  baseInput := true

/-- Dissipative layer permitting only `u = true`. -/
abbrev gatedDissipativeWitness : DissipativeLayer where
  carrier := gatedCarrierWitness
  sys := DiscreteDissipative.ofDet
    (fun x u => match u with | true => x | false => x + 1)
    (fun _ _ => ())
    (fun x => x)
    (fun u _ => match u with | true => 0 | false => 1)
    (fun _ _ => 0)
    (fun x u => match u with
      | true => Nat.le_refl (x + 0)
      | false => Nat.le_refl ((x + 1) + 0))
  Allowed := fun _ u => u = true
  threshold := 1
  baseAllowed := rfl
  baseBounded := Nat.le_refl 1

/-- Invariance layer over `gatedDissipativeWitness`. -/
abbrev gatedInvarianceWitness : InvarianceLayer where
  dissipative := gatedDissipativeWitness
  Rel := Becoming.«静»
  relClass := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  Q := Nat
  proj := fun x => x
  rel_kernel := fun _ _ => Iff.rfl
  target := gatedDissipativeWitness.sys.sublevel gatedDissipativeWitness.threshold

/-- Tower whose policy selects admissible control `true`. -/
abbrev admissiblePolicyTower : BipolarTower where
  agency :=
    { invariance := gatedInvarianceWitness
      A := Nat
      B := Bool
      same := Eq
      shift := fun b => !b
      shiftMoves := flip_moves
      family := unfolding
      unfolds := unfolding_unfolds
      localStage := 0
      policy := fun _ => true }

/-- Tower sharing the exact same `InvarianceLayer` whose policy selects inadmissible control `false`. -/
abbrev defectPolicyTower : BipolarTower where
  agency :=
    { invariance := gatedInvarianceWitness
      A := Nat
      B := Bool
      same := Eq
      shift := fun b => !b
      shiftMoves := flip_moves
      family := unfolding
      unfolds := unfolding_unfolds
      localStage := 0
      policy := fun _ => false }

/-- **Separation 3 (`invariance_not_determines_agency`):**
A single `InvarianceLayer` admits two `BipolarTower` completions whose local policies diverge
on admissibility, so `toInvariance` has no global section. -/
theorem invariance_not_determines_agency :
    ∃ T₁ T₂ : BipolarTower,
      T₁.toInvariance = T₂.toInvariance ∧
      T₁.PolicyPreservesAllowed ∧
      ¬ T₂.PolicyPreservesAllowed := by
  have hAdm : admissiblePolicyTower.PolicyPreservesAllowed := fun _ => rfl
  have hDef : ¬ defectPolicyTower.PolicyPreservesAllowed := by
    intro h
    exact Bool.noConfusion (h 1)
  exact ⟨admissiblePolicyTower, defectPolicyTower, rfl, hAdm, hDef⟩

/-- Disembodied tower with active diagonal unfolding yet collapsed class (`Becoming.«一»`)
and strictly non-neutral runaway dissipation. -/
abbrev disembodiedTowerWitness : BipolarTower where
  agency :=
    { invariance :=
        { dissipative := runawayNatDissipative
          Rel := Becoming.«一»
          relClass := Becoming.«一为类»
          Q := Unit
          proj := fun _ => ()
          rel_kernel := fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩
          target := runawayNatDissipative.sys.sublevel runawayNatDissipative.threshold }
      A := Nat
      B := Bool
      same := Eq
      shift := fun b => !b
      shiftMoves := flip_moves
      family := unfolding
      unfolds := unfolding_unfolds
      localStage := 0
      policy := fun _ => () }

/-- **Disembodied Agency Separation (`disembodied_agency_bypasses_mutual_renewal`):**
Active diagonal unfolding (`Unfolds`) on an internal agency layer does not prevent dissipative
neutrality failure or loss of relational renewal (`Becoming.«生生»` fails and `Becoming.«息»` holds). -/
theorem disembodied_agency_bypasses_mutual_renewal :
    ∃ T : BipolarTower,
      Unfolds T.agency.same T.agency.shift T.agency.family ∧
      ¬ T.toDissipative.IsNeutral ∧
      ¬ Becoming.«生生» T.stepRel T.toInvariance.Rel T.toCarrier.baseState := by
  have hUnf : Unfolds disembodiedTowerWitness.agency.same
      disembodiedTowerWitness.agency.shift disembodiedTowerWitness.agency.family :=
    disembodiedTowerWitness.agency.unfolds
  have hNotNeu : ¬ disembodiedTowerWitness.toDissipative.IsNeutral := by
    intro hNeu
    exact Nat.not_succ_le_zero 0 (hNeu 1 () trivial)
  have hNoRenewal : ¬ Becoming.«生生» disembodiedTowerWitness.stepRel
      disembodiedTowerWitness.toInvariance.Rel disembodiedTowerWitness.toCarrier.baseState :=
    Becoming.«一之下无生生» disembodiedTowerWitness.stepRel 1
  exact ⟨disembodiedTowerWitness, hUnf, hNotNeu, hNoRenewal⟩

/-! ## 4. External Normative Stance Outside `BipolarTower` -/

/-- Normative stance defined strictly outside `BipolarTower`. -/
inductive ExternalStance : Type where
  | towardOpenness : ExternalStance
  | againstOpenness : ExternalStance

/-- Constructive open tower witness realizing neutrality, exact readout, admissible policy,
and unenclosed diagonal unfolding simultaneously. -/
abbrev canonicalOpenTower : BipolarTower where
  agency :=
    { invariance := gatedInvarianceWitness
      A := Nat
      B := Bool
      same := Eq
      shift := fun b => !b
      shiftMoves := flip_moves
      family := unfolding
      unfolds := unfolding_unfolds
      localStage := 1
      policy := fun _ => true }

/-- **External Stance Openness (`tower_leaves_external_stance_open`):**
Any dynamical or structural predicate `P : BipolarTower → Prop` satisfied by some tower `T₀`
is parameter-independent of `ExternalStance` and therefore cannot entail
`ExternalStance.towardOpenness` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem tower_leaves_external_stance_open (P : BipolarTower → Prop) {T₀ : BipolarTower}
    (hT₀ : P T₀) :
    ¬ (∀ (T : BipolarTower) (s : ExternalStance), P T → s = ExternalStance.towardOpenness) :=
  ParamIndep.cannot_entail
    (D := BipolarTower) (V := ExternalStance)
    (law := fun T (_ : ExternalStance) => P T)
    (paramIndep_of_dynamics P)
    (Target := fun s => s = ExternalStance.towardOpenness)
    (d := T₀) (v := ExternalStance.towardOpenness) (v₀ := ExternalStance.againstOpenness)
    hT₀ (fun hEq => ExternalStance.noConfusion hEq)

end BipolarOpenTower
