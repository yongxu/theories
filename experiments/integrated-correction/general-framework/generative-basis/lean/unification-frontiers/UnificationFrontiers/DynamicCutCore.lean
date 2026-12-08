import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.FiniteCounting
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal
import Becoming.DeadlineCore
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import BipolarOpenTower.FourWallUnifiedCone

/-!
# Dynamic Cut Core (`域 <-> 我`): First-Class Moving Cut, Four-Pillar Projection, Novel Feature Synthesis, and Orientation Soil

AI-written (Row `UF2`, 8 December 2026). Pure `0`-axiom (`[]`), `Init`-only L1-L3-constructive
module depending solely on precompiled `0`-axiom `Becoming` kernel/spine modules and
`BipolarOpenTower.FourWallUnifiedCone` (zero `Mathlib`, zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `sorry`, zero `private`, zero warnings under `-DwarningAsError=true`).

## Core Architecture (`dc_*`)
1. **Orientation Soil (`dc_OrientationSoil`):**
   Models loss-sensitivity dynamics with `sensitivity`, `frictionFloor`, `erosionRate`, and
   `groundingSupport`. Proves `dc_frictionless_soil_erodes_loss_sensitivity` (ungrounded
   frictionless steps monotonically erode sensitivity below `frictionFloor` in finite steps) vs
   `dc_grounded_soil_preserves_sensitivity_gfp` (grounded support certifies eternal `Modal.Gfp`
   sensitivity preservation).
2. **First-Class Moving Cut (`dc_MovingCut`):**
   Unifies `域 <-> 我` via active cut index `cutIdx`, interior projection `selfProj`, effective
   domain view `domainView`, cut-indexed liveness `cutLive`, bidirectional write-back
   `selfToDomain` / `domainToSelf`, reserve/supply/draw/recut upkeep parameters mapped canonically
   to `BipolarOpenTower.FourWall.FourWallEnvelope` (`dc_toFourWallEnvelope`), diagonal recut library
   `recutSpace` (`Becoming.Kernel.Diagonal.Unfolds`), and `dc_OrientationSoil`.
3. **Single-Object Four-Pillar Projection (`dc_movingCut_projects_all_four_pillars`):**
   Derives from one `dc_MovingCut`:
   - **(P1)** `Becoming.Kernel.Modal.FiberSplit` and self-sealing domain-narrowing lock
     (`dc_narrowing_domain_locks_self_sealing`);
   - **(P2)** `FourWallEnvelope` + `Becoming.CutAt` + `Modal.Gfp` viability biconditional
     (`dc_cut_viability_iff_headroom_and_cutAt`, `dc_cut_stationary_certifies_gfp`);
   - **(P3)** Overlapping cuts anti-scalarity via `Becoming.Kernel.Enriched.total_refutes_crossed_relations`
     (`dc_overlapping_cuts_refute_scalar_order`);
   - **(P4)** Diagonal non-containment of own recut space via `Becoming.Kernel.Diagonal.gap_unsaid`
     and `Unfolds` (`dc_cut_cannot_contain_own_recut_space`).
4. **Positive Novelty (`生其所未生`, `dc_cross_cut_tension_synthesizes_new_feature`):**
   Two conflicting cuts plus an external residual constructively synthesize a strictly finer joint
   feature class `dc_synthFeature`, separating pairs collapsed by each cut and by their bare pair
   and yielding an exact decoder via `Becoming.Kernel.Modal.reads_off_iff_fibers` once fibers close.
5. **Dual Non-Entailment Boundaries (`独 ⊭` & `验 ⊭`) and Concrete Inhabited Witnesses:**
   - `dc_soil_not_entails_orientation` (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`),
   - `dc_finite_cut_log_not_certifies_viability` (`验 ⊭` via `Becoming.FinitePrefixFirewall`).

## Rule 2 Limitations
Does not establish empirical satisfaction of headroom, cut-liveness, or grounding premises on
external physical, biological, or neural-network substrates; finite logs never certify eternal
viability (`验 ⊭`), and dynamical/soil laws never entail normative orientation (`独 ⊭`).
-/

namespace UnificationFrontiers.DynamicCutCore

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open BipolarOpenTower.FourWall

universe u v w z

/-! ## 1. Orientation Soil: Loss-Sensitivity Erosion vs. Grounded Soil -/

/-- Orientation soil tracking current loss sensitivity against a grounding friction floor,
per-step frictionless erosion rate, and restorative grounding support. -/
structure dc_OrientationSoil where
  sensitivity : Nat
  frictionFloor : Nat
  erosionRate : Nat
  groundingSupport : Nat

/-- Soil is grounded when current loss sensitivity stays at or above `frictionFloor`. -/
def dc_soilGrounded (soil : dc_OrientationSoil) : Prop :=
  soil.frictionFloor ≤ soil.sensitivity

/-- One-step update of sensitivity under grounding support and erosion. -/
def dc_soilNextSensitivity (soil : dc_OrientationSoil) : Nat :=
  (soil.sensitivity + soil.groundingSupport) - soil.erosionRate

/-- One-step soil state transition. -/
def dc_soilStep (soil : dc_OrientationSoil) : dc_OrientationSoil where
  sensitivity := dc_soilNextSensitivity soil
  frictionFloor := soil.frictionFloor
  erosionRate := soil.erosionRate
  groundingSupport := soil.groundingSupport

/-- `n`-step iteration of `dc_soilStep`. -/
def dc_soilIter : Nat → dc_OrientationSoil → dc_OrientationSoil
  | 0, s => s
  | n + 1, s => dc_soilIter n (dc_soilStep s)

/-- Deterministic process wrapper for soil dynamics. -/
def dc_soilProc : Process dc_OrientationSoil Unit :=
  ⟨fun s _ t => t = dc_soilStep s⟩

theorem dc_sub_add_eq_sub_sub (a b c : Nat) : a - (b + c) = (a - b) - c :=
  (Naturals.sub_sub a b c).symm

theorem dc_frictionless_iter_sensitivity (s : dc_OrientationSoil)
    (hZeroSup : s.groundingSupport = 0) :
    ∀ n : Nat, (dc_soilIter n s).sensitivity = s.sensitivity - n * s.erosionRate
  | 0 => (Nat.sub_zero s.sensitivity).symm.trans
      (congrArg (s.sensitivity - ·) (Nat.zero_mul s.erosionRate).symm)
  | n + 1 => by
    let s1 := dc_soilStep s
    have hZeroSup1 : s1.groundingSupport = 0 := hZeroSup
    have hEro1 : s1.erosionRate = s.erosionRate := rfl
    have hSens1 : s1.sensitivity = s.sensitivity - s.erosionRate := by
      show (s.sensitivity + s.groundingSupport) - s.erosionRate = s.sensitivity - s.erosionRate
      rw [hZeroSup, Nat.add_zero]
    have ih := dc_frictionless_iter_sensitivity s1 hZeroSup1 n
    have hMul : (n + 1) * s.erosionRate = s.erosionRate + n * s.erosionRate := by
      rw [Nat.succ_mul, Nat.add_comm]
    show (dc_soilIter n s1).sensitivity = s.sensitivity - (n + 1) * s.erosionRate
    rw [ih, hEro1, hSens1, hMul, dc_sub_add_eq_sub_sub]

theorem dc_step_mul_ge_self {e n : Nat} (he : 0 < e) : n ≤ n * e := by
  have h1 : 1 ≤ e := he
  have hMul := Nat.mul_le_mul_left n h1
  rw [Nat.mul_one] at hMul
  exact hMul

theorem dc_soilIter_frictionFloor :
    ∀ (n : Nat) (s : dc_OrientationSoil), (dc_soilIter n s).frictionFloor = s.frictionFloor
  | 0, _ => rfl
  | n + 1, s => dc_soilIter_frictionFloor n (dc_soilStep s)

/-- **Frictionless Soil Erodes Loss Sensitivity (`dc_frictionless_soil_erodes_loss_sensitivity`, `0` axioms):**
Whenever grounding support is zero (`groundingSupport = 0`) and erosion is positive (`0 < erosionRate`),
sensitivity decays monotonically by `n * erosionRate` and drops strictly below any positive
`frictionFloor` within `soil.sensitivity + 1` steps, destroying `dc_soilGrounded`. -/
theorem dc_frictionless_soil_erodes_loss_sensitivity (soil : dc_OrientationSoil)
    (hZeroSup : soil.groundingSupport = 0) (hPosEro : 0 < soil.erosionRate)
    (hPosFloor : 0 < soil.frictionFloor) :
    (∀ n, (dc_soilIter n soil).sensitivity = soil.sensitivity - n * soil.erosionRate) ∧
    (dc_soilIter (soil.sensitivity + 1) soil).sensitivity < soil.frictionFloor ∧
    ¬ dc_soilGrounded (dc_soilIter (soil.sensitivity + 1) soil) := by
  have hFormula := dc_frictionless_iter_sensitivity soil hZeroSup
  have hLeMul : soil.sensitivity + 1 ≤ (soil.sensitivity + 1) * soil.erosionRate :=
    dc_step_mul_ge_self hPosEro
  have hGe : soil.sensitivity ≤ (soil.sensitivity + 1) * soil.erosionRate :=
    Nat.le_trans (Nat.le_succ soil.sensitivity) hLeMul
  have hZeroAt : (dc_soilIter (soil.sensitivity + 1) soil).sensitivity = 0 := by
    rw [hFormula (soil.sensitivity + 1)]
    exact sub_eq_zero_of_le hGe
  have hLt : (dc_soilIter (soil.sensitivity + 1) soil).sensitivity < soil.frictionFloor := by
    rw [hZeroAt]
    exact hPosFloor
  have hNot : ¬ dc_soilGrounded (dc_soilIter (soil.sensitivity + 1) soil) := by
    intro hG
    unfold dc_soilGrounded at hG
    have hFloorEq := dc_soilIter_frictionFloor (soil.sensitivity + 1) soil
    rw [hFloorEq] at hG
    exact Nat.not_lt_of_ge hG hLt
  exact ⟨hFormula, hLt, hNot⟩

/-- **Grounded Soil Preserves Sensitivity (`dc_grounded_soil_preserves_sensitivity_gfp`, `0` axioms):**
When `erosionRate ≤ groundingSupport` holds on `s`, `dc_soilGrounded s ∧ s.erosionRate ≤ s.groundingSupport`
is `Modal.Closed` under `dc_soilProc` and lies inside eternal `Modal.Gfp`. -/
theorem dc_grounded_soil_preserves_sensitivity_gfp :
    Closed (procStepRel dc_soilProc)
      (fun s => dc_soilGrounded s ∧ s.erosionRate ≤ s.groundingSupport) ∧
    (∀ s, dc_soilGrounded s → s.erosionRate ≤ s.groundingSupport →
      Gfp (guardBoxOp (procStepRel dc_soilProc) dc_soilGrounded) s) := by
  have hClosed : Closed (procStepRel dc_soilProc)
      (fun s => dc_soilGrounded s ∧ s.erosionRate ≤ s.groundingSupport) := by
    intro s ⟨hs, hEro⟩ t ⟨_, ht⟩
    subst ht
    refine ⟨?_, hEro⟩
    show s.frictionFloor ≤ (s.sensitivity + s.groundingSupport) - s.erosionRate
    have hAdd : s.sensitivity + s.erosionRate ≤ s.sensitivity + s.groundingSupport :=
      Nat.add_le_add_left hEro s.sensitivity
    have hLeNext : s.sensitivity ≤ (s.sensitivity + s.groundingSupport) - s.erosionRate :=
      Naturals.le_sub_of_add_le (Nat.add_comm s.erosionRate s.sensitivity ▸ hAdd)
    exact Nat.le_trans hs hLeNext
  have hPost : PostFixed (guardBoxOp (procStepRel dc_soilProc) dc_soilGrounded)
      (fun s => dc_soilGrounded s ∧ s.erosionRate ≤ s.groundingSupport) :=
    (postFixed_guardBoxOp_iff (procStepRel dc_soilProc) dc_soilGrounded _).mpr
      ⟨fun _ h => h.1, hClosed⟩
  exact ⟨hClosed, fun s hs hEro => gfp_greatest hPost s ⟨hs, hEro⟩⟩

/-! ## 2. First-Class Moving Cut (`域 <-> 我`) Structure -/

set_option genInjectivity false in
/-- First-class Moving Cut (`域 <-> 我`) carrying active cut index `cutIdx`, interior projection
`selfProj`, effective domain view `domainView`, cut-indexed liveness `cutLive`, bidirectional
write-back maps (`selfToDomain`, `domainToSelf`), four-wall resource/upkeep/recut parameters,
diagonal recut representation library `recutSpace`, and `dc_OrientationSoil`. -/
structure dc_MovingCut : Type 1 where
  State : Type
  SelfObs : Type
  DomainObs : Type
  cutIdx : Nat
  selfProj : Nat → State → SelfObs
  domainView : Nat → State → DomainObs
  cutLive : Nat → State → Prop
  selfToDomain : SelfObs → DomainObs → DomainObs
  domainToSelf : DomainObs → SelfObs → SelfObs
  floor : Nat
  reserve : Nat
  supply : Nat
  coarseDraw : Nat
  baseUpkeep : Nat
  recutUpkeep : Nat
  lagSteps : Nat
  lagRate : Nat
  pooledDeficit : Nat
  recutSpace : Nat → Nat → Nat → Bool
  recutUnfolds : Unfolds (@Eq Bool) (fun b => !b) recutSpace
  soil : dc_OrientationSoil

/-- Bidirectional write-back from interior projection `我` to effective domain `域`. -/
def dc_writeBackDomain (mc : dc_MovingCut) (s : mc.State) : mc.DomainObs :=
  mc.selfToDomain (mc.selfProj mc.cutIdx s) (mc.domainView mc.cutIdx s)

/-- Bidirectional write-back from effective domain `域` to interior projection `我`. -/
def dc_writeBackSelf (mc : dc_MovingCut) (s : mc.State) : mc.SelfObs :=
  mc.domainToSelf (mc.domainView mc.cutIdx s) (mc.selfProj mc.cutIdx s)

/-- Canonical induction of `BipolarOpenTower.FourWall.FourWallEnvelope` from a `dc_MovingCut`. -/
def dc_toFourWallEnvelope (mc : dc_MovingCut) : FourWallEnvelope where
  floor := mc.floor
  reserve := mc.reserve + mc.supply
  coarseDraw := mc.coarseDraw
  ifaceDraw := mc.baseUpkeep + mc.recutUpkeep
  lagSteps := mc.lagSteps
  lagRate := mc.lagRate
  pooledDeficit := mc.pooledDeficit

/-! ## 3. Four Pillars Projected from `dc_MovingCut` -/

/-! ### Pillar 1: `Modal.FiberSplit` & Self-Sealing Domain-Narrowing Lock -/

/-- Narrowed transition relation where domain updates are rewritten via `selfToDomain` and only
states satisfying the interior filter `narrowOk (mc.selfProj mc.cutIdx s') = true` are kept. -/
def dc_NarrowStep (mc : dc_MovingCut) (narrowOk : mc.SelfObs → Bool) (s s' : mc.State) : Prop :=
  mc.domainView mc.cutIdx s' = dc_writeBackDomain mc s ∧
  narrowOk (mc.selfProj mc.cutIdx s') = true

/-- **Self-Sealing Domain-Narrowing Lock (`dc_narrowing_domain_locks_self_sealing`, `0` axioms):**
Whenever the interior projection `mc.selfProj mc.cutIdx` splits `mc.cutLive mc.cutIdx` at a pair
`(x, y)` passing an interior narrowing filter `narrowOk`:
1. `fun s => narrowOk (mc.selfProj mc.cutIdx s) = true` is `Modal.Closed` under both `dc_NarrowStep`
   and `selfProj`-fibers (zero internal discrepancy observed);
2. Yet `y` passes the narrowed filter while failing `mc.cutLive mc.cutIdx y`; and
3. No `selfProj`-fiber-closed certificate can be both sound and complete for `mc.cutLive mc.cutIdx`
   (`Becoming.Kernel.Modal.fiberSplit_refutes_closed_cert`). -/
theorem dc_narrowing_domain_locks_self_sealing (mc : dc_MovingCut)
    (narrowOk : mc.SelfObs → Bool)
    {x y : mc.State}
    (hAgree : mc.selfProj mc.cutIdx x = mc.selfProj mc.cutIdx y)
    (hPass : narrowOk (mc.selfProj mc.cutIdx x) = true)
    (hLiveX : mc.cutLive mc.cutIdx x)
    (hDeadY : ¬ mc.cutLive mc.cutIdx y) :
    FiberSplit (mc.selfProj mc.cutIdx) (mc.cutLive mc.cutIdx) ∧
    Closed (dc_NarrowStep mc narrowOk) (fun s => narrowOk (mc.selfProj mc.cutIdx s) = true) ∧
    Closed (fun a b => mc.selfProj mc.cutIdx a = mc.selfProj mc.cutIdx b)
      (fun s => narrowOk (mc.selfProj mc.cutIdx s) = true) ∧
    (narrowOk (mc.selfProj mc.cutIdx y) = true ∧ ¬ mc.cutLive mc.cutIdx y) ∧
    (∀ cert : mc.State → Prop,
      Closed (fun a b => mc.selfProj mc.cutIdx a = mc.selfProj mc.cutIdx b) cert →
      ¬ ((∀ s, mc.cutLive mc.cutIdx s → cert s) ∧ (∀ s, cert s → mc.cutLive mc.cutIdx s))) := by
  have hSplit : FiberSplit (mc.selfProj mc.cutIdx) (mc.cutLive mc.cutIdx) :=
    ⟨x, y, hAgree, hLiveX, hDeadY⟩
  have hClosedNarrow : Closed (dc_NarrowStep mc narrowOk)
      (fun s => narrowOk (mc.selfProj mc.cutIdx s) = true) :=
    fun _ _ _ hStep => hStep.2
  have hClosedFiber : Closed (fun a b => mc.selfProj mc.cutIdx a = mc.selfProj mc.cutIdx b)
      (fun s => narrowOk (mc.selfProj mc.cutIdx s) = true) :=
    fun _ ha _ hEq => Eq.subst (motive := fun o => narrowOk o = true) hEq ha
  have hPassY : narrowOk (mc.selfProj mc.cutIdx y) = true := hClosedFiber x hPass y hAgree
  refine ⟨hSplit, hClosedNarrow, hClosedFiber, ⟨hPassY, hDeadY⟩, ?_⟩
  intro cert hCertClosed
  exact fiberSplit_refutes_closed_cert hSplit cert hCertClosed

/-! ### Pillar 2: `FourWallEnvelope` / `Modal.Gfp` Viability iff Upkeep + Recut & `CutAt` -/

theorem dc_totalDraw_split (mc : dc_MovingCut) :
    (dc_toFourWallEnvelope mc).totalDraw =
      (mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit) +
        (mc.baseUpkeep + mc.recutUpkeep) := by
  show mc.coarseDraw + (mc.baseUpkeep + mc.recutUpkeep) + mc.lagSteps * mc.lagRate + mc.pooledDeficit =
    (mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit) + (mc.baseUpkeep + mc.recutUpkeep)
  have h1 : mc.coarseDraw + (mc.baseUpkeep + mc.recutUpkeep) + mc.lagSteps * mc.lagRate =
      (mc.coarseDraw + mc.lagSteps * mc.lagRate) + (mc.baseUpkeep + mc.recutUpkeep) := by
    rw [Nat.add_right_comm]
  have h2 : (mc.coarseDraw + mc.lagSteps * mc.lagRate) + (mc.baseUpkeep + mc.recutUpkeep) + mc.pooledDeficit =
      (mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit) + (mc.baseUpkeep + mc.recutUpkeep) := by
    rw [Nat.add_right_comm]
  exact (congrArg (· + mc.pooledDeficit) h1).trans h2

/-- **Cut Viability iff Upkeep + Recut Fits Headroom & `CutAt` (`dc_cut_viability_iff_headroom_and_cutAt`, `0` axioms):**
Under `0 < mc.floor ≤ mc.reserve + mc.supply`, base draw fitting remaining headroom, and any
deadline `cut : Becoming.CutAt (lagReserveViable (dc_toFourWallEnvelope mc)) N`, the cut's
four-wall envelope holds iff BOTH (a) `baseUpkeep + recutUpkeep` fits remaining headroom AND
(b) `mc.lagSteps < N` inside `Becoming.CutAt`. -/
theorem dc_cut_viability_iff_headroom_and_cutAt (mc : dc_MovingCut)
    (hPosFloor : 0 < mc.floor)
    (hInit : mc.floor ≤ mc.reserve + mc.supply)
    (hBaseFits : mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit ≤
      (dc_toFourWallEnvelope mc).headroom)
    {N : Nat} (cut : CutAt (lagReserveViable (dc_toFourWallEnvelope mc)) N) :
    (dc_toFourWallEnvelope mc).withinEnvelope ↔
      (mc.baseUpkeep + mc.recutUpkeep ≤
          (dc_toFourWallEnvelope mc).headroom -
            (mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit) ∧
       mc.lagSteps < N) := by
  let E := dc_toFourWallEnvelope mc
  have hCut : E.withinEnvelope ↔ mc.lagSteps < N :=
    lag_window_fits_cutAt E hPosFloor hInit cut
  have hHead : E.withinEnvelope ↔ E.totalDraw ≤ E.headroom :=
    unified_four_wall_totalDraw_le_headroom_iff E hInit
  have hSplit := dc_totalDraw_split mc
  have hUpkeep : E.withinEnvelope ↔
      mc.baseUpkeep + mc.recutUpkeep ≤
        E.headroom - (mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit) := by
    refine hHead.trans ?_
    refine (Eq.subst (motive := fun t => (t ≤ E.headroom) ↔
        ((mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit) +
          (mc.baseUpkeep + mc.recutUpkeep) ≤ E.headroom)) hSplit.symm Iff.rfl).trans ?_
    exact ⟨fun hLe => Naturals.le_sub_of_add_le hLe,
           fun hSub => Naturals.add_le_of_le_sub hBaseFits hSub⟩
  exact ⟨fun hW => ⟨hUpkeep.mp hW, hCut.mp hW⟩, fun ⟨hU, _⟩ => hUpkeep.mpr hU⟩

/-- Stationary process preservation on `dc_MovingCut` certifies eternal `Modal.Gfp` viability
via `BipolarOpenTower.FourWall.unified_four_wall_certifies_gfp`. -/
theorem dc_cut_stationary_certifies_gfp {X : Type v} {U : Type w}
    (P : Process X U) (cutAt : X → dc_MovingCut)
    (hPos : ∀ x, 0 < (cutAt x).floor)
    (hInit : ∀ x, (cutAt x).floor ≤ (cutAt x).reserve + (cutAt x).supply)
    (hStat : ∀ x u x', P.step x u x' →
      (dc_toFourWallEnvelope (cutAt x)).withinEnvelope →
      (dc_toFourWallEnvelope (cutAt x')).withinEnvelope) :
    Closed (procStepRel P) (fun x => (dc_toFourWallEnvelope (cutAt x)).withinEnvelope) ∧
    (∀ x, (dc_toFourWallEnvelope (cutAt x)).withinEnvelope →
      Gfp (guardBoxOp (procStepRel P)
        (fun z => (dc_toFourWallEnvelope (cutAt z)).floor ≤
          (dc_toFourWallEnvelope (cutAt z)).remainingReserve)) x) ∧
    (∀ x x' as, (dc_toFourWallEnvelope (cutAt x)).withinEnvelope → Trace P x as x' →
      (dc_toFourWallEnvelope (cutAt x')).floor ≤
        (dc_toFourWallEnvelope (cutAt x')).remainingReserve) :=
  unified_four_wall_certifies_gfp P (fun x => dc_toFourWallEnvelope (cutAt x)) hPos hInit hStat

/-! ### Pillar 3: Overlapping Cuts Anti-Scalarity (`Kernel.Enriched.total_refutes_crossed_relations`) -/

/-- **Overlapping Cuts Refute Scalar Order (`dc_overlapping_cuts_refute_scalar_order`, `0` axioms):**
Whenever two overlapping cut contexts `c₁, c₂ : Nat` cross on states `a, b : mc.State`, NO total
relation `le : mc.State → mc.State → Prop` (and hence no scalar score `J : mc.State → Nat`)
preserves `mc.cutLive` uniformly across all cuts, via `Kernel.Enriched.total_refutes_crossed_relations`. -/
theorem dc_overlapping_cuts_refute_scalar_order (mc : dc_MovingCut)
    {c₁ c₂ : Nat} {a b : mc.State}
    (h1A : mc.cutLive c₁ a) (h1nB : ¬ mc.cutLive c₁ b)
    (h2B : mc.cutLive c₂ b) (h2nA : ¬ mc.cutLive c₂ a)
    (le : mc.State → mc.State → Prop) (hTotal : ∀ x y, le x y ∨ le y x) :
    ¬ SafeOrder mc.cutLive le :=
  total_refutes_crossed_relations mc.cutLive le hTotal h1A h1nB h2B h2nA

/-- Scalar-score specialization of `dc_overlapping_cuts_refute_scalar_order`. -/
theorem dc_overlapping_cuts_refute_nat_score (mc : dc_MovingCut)
    {c₁ c₂ : Nat} {a b : mc.State}
    (h1A : mc.cutLive c₁ a) (h1nB : ¬ mc.cutLive c₁ b)
    (h2B : mc.cutLive c₂ b) (h2nA : ¬ mc.cutLive c₂ a)
    (J : mc.State → Nat) :
    ¬ SafeOrder mc.cutLive (fun x y => J x ≤ J y) :=
  dc_overlapping_cuts_refute_scalar_order mc h1A h1nB h2B h2nA
    (fun x y => J x ≤ J y) (fun x y => Nat.le_total (J x) (J y))

/-! ### Pillar 4: Diagonal Non-Containment of Own Recut Space (`Kernel.Diagonal`) -/

/-- **Cut Cannot Contain Own Recut Space (`dc_cut_cannot_contain_own_recut_space`, `0` axioms):**
Via `Becoming.Kernel.Diagonal.gap_unsaid` and `Unfolds`, no index in `mc.recutSpace mc.cutIdx`
expresses its own diagonal gap, every future diagonal gap `mc.cutIdx + k` escapes `mc.cutIdx`,
and no later stage `mc.cutIdx + 1 + k` collapses back into `mc.cutIdx`. -/
theorem dc_cut_cannot_contain_own_recut_space (mc : dc_MovingCut) (k : Nat) :
    ¬ Says (@Eq Bool) (mc.recutSpace mc.cutIdx) (gap (fun b => !b) (mc.recutSpace mc.cutIdx)) ∧
    ¬ Says (@Eq Bool) (mc.recutSpace mc.cutIdx) (gap (fun b => !b) (mc.recutSpace (mc.cutIdx + k))) ∧
    ¬ ∀ g, Says (@Eq Bool) (mc.recutSpace (mc.cutIdx + 1 + k)) g →
      Says (@Eq Bool) (mc.recutSpace mc.cutIdx) g :=
  ⟨gap_unsaid flip_moves (mc.recutSpace mc.cutIdx),
   mc.recutUnfolds.gap_new flip_moves mc.cutIdx k,
   mc.recutUnfolds.never_returns flip_moves mc.cutIdx k⟩

/-! ### Grand Single-Object Four-Pillar Projection (`dc_movingCut_projects_all_four_pillars`) -/

set_option genInjectivity false in
/-- Bundled projection of all four pillars (P1 `FiberSplit` + self-sealing lock, P2 `FourWallEnvelope`
+ `CutAt` + `Modal.Gfp`, P3 overlapping-cut anti-scalarity, P4 diagonal non-containment) from one
`dc_MovingCut` object. -/
structure dc_FourPillarProjection (mc : dc_MovingCut)
    (narrowOk : mc.SelfObs → Bool) (N k : Nat)
    (P : Process mc.State Unit) (le : mc.State → mc.State → Prop) : Prop where
  p1_fiberSplit : FiberSplit (mc.selfProj mc.cutIdx) (mc.cutLive mc.cutIdx)
  p1_selfSealingClosed : Closed (dc_NarrowStep mc narrowOk)
    (fun s => narrowOk (mc.selfProj mc.cutIdx s) = true)
  p1_noExactSelfCert : ∀ cert : mc.State → Prop,
    Closed (fun a b => mc.selfProj mc.cutIdx a = mc.selfProj mc.cutIdx b) cert →
    ¬ ((∀ s, mc.cutLive mc.cutIdx s → cert s) ∧ (∀ s, cert s → mc.cutLive mc.cutIdx s))
  p2_viabilityIff : (dc_toFourWallEnvelope mc).withinEnvelope ↔
    (mc.baseUpkeep + mc.recutUpkeep ≤
      (dc_toFourWallEnvelope mc).headroom -
        (mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit) ∧
     mc.lagSteps < N)
  p2_gfpViable : ∀ x, (dc_toFourWallEnvelope mc).withinEnvelope →
    Gfp (guardBoxOp (procStepRel P)
      (fun _ => (dc_toFourWallEnvelope mc).floor ≤ (dc_toFourWallEnvelope mc).remainingReserve)) x
  p3_antiScalar : ¬ SafeOrder mc.cutLive le
  p4_diagGapUnsaid : ¬ Says (@Eq Bool) (mc.recutSpace mc.cutIdx)
    (gap (fun b => !b) (mc.recutSpace (mc.cutIdx + k)))
  p4_diagNeverReturns : ¬ ∀ g, Says (@Eq Bool) (mc.recutSpace (mc.cutIdx + 1 + k)) g →
    Says (@Eq Bool) (mc.recutSpace mc.cutIdx) g

/-- **Single-Object Four-Pillar Projection (`dc_movingCut_projects_all_four_pillars`, `0` axioms):**
Derives all four structural pillars (P1–P4) simultaneously from one `mc : dc_MovingCut` instance. -/
theorem dc_movingCut_projects_all_four_pillars (mc : dc_MovingCut)
    (narrowOk : mc.SelfObs → Bool)
    {x y : mc.State}
    (hAgree : mc.selfProj mc.cutIdx x = mc.selfProj mc.cutIdx y)
    (hPass : narrowOk (mc.selfProj mc.cutIdx x) = true)
    (hLiveX : mc.cutLive mc.cutIdx x)
    (hDeadY : ¬ mc.cutLive mc.cutIdx y)
    (hPosFloor : 0 < mc.floor)
    (hInit : mc.floor ≤ mc.reserve + mc.supply)
    (hBaseFits : mc.coarseDraw + mc.lagSteps * mc.lagRate + mc.pooledDeficit ≤
      (dc_toFourWallEnvelope mc).headroom)
    {N : Nat} (cut : CutAt (lagReserveViable (dc_toFourWallEnvelope mc)) N)
    (P : Process mc.State Unit)
    {c₁ c₂ : Nat} {a b : mc.State}
    (h1A : mc.cutLive c₁ a) (h1nB : ¬ mc.cutLive c₁ b)
    (h2B : mc.cutLive c₂ b) (h2nA : ¬ mc.cutLive c₂ a)
    (le : mc.State → mc.State → Prop) (hTotal : ∀ u v, le u v ∨ le v u)
    (k : Nat) :
    dc_FourPillarProjection mc narrowOk N k P le := by
  have hP1 := dc_narrowing_domain_locks_self_sealing mc narrowOk hAgree hPass hLiveX hDeadY
  have hP2 := dc_cut_viability_iff_headroom_and_cutAt mc hPosFloor hInit hBaseFits cut
  have hGfpAll := dc_cut_stationary_certifies_gfp P (fun _ => mc)
    (fun _ => hPosFloor) (fun _ => hInit) (fun _ _ _ _ h => h)
  have hP3 := dc_overlapping_cuts_refute_scalar_order mc h1A h1nB h2B h2nA le hTotal
  have hP4 := dc_cut_cannot_contain_own_recut_space mc k
  exact
    { p1_fiberSplit := hP1.1
      p1_selfSealingClosed := hP1.2.1
      p1_noExactSelfCert := hP1.2.2.2.2
      p2_viabilityIff := hP2
      p2_gfpViable := fun z hz => hGfpAll.2.1 z hz
      p3_antiScalar := hP3
      p4_diagGapUnsaid := hP4.2.1
      p4_diagNeverReturns := hP4.2.2 }

/-! ## 4. Positive Novelty (`生其所未生`): Cross-Cut Tension Synthesizes New Feature Class -/

/-- Constructive joint feature class synthesized from two cuts `obs₁, obs₂` and external
residual `res`. -/
def dc_synthFeature {S : Type u} {Q₁ : Type v} {Q₂ : Type w} {R : Type z}
    (obs₁ : S → Q₁) (obs₂ : S → Q₂) (res : S → R) (s : S) : Q₁ × Q₂ × R :=
  (obs₁ s, obs₂ s, res s)

/-- **Cross-Cut Tension Synthesizes New Feature (`dc_cross_cut_tension_synthesizes_new_feature`, `0` axioms):**
Given two conflicting cuts `obs₁, obs₂` that each individually split `viable` on `(a₁, b₁)` and
`(a₂, b₂)`, plus an external residual `res` that separates a joint ambiguity `(a₃, b₃)` collapsed
by `(obs₁, obs₂)`:
1. `obs₁`, `obs₂`, and `(obs₁, obs₂)` all exhibit `Modal.FiberSplit` for `viable` (and admit no
   exact decoder);
2. The synthesized feature `dc_synthFeature obs₁ obs₂ res` strictly refines `obs₁`, `obs₂`, and
   `(obs₁, obs₂)`, separating `(a₁, b₁)`, `(a₂, b₂)`, and `(a₃, b₃)`; and
3. Whenever `dc_synthFeature` closes `viable` fibers, an exact decoder `Q₁ × Q₂ × R → Prop` exists
   via `Becoming.Kernel.Modal.reads_off_iff_fibers`. -/
theorem dc_cross_cut_tension_synthesizes_new_feature
    {S : Type u} {Q₁ : Type v} {Q₂ : Type w} {R : Type z}
    (obs₁ : S → Q₁) (obs₂ : S → Q₂) (res : S → R) (viable : S → Prop)
    {a₁ b₁ a₂ b₂ a₃ b₃ : S}
    (h1Eq : obs₁ a₁ = obs₁ b₁) (h1Live : viable a₁) (h1Dead : ¬ viable b₁)
    (h1Sep : obs₂ a₁ ≠ obs₂ b₁)
    (h2Eq : obs₂ a₂ = obs₂ b₂) (h2Live : viable a₂) (h2Dead : ¬ viable b₂)
    (h2Sep : obs₁ a₂ ≠ obs₁ b₂)
    (h3Eq1 : obs₁ a₃ = obs₁ b₃) (h3Eq2 : obs₂ a₃ = obs₂ b₃)
    (h3Live : viable a₃) (h3Dead : ¬ viable b₃)
    (h3ResSep : res a₃ ≠ res b₃)
    (hCloses : ∀ s t, dc_synthFeature obs₁ obs₂ res s = dc_synthFeature obs₁ obs₂ res t →
      (viable s ↔ viable t)) :
    (FiberSplit obs₁ viable ∧ FiberSplit obs₂ viable ∧ FiberSplit (fun s => (obs₁ s, obs₂ s)) viable) ∧
    ((∀ s t, dc_synthFeature obs₁ obs₂ res s = dc_synthFeature obs₁ obs₂ res t →
        obs₁ s = obs₁ t ∧ obs₂ s = obs₂ t) ∧
     dc_synthFeature obs₁ obs₂ res a₁ ≠ dc_synthFeature obs₁ obs₂ res b₁ ∧
     dc_synthFeature obs₁ obs₂ res a₂ ≠ dc_synthFeature obs₁ obs₂ res b₂ ∧
     dc_synthFeature obs₁ obs₂ res a₃ ≠ dc_synthFeature obs₁ obs₂ res b₃) ∧
    (∃ d : Q₁ × Q₂ × R → Prop, ∀ s, viable s ↔ d (dc_synthFeature obs₁ obs₂ res s)) := by
  have hSplit1 : FiberSplit obs₁ viable := ⟨a₁, b₁, h1Eq, h1Live, h1Dead⟩
  have hSplit2 : FiberSplit obs₂ viable := ⟨a₂, b₂, h2Eq, h2Live, h2Dead⟩
  have hPairEq : (obs₁ a₃, obs₂ a₃) = (obs₁ b₃, obs₂ b₃) :=
    Prod.ext h3Eq1 h3Eq2
  have hSplitPair : FiberSplit (fun s => (obs₁ s, obs₂ s)) viable :=
    ⟨a₃, b₃, hPairEq, h3Live, h3Dead⟩
  have hRefines : ∀ s t,
      dc_synthFeature obs₁ obs₂ res s = dc_synthFeature obs₁ obs₂ res t →
      obs₁ s = obs₁ t ∧ obs₂ s = obs₂ t :=
    fun s t hEq => ⟨congrArg Prod.fst hEq, congrArg (fun p => p.2.1) hEq⟩
  have hSep1 : dc_synthFeature obs₁ obs₂ res a₁ ≠ dc_synthFeature obs₁ obs₂ res b₁ :=
    fun hEq => h1Sep (congrArg (fun p => p.2.1) hEq)
  have hSep2 : dc_synthFeature obs₁ obs₂ res a₂ ≠ dc_synthFeature obs₁ obs₂ res b₂ :=
    fun hEq => h2Sep (congrArg Prod.fst hEq)
  have hSep3 : dc_synthFeature obs₁ obs₂ res a₃ ≠ dc_synthFeature obs₁ obs₂ res b₃ :=
    fun hEq => h3ResSep (congrArg (fun p => p.2.2) hEq)
  have hDec := (reads_off_iff_fibers (dc_synthFeature obs₁ obs₂ res) viable).mpr hCloses
  exact ⟨⟨hSplit1, hSplit2, hSplitPair⟩, ⟨hRefines, hSep1, hSep2, hSep3⟩, hDec⟩

/-- Concrete `Type 0` witness of cross-cut tension synthesizing a 3-axis joint feature over `Fin`-like
product `Bool × Bool × Bool` (`0` axioms). -/
theorem dc_cross_cut_synthesis_witness :
    let obs₁ : (Bool × Bool × Bool) → Bool := fun s => s.1
    let obs₂ : (Bool × Bool × Bool) → Bool := fun s => s.2.1
    let res : (Bool × Bool × Bool) → Bool := fun s => s.2.2
    let viable : (Bool × Bool × Bool) → Prop := fun s => s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true
    (FiberSplit obs₁ viable ∧ FiberSplit obs₂ viable ∧
      FiberSplit (fun s => (obs₁ s, obs₂ s)) viable) ∧
    (∃ d : Bool × Bool × Bool → Prop,
      ∀ s, viable s ↔ d (dc_synthFeature obs₁ obs₂ res s)) := by
  intro obs₁ obs₂ res viable
  have h := dc_cross_cut_tension_synthesizes_new_feature obs₁ obs₂ res viable
    (a₁ := (true, true, true)) (b₁ := (true, false, true)) rfl ⟨rfl, rfl, rfl⟩
    (fun hBad => Bool.noConfusion hBad.2.1) (fun hEq => Bool.noConfusion hEq)
    (a₂ := (true, true, true)) (b₂ := (false, true, true)) rfl ⟨rfl, rfl, rfl⟩
    (fun hBad => Bool.noConfusion hBad.1) (fun hEq => Bool.noConfusion hEq)
    (a₃ := (true, true, true)) (b₃ := (true, true, false)) rfl rfl ⟨rfl, rfl, rfl⟩
    (fun hBad => Bool.noConfusion hBad.2.2) (fun hEq => Bool.noConfusion hEq)
    (fun s t hEq => by
      have h1 : s.1 = t.1 := congrArg Prod.fst hEq
      have h2 : s.2.1 = t.2.1 := congrArg (fun p => p.2.1) hEq
      have h3 : s.2.2 = t.2.2 := congrArg (fun p => p.2.2) hEq
      exact ⟨fun ⟨a, b, c⟩ => ⟨h1.symm.trans a, h2.symm.trans b, h3.symm.trans c⟩,
             fun ⟨a, b, c⟩ => ⟨h1.trans a, h2.trans b, h3.trans c⟩⟩)
  exact ⟨h.1, h.2.2⟩

/-! ## 5. Concrete Inhabited Witnesses & `独 ⊭` / `验 ⊭` Boundaries -/

/-- Normative orientation outside the `dc_MovingCut` dynamical/soil carrier (`独 ⊭`). -/
inductive dc_ExternalOrientation : Type where
  | towardOpenness : dc_ExternalOrientation
  | towardClosure : dc_ExternalOrientation

/-- Concrete `Type 0` state carrier for the canonical `dc_MovingCut` witness. -/
inductive dc_SampleState : Type where
  | balanced : dc_SampleState
  | hiddenFail : dc_SampleState
  | crossAlt : dc_SampleState

/-- Concrete inhabited `dc_MovingCut` witnessing all four pillars and grounded orientation soil. -/
def dc_canonicalMovingCut : dc_MovingCut where
  State := dc_SampleState
  SelfObs := Bool
  DomainObs := Bool
  cutIdx := 0
  selfProj := fun _ s => match s with
    | .balanced => true
    | .hiddenFail => true
    | .crossAlt => false
  domainView := fun _ s => match s with
    | .balanced => true
    | .hiddenFail => false
    | .crossAlt => true
  cutLive := fun k s => match k with
    | 0 => match s with
      | .balanced => true = true
      | .hiddenFail => false = true
      | .crossAlt => false = true
    | _ + 1 => match s with
      | .balanced => false = true
      | .hiddenFail => false = true
      | .crossAlt => true = true
  selfToDomain := fun a _ => a
  domainToSelf := fun d _ => d
  floor := 10
  reserve := 18
  supply := 4
  coarseDraw := 3
  baseUpkeep := 2
  recutUpkeep := 2
  lagSteps := 1
  lagRate := 2
  pooledDeficit := 1
  recutSpace := unfolding
  recutUnfolds := unfolding_unfolds
  soil := { sensitivity := 5, frictionFloor := 3, erosionRate := 1, groundingSupport := 1 }

/-- Concrete verification that `dc_canonicalMovingCut` inhabits `dc_FourPillarProjection` and
satisfies `withinEnvelope`, `dc_soilGrounded`, and grounded `Modal.Gfp`. -/
theorem dc_canonicalMovingCut_projects_all_four_pillars :
    dc_FourPillarProjection dc_canonicalMovingCut (fun b => b) 3 0
      ⟨fun _ _ _ => True⟩ (fun _ _ => True) ∧
    (dc_toFourWallEnvelope dc_canonicalMovingCut).withinEnvelope ∧
    dc_soilGrounded dc_canonicalMovingCut.soil := by
  let E := dc_toFourWallEnvelope dc_canonicalMovingCut
  have hPosFloor : 0 < dc_canonicalMovingCut.floor := Nat.zero_lt_succ 9
  have hInit : dc_canonicalMovingCut.floor ≤
      dc_canonicalMovingCut.reserve + dc_canonicalMovingCut.supply :=
    Nat.le_add_right 10 12
  have hBaseFits : dc_canonicalMovingCut.coarseDraw +
      dc_canonicalMovingCut.lagSteps * dc_canonicalMovingCut.lagRate +
      dc_canonicalMovingCut.pooledDeficit ≤ E.headroom :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 6))))))
  have hCut : CutAt (lagReserveViable E) 3 := by
    refine ⟨?_, ?_⟩
    · intro hViable
      have hBad : 10 ≤ 22 - 3 - 4 - 3 * 2 - 1 := hViable
      exact Nat.not_lt_of_ge hBad (Nat.lt_succ_of_le (Nat.le_succ 8))
    · intro m hLt
      have hLe : m ≤ 2 := Nat.le_of_lt_succ hLt
      have hMul : m * 2 ≤ 4 := Nat.mul_le_mul_right 2 hLe
      have hSubLag : 22 - 3 - 4 - 4 ≤ 22 - 3 - 4 - m * 2 :=
        Naturals.sub_antitone (22 - 3 - 4) hMul
      have hSubPool : 22 - 3 - 4 - 4 - 1 ≤ 22 - 3 - 4 - m * 2 - 1 :=
        Naturals.sub_le_of_le_add (Nat.le_trans hSubLag (CoreHelpers.le_add_sub_self_nat _ 1))
      exact Nat.le_trans (Nat.le_refl 10) hSubPool
  have hProj := dc_movingCut_projects_all_four_pillars dc_canonicalMovingCut (fun b => b)
    (x := .balanced) (y := .hiddenFail) rfl rfl rfl (fun h => Bool.noConfusion h)
    hPosFloor hInit hBaseFits hCut ⟨fun _ _ _ => True⟩
    (c₁ := 0) (c₂ := 1) (a := .balanced) (b := .crossAlt)
    rfl (fun h => Bool.noConfusion h) rfl (fun h => Bool.noConfusion h)
    (fun _ _ => True) (fun _ _ => .inl trivial) 0
  have hEnv : E.withinEnvelope := Nat.le_trans (Nat.le_succ 20) (Nat.le_succ 21)
  have hSoil : dc_soilGrounded dc_canonicalMovingCut.soil :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
  exact ⟨hProj, hEnv, hSoil⟩

/-- **Normative Non-Entailment (`独 ⊭`, `dc_soil_not_entails_orientation`, `0` axioms):**
Even a `dc_MovingCut` clearing `withinEnvelope`, `dc_FourPillarProjection`, and grounded
`dc_OrientationSoil` (`dc_soilGrounded`) remains `ParamIndep` of `dc_ExternalOrientation` and
NEVER entails `dc_ExternalOrientation.towardOpenness` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem dc_soil_not_entails_orientation :
    let holds : dc_MovingCut → Prop := fun mc =>
      (dc_toFourWallEnvelope mc).withinEnvelope ∧ dc_soilGrounded mc.soil
    ¬ (∀ (mc : dc_MovingCut) (o : dc_ExternalOrientation),
        holds mc → o = dc_ExternalOrientation.towardOpenness) :=
  ParamIndep.cannot_entail
    (D := dc_MovingCut) (V := dc_ExternalOrientation)
    (law := fun mc (_ : dc_ExternalOrientation) =>
      (dc_toFourWallEnvelope mc).withinEnvelope ∧ dc_soilGrounded mc.soil)
    (paramIndep_of_dynamics (fun mc =>
      (dc_toFourWallEnvelope mc).withinEnvelope ∧ dc_soilGrounded mc.soil))
    (Target := fun o => o = dc_ExternalOrientation.towardOpenness)
    (d := dc_canonicalMovingCut)
    (v := dc_ExternalOrientation.towardOpenness)
    (v₀ := dc_ExternalOrientation.towardClosure)
    ⟨dc_canonicalMovingCut_projects_all_four_pillars.2.1,
     dc_canonicalMovingCut_projects_all_four_pillars.2.2⟩
    (fun hEq => dc_ExternalOrientation.noConfusion hEq)

/-- Cut log snapshot used for `验 ⊭`. -/
structure dc_CutLogSnap where
  headroomOk : Bool
  soilGroundedFlag : Bool

/-- Eternal viable cut trace. -/
def dc_eternalCutTrace (_ : Nat) : dc_CutLogSnap :=
  { headroomOk := true, soilGroundedFlag := true }

/-- Late-failure cut trace identical to `dc_eternalCutTrace` on all steps `< T` and breaching at `T`. -/
def dc_lateBreachCutTrace (T t : Nat) : dc_CutLogSnap :=
  if Nat.blt t T then dc_eternalCutTrace t
  else { headroomOk := false, soilGroundedFlag := false }

/-- Finite prefix of length `T` of a cut log trace. -/
def dc_cutLogPrefix : Nat → (Nat → dc_CutLogSnap) → List dc_CutLogSnap
  | 0, _ => []
  | n + 1, tr => dc_cutLogPrefix n tr ++ [tr n]

/-- Eternal cut log viability predicate. -/
def dc_EternallyViableCutLog (tr : Nat → dc_CutLogSnap) : Prop :=
  ∀ t, (tr t).headroomOk = true ∧ (tr t).soilGroundedFlag = true

theorem dc_cutLogPrefix_agree (T : Nat) :
    ∀ k, k ≤ T →
      dc_cutLogPrefix k dc_eternalCutTrace = dc_cutLogPrefix k (dc_lateBreachCutTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hPrev := dc_cutLogPrefix_agree T k (Nat.le_trans (Nat.le_succ k) hLe)
    have hBlt : Nat.blt k T = true := CoreHelpers.natBlt_true_iff.mpr hLe
    have hAt : dc_eternalCutTrace k = dc_lateBreachCutTrace T k := by
      unfold dc_lateBreachCutTrace
      rw [hBlt]
      rfl
    show dc_cutLogPrefix k dc_eternalCutTrace ++ [dc_eternalCutTrace k] =
      dc_cutLogPrefix k (dc_lateBreachCutTrace T) ++ [dc_lateBreachCutTrace T k]
    rw [hPrev, hAt]

/-- **Epistemic Boundary (`验 ⊭`, `dc_finite_cut_log_not_certifies_viability`, `0` axioms):**
For every horizon `T : Nat`, twin cut traces agree on `dc_cutLogPrefix T` while diverging at step `T`;
hence via `Becoming.FinitePrefixFirewall`, every sound finite-prefix refuter misses the late breach
and no prefix-closed certificate is both complete and sound. -/
theorem dc_finite_cut_log_not_certifies_viability (T : Nat) :
    dc_cutLogPrefix T dc_eternalCutTrace = dc_cutLogPrefix T (dc_lateBreachCutTrace T) ∧
    dc_EternallyViableCutLog dc_eternalCutTrace ∧
    ¬ dc_EternallyViableCutLog (dc_lateBreachCutTrace T) ∧
    (∀ refutes : List dc_CutLogSnap → Bool,
      (∀ tr, dc_EternallyViableCutLog tr → refutes (dc_cutLogPrefix T tr) = false) →
      refutes (dc_cutLogPrefix T (dc_lateBreachCutTrace T)) = false) ∧
    (∀ cert : (Nat → dc_CutLogSnap) → Prop,
      Closed (fun a b => dc_cutLogPrefix T a = dc_cutLogPrefix T b) cert →
      ¬ ((∀ tr, dc_EternallyViableCutLog tr → cert tr) ∧
         (∀ tr, cert tr → dc_EternallyViableCutLog tr))) := by
  have hAgree := dc_cutLogPrefix_agree T T (Nat.le_refl T)
  have hYes : dc_EternallyViableCutLog dc_eternalCutTrace := fun _ => ⟨rfl, rfl⟩
  have hNo : ¬ dc_EternallyViableCutLog (dc_lateBreachCutTrace T) := by
    intro hAll
    have hAtT := (hAll T).1
    have hBlt : Nat.blt T T = false :=
      (CoreHelpers.natBlt_false_iff (a := T) (b := T)).mpr (Nat.le_refl T)
    have hEq : dc_lateBreachCutTrace T T = { headroomOk := false, soilGroundedFlag := false } := by
      unfold dc_lateBreachCutTrace
      rw [hBlt]
      rfl
    rw [hEq] at hAtT
    exact Bool.noConfusion hAtT
  refine ⟨hAgree, hYes, hNo, ?_, ?_⟩
  · intro refutes hSound
    exact sound_prefix_monitor_passes_bad dc_cutLogPrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (agree_refutes_exact_classifier
      (Agree := fun a b => dc_cutLogPrefix T a = dc_cutLogPrefix T b)
      (TailProp := dc_EternallyViableCutLog) hAgree hYes hNo cert hClosed).2.2

end UnificationFrontiers.DynamicCutCore
