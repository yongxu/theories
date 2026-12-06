import BipolarOpenTower
import Item12ScopePhaseBoundary.EndogenousCouplingEvolution
import Item12ScopePhaseBoundary.OverlappingGenerationsCrux
import OrderCondensation
import StructuralRecurrence

/-!
# Endogenous Scope & Order Condensation + Four-Wall Unified Cone (`UnificationFrontiers.ScopeOrderFourWallFold`)

AI-written (Row UF1, 7 December 2026). Pure `0`-axiom (`[]`), `Init`-only grand cross-mainline folding module (zero `Mathlib`,
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `private`).

Unites four independent `0`-axiom mainlines into a single coupled mathematical cone:
1. **`BipolarOpenTower`** (`FourWallEnvelope`, `unified_four_wall_headroom_iff`,
   `lag_turnaround_fits_cutAt`, `unified_four_wall_certifies_gfp`, `BipolarTower`,
   `ApproxSeatSim`, `ExternalStance`);
2. **`Item12ScopePhaseBoundary`** (`EndogenousCouplingEvolution`: `CouplingTrapModel`,
   `RecipNetworkModel`, `HysteresisModel`, `ModalLocked`, `WideLockInvariant`,
   `endogenous_decoupling_wall_building_trap`, `endogenous_reciprocation_spread_and_lock_threshold`,
   `hysteresis_irreversible_contraction_wall`; and `OverlappingGenerationsCrux`:
   `OverlapHandoffCoupling`, `olg_transitive_scope_lifts_past_own_end`, `no_reach_past_terminal`);
3. **`OrderCondensation`** (`SeeingVsCounting`, `SecondOrderCondensation`,
   `AwakeningPhaseTransition`, `MetaCaptureAndBoundaries`: `EpistemicallyFaithful`,
   `VetoGuardedOrder`, `reflectiveCondensation`, `CapturedMindState`, `NoReturnAt`,
   `pain_shock_awakening_past_no_return_fails_viability`,
   `early_awakening_before_no_return_restores_viability_and_open_future`,
   `scalarizing_awakening_recreates_level2_closed_capture`,
   `open_locus_value_invariant_prevents_meta_capture`);
4. **`StructuralRecurrence`** (`DiverseReinstantiation`, `RoleDiverseReinstantiation`,
   `RoleEquivalence`, `FullPictureBridge.BipolarConeFeasible`, `bipolarConeWeb`,
   `bipolarConeWeb_all_diverse_iff_cone_feasible`, `VitalitySpectrum.Orientation`).

## Main Theorems
1. **Effective Four-Wall Reserve & Generalization of the Two-Wall Slice:**
   - `withinEnvelope_iff_effectiveConeReserve_le` and
     `fourWall_withinEnvelope_iff_all_diverse_effective` generalize
     `FullPictureBridge.bipolarConeWeb_all_diverse_iff_fourWall_zeroLag_zeroPooled` from zero lag
     and zero pooled deficit to **arbitrary** turnaround lag `lagSteps * lagRate` and external
     `pooledDeficit`, recovering the zero-lag/zero-pooled slice as an immediate corollary
     (`zeroLag_zeroPooled_slice_corollary`).
2. **Grand Cross-Mainline Mother Equivalence (`unified_scope_order_fourWall_cone_iff`):**
   - Couples a `ScopeOrderFourWallSystem` (`Plant` + `FourWallEnvelope` + `BipolarTower` +
     `ReserveFormation` + `CapturedMindState` + `OpenLocusValueState`) and proves that sustained
     all-carrier `DiverseReinstantiation`, early-awakening `Viability.Kernel` + `OpenFuture`,
     `OPEN_LOCUS` meta-capture refusal, open-tower diagonal unfolding, and wide reciprocal
     `EndoRelevantAt 1 .ext` hold **if and only if** the system clears `env.withinEnvelope`,
     retains positive `residualDrive`, refuses Level-2 scalar closure, and sustains `.ext` in
     endogenous scope; specialized to exact `Becoming.CutAt` turnaround deadlines in
     `unified_fold_iff_turnaround_in_cutAt`, and joined with `Modal.Gfp` + OLG transitive lifting
     in `unified_fold_olg_gfp_viability`.
3. **Sharp Phase Boundaries & Non-Trivial Obstructions:**
   - `meta_capture_and_counting_collapse_inside_naive_feasibility`: constructive witness showing
     counting proxies and naive two-wall feasibility fail either second-order order condensation
     or the four-wall envelope, breaking genuine structural recurrence.
   - `endogenous_contraction_feedback_trap`, `seeing_to_condensation_widening_restoration`, and
     `contraction_trap_vs_widening_restoration_witness`: proves how negative four-wall headroom /
     short-horizon severing locks in endogenous contraction and late-shock collapse, whereas
     seeing-to-condensation widening restores `ModalLocked` scope, `OpenFuture`, and four-wall
     headroom.
4. **Exact Carrier-Independence & Structural Recurrence Lift:**
   - `roleDiverseReinstantiation_rename`, `reflectiveCondensation_preserved_under_translation`, and
     `unified_cone_carrier_independence_lift`: proves role-preserving carrier translations and
     absorbing seat simulations preserve plural structural recurrence, order condensation, and
     four-wall `Modal.Gfp` viability.
5. **Dual Boundary Preservation (`验 ⊭` & `独 ⊭`):**
   - `finite_prefix_cannot_certify_unified_fold` (`验 ⊭`): twin coupled trajectories identical on
     all steps `< T` where one sustains full unified cone viability forever and the other suffers
     late decoupling, meta-capture, and four-wall breach at `T`.
   - `unified_fold_not_entails_towardLife` & `unified_fold_not_entails_openness_and_unrestricted`
     (`独 ⊭`): proves via `ParamIndep.cannot_entail` on an explicitly inhabited
     `CompleteUnifiedFoldWitness` that full unified cone viability never entails external normative
     orientations (`Orientation.towardLife`, `ExternalStance.towardOpenness`, or `Becoming.Unrestricted`).

## Scope & Limitations (Rule 2 Admission Card)
What is not proved and outside this formalism:
- Empirical correspondence: these theorems are conditional structural results over discrete
  `Init`-only models and do not establish whether any physical, biological, institutional, or
  neural-network substrate satisfies the four-wall headroom, assortative coupling, `NoReturnAt`,
  or `OpenLocusValueInvariant` premises; real-world contact requires pre-registered falsification.
- Finite-trace epistemic boundary (`验 ⊭`): no sound finite-horizon prefix monitor up to any `T`
  can certify eternal unified cone viability or rule out late meta-capture / four-wall breach
  (`finite_prefix_cannot_certify_unified_fold`).
- Normative non-entailment boundary (`独 ⊭`): even complete endogenous scope widening, second-order
  order condensation, strict four-wall viability, `MeetsL4`, and plural `DiverseReinstantiation`
  never entail any external normative orientation (`unified_fold_not_entails_towardLife`).
-/

namespace UnificationFrontiers.ScopeOrderFourWallFold

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
open BipolarOpenTower
open BipolarOpenTower.FourWall
open BipolarOpenTower.ApproxSeat
open FrontierB.RevealedPreferenceCore
open ScopeOrderFormation.EndogenousOrder
open ScopeOrderFormation.WideningAndFirewall
open Item12ScopePhaseBoundary.EndogenousCouplingEvolution
open Item12ScopePhaseBoundary.OverlappingGenerationsCrux
open OrderCondensation
open StructuralRecurrence
open StructuralRecurrence.FullPictureBridge
open ConstructiveSynthesis.ReflectiveCapture

/-! ## Section 1: Effective Four-Wall Reserve & Generalization of the Two-Wall Cone -/

/-- Effective reserve remaining for the two-wall coarse-and-interface cone after turnaround lag
(`lagSteps * lagRate`) and pooled external deficit (`pooledDeficit`) are deducted. -/
def effectiveConeReserve (E : FourWallEnvelope) : Nat :=
  E.reserve - E.lagSteps * E.lagRate - E.pooledDeficit

theorem effectiveConeReserve_zero_lag_pooled (E : FourWallEnvelope)
    (hLag : E.lagSteps = 0) (hPool : E.pooledDeficit = 0) :
    effectiveConeReserve E = E.reserve := by
  unfold effectiveConeReserve
  rw [hLag, Nat.zero_mul, Nat.sub_zero, hPool, Nat.sub_zero]

theorem effectiveConeReserve_eq_sub_sum (E : FourWallEnvelope) :
    effectiveConeReserve E = E.reserve - (E.lagSteps * E.lagRate + E.pooledDeficit) :=
  Naturals.sub_sub E.reserve (E.lagSteps * E.lagRate) E.pooledDeficit

theorem fourWall_lhs_reassoc (E : FourWallEnvelope) :
    E.floor + E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit =
      (E.floor + (E.coarseDraw + E.ifaceDraw)) + (E.lagSteps * E.lagRate + E.pooledDeficit) := by
  rw [Nat.add_assoc (E.floor + E.coarseDraw + E.ifaceDraw) (E.lagSteps * E.lagRate) E.pooledDeficit,
    Nat.add_assoc E.floor E.coarseDraw E.ifaceDraw]

/-- **Exact Truncated-Subtraction Bridge (`withinEnvelope_iff_effectiveConeReserve_le`, `0` axioms):**
Whenever `0 < E.floor`, the full four-wall inequality holds if and only if the two-wall sum
`E.floor + (E.coarseDraw + E.ifaceDraw)` fits inside `effectiveConeReserve E`. -/
theorem withinEnvelope_iff_effectiveConeReserve_le (E : FourWallEnvelope)
    (hPos : 0 < E.floor) :
    E.withinEnvelope ↔ E.floor + (E.coarseDraw + E.ifaceDraw) ≤ effectiveConeReserve E := by
  unfold FourWallEnvelope.withinEnvelope
  rw [fourWall_lhs_reassoc E, effectiveConeReserve_eq_sub_sum E]
  constructor
  · intro hEnv
    have hComm : (E.lagSteps * E.lagRate + E.pooledDeficit) +
        (E.floor + (E.coarseDraw + E.ifaceDraw)) ≤ E.reserve := by
      rw [Nat.add_comm]
      exact hEnv
    exact Naturals.le_sub_of_add_le hComm
  · intro hEff
    have hSumPos : 0 < E.floor + (E.coarseDraw + E.ifaceDraw) :=
      Nat.lt_of_lt_of_le hPos (Nat.le_add_right E.floor (E.coarseDraw + E.ifaceDraw))
    have hSubPos : 0 < E.reserve - (E.lagSteps * E.lagRate + E.pooledDeficit) :=
      Nat.lt_of_lt_of_le hSumPos hEff
    have hLagPoolLe : E.lagSteps * E.lagRate + E.pooledDeficit ≤ E.reserve := by
      cases Nat.lt_or_ge E.reserve (E.lagSteps * E.lagRate + E.pooledDeficit) with
      | inl hGt =>
        have hZero : E.reserve - (E.lagSteps * E.lagRate + E.pooledDeficit) = 0 :=
          Becoming.sub_eq_zero_of_le (Nat.le_of_lt hGt)
        rw [hZero] at hSubPos
        exact False.elim (Nat.lt_irrefl 0 hSubPos)
      | inr hLe => exact hLe
    have hAdded : (E.floor + (E.coarseDraw + E.ifaceDraw)) +
        (E.lagSteps * E.lagRate + E.pooledDeficit) ≤
        (E.reserve - (E.lagSteps * E.lagRate + E.pooledDeficit)) +
        (E.lagSteps * E.lagRate + E.pooledDeficit) :=
      Nat.add_le_add_right hEff (E.lagSteps * E.lagRate + E.pooledDeficit)
    rw [Naturals.sub_add_cancel hLagPoolLe] at hAdded
    exact hAdded

/-- **Four-Wall Envelope ↔ Effective-Reserve Two-Wall Cone (`fourWall_withinEnvelope_iff_bipolarCone_effective`, `0` axioms):**
Exact biconditional folding `BipolarOpenTower.FourWall.FourWallEnvelope` onto
`StructuralRecurrence.FullPictureBridge.BipolarConeFeasible` for arbitrary lag and pooled deficit. -/
theorem fourWall_withinEnvelope_iff_bipolarCone_effective {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) (xs : List X)
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (E : FourWallEnvelope)
    (hFloor : E.floor = P.floor) (hPos : 0 < E.floor)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O =
      .fin (E.coarseDraw + E.ifaceDraw)) :
    E.withinEnvelope ↔ BipolarConeFeasible P xs acts ifaceDraw O (effectiveConeReserve E) := by
  unfold BipolarConeFeasible
  rw [hBurden]
  refine (withinEnvelope_iff_effectiveConeReserve_le E hPos).trans ?_
  rw [hFloor]
  exact (CoreHelpers.natBle_true_iff _ _).symm

/-- **Grand Four-Wall × StructuralRecurrence Exact Equivalence (`fourWall_withinEnvelope_iff_all_diverse_effective`, `0` axioms):**
Strictly generalizes `FullPictureBridge.bipolarConeWeb_all_diverse_iff_fourWall_zeroLag_zeroPooled`
to arbitrary lag and pooled deficit: `E.withinEnvelope` holds if and only if every carrier `x ∈ xs`
achieves plural `DiverseReinstantiation` on `bipolarConeWeb` at `effectiveConeReserve E`. -/
theorem fourWall_withinEnvelope_iff_all_diverse_effective {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (E : FourWallEnvelope)
    (hFloor : E.floor = P.floor) (hPos : 0 < E.floor)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O =
      .fin (E.coarseDraw + E.ifaceDraw)) :
    E.withinEnvelope ↔
      (∀ x, x ∈ xs →
        DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O (fun _ => effectiveConeReserve E))
          Prod.fst (fun t _ => Witnesses.isEvenNat t) x) :=
  (fourWall_withinEnvelope_iff_bipolarCone_effective P xs acts ifaceDraw O E hFloor hPos hBurden).trans
    (bipolarConeWeb_all_diverse_iff_cone_feasible P hNe acts ifaceDraw O (effectiveConeReserve E)).symm

/-- **Strict Corollary — Zero-Lag / Zero-Pooled Slice Recovery (`zeroLag_zeroPooled_slice_corollary`, `0` axioms):**
Recovers the zero-lag / zero-pooled `iff` directly as a specialization of
`fourWall_withinEnvelope_iff_all_diverse_effective`. -/
theorem zeroLag_zeroPooled_slice_corollary {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (E : FourWallEnvelope)
    (hFloor : E.floor = P.floor) (hPos : 0 < E.floor)
    (hLag : E.lagSteps = 0) (hPool : E.pooledDeficit = 0)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O =
      .fin (E.coarseDraw + E.ifaceDraw)) :
    E.withinEnvelope ↔
      (∀ x, x ∈ xs →
        DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O (fun _ => E.reserve))
          Prod.fst (fun t _ => Witnesses.isEvenNat t) x) := by
  have hEff := effectiveConeReserve_zero_lag_pooled E hLag hPool
  have hMain := fourWall_withinEnvelope_iff_all_diverse_effective P hNe acts ifaceDraw O E hFloor hPos hBurden
  rw [hEff] at hMain
  exact hMain

/-! ## Section 2: Grand Cross-Mainline Mother Theorem (`Scope × Condensation × FourWall × Recurrence`) -/

set_option genInjectivity false in
/-- Unified system coupling all four `0`-axiom mainlines:
- `plant`, `xs`, `acts`, `ifaceDraw`, `part` (`StructuralRecurrence` / `GenerativeViability`),
- `env` and `tower` (`BipolarOpenTower`),
- `formation` (`Item12ScopePhaseBoundary.EndogenousCouplingEvolution`),
- `mind` and `locus` (`OrderCondensation`). -/
structure ScopeOrderFourWallSystem (X Act : Type) : Type 1 where
  plant : GenerativeViability.Core.Plant X Act
  xs : List X
  xs_ne : xs ≠ []
  acts : List Act
  ifaceDraw : GenerativeViability.Core.Partition X → Nat
  part : GenerativeViability.Core.Partition X
  env : FourWallEnvelope
  floor_eq : env.floor = plant.floor
  floor_pos : 0 < env.floor
  floor_le_res : env.floor ≤ env.reserve
  burden_eq : GenerativeViability.Core.worstTotalBurden xs acts plant.stepDebit ifaceDraw part =
    .fin (env.coarseDraw + env.ifaceDraw)
  tower : BipolarTower
  formation : ScopeOrderFormation.EndogenousOrder.ReserveFormation EvoNode
  mind : CapturedMindState
  mind_res_eq : mind.reserve = env.reserve
  locus : OpenLocusValueState
  locus_res_eq : locus.reserve = env.remainingReserve

/-- Mind state after the four-wall draw (`env.totalDraw`) followed by Channel B de-identification
and Channel C non-coercive mirroring (`OrderCondensation.AwakeningPhaseTransition`). -/
def ScopeOrderFourWallSystem.postDrawMind {X Act : Type} (S : ScopeOrderFourWallSystem X Act) :
    CapturedMindState :=
  mirrorStep (deidentify { S.mind with reserve := S.mind.reserve - S.env.totalDraw })

set_option genInjectivity false in
/-- Exact four-pillar threshold condition on `ScopeOrderFourWallSystem`:
1. `fourWallClear`: unified four-wall headroom inequality `S.env.withinEnvelope`;
2. `residualActive`: positive residual drive enabling non-coercive awakening (`0 < S.mind.residualDrive`);
3. `openLocusUnclosed`: Level-2 scalar closure refused (`scalarClosed = false`, not `.collapsedCapture`);
4. `wideScopeRelevant`: reciprocal external partner `.ext` remains in `EndoRelevantAt 1`. -/
structure UnifiedThresholdCleared {X Act : Type} (S : ScopeOrderFourWallSystem X Act) : Prop where
  fourWallClear : S.env.withinEnvelope
  residualActive : 0 < S.mind.residualDrive
  openLocusUnclosed : S.locus.scalarClosed = false ∧ S.locus.status ≠ .collapsedCapture
  wideScopeRelevant : S.formation.EndoRelevantAt 1 .ext

set_option genInjectivity false in
/-- Exact four-pillar sustained dynamical viability bundle on `ScopeOrderFourWallSystem`:
1. All-carrier `DiverseReinstantiation` on `bipolarConeWeb` at `effectiveConeReserve S.env`;
2. Awakened `Viability.Kernel` & `OpenFuture` on `S.postDrawMind`;
3. Living `OPEN_LOCUS` `Viability.Kernel` & `OpenFuture` on `S.locus`, breaking `ClosedCapture.Unread`;
4. Unenclosed diagonal unfolding of `S.tower` at every future offset `k`;
5. Active reciprocal scope inclusion `S.formation.EndoRelevantAt 1 .ext`. -/
structure UnifiedSustainedViability {X Act : Type} (S : ScopeOrderFourWallSystem X Act) : Prop where
  allCarrierDiverse : ∀ x, x ∈ S.xs →
    DiverseReinstantiation (bipolarConeWeb S.plant S.xs S.acts S.ifaceDraw S.part
        (fun _ => effectiveConeReserve S.env))
      Prod.fst (fun t _ => Witnesses.isEvenNat t) x
  awakeViableAndOpen : EarlyAwakeningViableAndOpen S.env.floor S.postDrawMind
  locusViableAndOpen : LivingLocusViableAndOpen S.env.floor S.locus
  noLevel2Unread : ¬ ClosedCapture.Unread (ClosedCapture.join metaVirtueStep metaLossStep) openLocusLossRead
  towerOpenUnfolding : ∀ k : Nat,
    ¬ Says S.tower.agency.same (S.tower.agency.family S.tower.agency.localStage)
      (gap S.tower.agency.shift (S.tower.agency.family (S.tower.agency.localStage + k)))
  wideScopeActive : S.formation.EndoRelevantAt 1 .ext

theorem postDrawMind_locked_false_requires_residual {X Act : Type}
    (S : ScopeOrderFourWallSystem X Act) (hStartLocked : S.mind.locked = true)
    (hUnlocked : S.postDrawMind.locked = false) :
    0 < S.mind.residualDrive := by
  cases hRes : S.mind.residualDrive with
  | zero =>
    have hCond : (Nat.blt 0 (deidentify { S.mind with reserve := S.mind.reserve - S.env.totalDraw }).residualDrive &&
        !(deidentify { S.mind with reserve := S.mind.reserve - S.env.totalDraw }).selfIdentifiesWithProxy) = false := by
      change (Nat.blt 0 S.mind.residualDrive && !false) = false
      rw [hRes]
      rfl
    have hBlk := mirrorStep_of_blocked
      (deidentify { S.mind with reserve := S.mind.reserve - S.env.totalDraw }) hCond
    have hStillLocked : S.postDrawMind.locked = true := by
      unfold ScopeOrderFourWallSystem.postDrawMind
      rw [hBlk]
      exact hStartLocked
    exact False.elim (Bool.noConfusion (hStillLocked.symm.trans hUnlocked))
  | succ k => exact Nat.zero_lt_succ k

/-- **Grand Cross-Mainline Mother Equivalence (`unified_scope_order_fourWall_cone_iff`, `0` axioms):**
From a captured initial state (`S.mind.locked = true`), sustained cross-carrier `DiverseReinstantiation`,
awakened `Viability.Kernel` & `OpenFuture`, anti-meta-capture `OPEN_LOCUS`, open-tower non-degeneration,
and wide reciprocal scope hold **if and only if** the coupled system clears `S.env.withinEnvelope`,
retains `0 < S.mind.residualDrive`, refuses Level-2 scalar closure, and keeps `.ext` in
`S.formation.EndoRelevantAt 1`. -/
theorem unified_scope_order_fourWall_cone_iff {X Act : Type}
    (S : ScopeOrderFourWallSystem X Act) (hStartLocked : S.mind.locked = true) :
    UnifiedSustainedViability S ↔ UnifiedThresholdCleared S := by
  constructor
  · intro hSust
    have hEnv : S.env.withinEnvelope :=
      (fourWall_withinEnvelope_iff_all_diverse_effective S.plant S.xs_ne S.acts S.ifaceDraw S.part
        S.env S.floor_eq S.floor_pos S.burden_eq).mpr hSust.allCarrierDiverse
    have hAwakeGuard : awakeViableGuard S.env.floor S.postDrawMind :=
      hSust.awakeViableAndOpen.1 S.postDrawMind (Reach.refl _ _)
    have hResPos : 0 < S.mind.residualDrive :=
      postDrawMind_locked_false_requires_residual S hStartLocked hAwakeGuard.2.1
    have hLocusInv : OpenLocusValueInvariant S.env.floor S.locus :=
      hSust.locusViableAndOpen.1 S.locus (Reach.refl _ _)
    exact ⟨hEnv, hResPos, ⟨hLocusInv.2.1, hLocusInv.2.2⟩, hSust.wideScopeActive⟩
  · intro hClr
    have hDiv :=
      (fourWall_withinEnvelope_iff_all_diverse_effective S.plant S.xs_ne S.acts S.ifaceDraw S.part
        S.env S.floor_eq S.floor_pos S.burden_eq).mp hClr.fourWallClear
    have hPostFloor : S.env.floor ≤ S.env.remainingReserve :=
      Eq.subst (motive := fun r => S.env.floor ≤ r) S.env.remainingReserve_eq_seq_sub
        ((unified_four_wall_headroom_iff S.env S.floor_pos S.floor_le_res).mp hClr.fourWallClear)
    have hMindPre : S.env.floor ≤ S.mind.reserve - S.env.totalDraw := by
      rw [S.mind_res_eq]
      exact hPostFloor
    have hNoRet : OrderCondensation.NoReturnAt S.env.floor (S.mind.reserve + 1) S.mind := by
      unfold OrderCondensation.NoReturnAt
      rw [Becoming.sub_eq_zero_of_le (Nat.le_succ S.mind.reserve)]
      exact S.floor_pos
    have hAwake := early_awakening_before_no_return_restores_viability_and_open_future
      S.env.floor (S.mind.reserve + 1) S.env.totalDraw S.mind hNoRet hMindPre hClr.residualActive
    have hLocusInv : OpenLocusValueInvariant S.env.floor S.locus := by
      refine ⟨?_, hClr.openLocusUnclosed.1, hClr.openLocusUnclosed.2⟩
      rw [S.locus_res_eq]
      exact hPostFloor
    have hOpen := open_locus_value_invariant_prevents_meta_capture S.env.floor S.locus hLocusInv
    have hTower : ∀ k : Nat,
        ¬ Says S.tower.agency.same (S.tower.agency.family S.tower.agency.localStage)
          (gap S.tower.agency.shift (S.tower.agency.family (S.tower.agency.localStage + k))) :=
      fun k => (S.tower.unfolding_never_closes k).2.1
    exact ⟨hDiv, hAwake.2, ⟨hOpen.1, hOpen.2.1⟩, hOpen.2.2, hTower, hClr.wideScopeRelevant⟩

set_option genInjectivity false in
/-- Deadline-indexed threshold bundle replacing `S.env.withinEnvelope` with exact `CutAt`
turnaround clearance `t + δ < N`. -/
structure TurnaroundCleared {X Act : Type} (S : ScopeOrderFourWallSystem X Act)
    (N t δ : Nat) : Prop where
  inTime : t + δ < N
  residualActive : 0 < S.mind.residualDrive
  openLocusUnclosed : S.locus.scalarClosed = false ∧ S.locus.status ≠ .collapsedCapture
  wideScopeRelevant : S.formation.EndoRelevantAt 1 .ext

/-- **Exact Turnaround `CutAt` Folding Equivalence (`unified_fold_iff_turnaround_in_cutAt`, `0` axioms):**
Under any deadline cut `cut : CutAt (lagReserveViable S.env) N` with `S.env.lagSteps = t + δ`,
`UnifiedSustainedViability S` holds if and only if turnaround clears `t + δ < N` alongside
positive residual drive, unclosed `OPEN_LOCUS`, and active reciprocal scope. -/
theorem unified_fold_iff_turnaround_in_cutAt {X Act : Type}
    (S : ScopeOrderFourWallSystem X Act) (hStartLocked : S.mind.locked = true)
    {N t δ : Nat} (cut : CutAt (lagReserveViable S.env) N) (hSteps : S.env.lagSteps = t + δ) :
    UnifiedSustainedViability S ↔ TurnaroundCleared S N t δ := by
  have hCutIff := lag_turnaround_fits_cutAt S.env S.floor_pos S.floor_le_res cut hSteps
  refine (unified_scope_order_fourWall_cone_iff S hStartLocked).trans ?_
  exact ⟨fun h => ⟨hCutIff.mp h.fourWallClear, h.residualActive, h.openLocusUnclosed, h.wideScopeRelevant⟩,
    fun h => ⟨hCutIff.mpr h.inTime, h.residualActive, h.openLocusUnclosed, h.wideScopeRelevant⟩⟩

set_option genInjectivity false in
/-- Combined eternal `Modal.Gfp` four-wall invariance and OLG transitive scope lifting past
finite lifespan `C.tau`. -/
structure StationaryFourWallOlgViability {X U : Type}
    (P : Process X U) (env : X → FourWallEnvelope)
    (C : OverlapHandoffCoupling) (n W : Nat) : Prop where
  gfpCert : ∀ x, (env x).withinEnvelope →
    Gfp (guardBoxOp (procStepRel P) (fun z => (env z).floor ≤ (env z).remainingReserve)) x
  traceSafe : ∀ x x' as, (env x).withinEnvelope → Trace P x as x' →
    (env x').floor ≤ (env x').remainingReserve
  olgCourseViable : (olgFormation C n W).CourseViable (olgScope C.handoff n)
  olgPastOwnEnd : ∀ k : Nat, C.tau ≤ k → k ≤ W → (olgFormation C n W).EndoRelevantAt 1 (n + k)

/-- **Stationary Four-Wall `Modal.Gfp` × OLG Transitive Scope Lift (`unified_fold_olg_gfp_viability`, `0` axioms):**
Joins `BipolarOpenTower.FourWall.unified_four_wall_certifies_gfp` with
`Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olg_transitive_scope_lifts_past_own_end`:
stationary four-wall closure certifies eternal `Modal.Gfp` reserve viability while unbroken OLG
handoffs lift endogenous scope past finite lifespan `C.tau` without adding any normative axiom. -/
theorem unified_fold_olg_gfp_viability {X U : Type}
    (P : Process X U) (env : X → FourWallEnvelope)
    (hPos : ∀ x, 0 < (env x).floor)
    (hInit : ∀ x, (env x).floor ≤ (env x).reserve)
    (hStationary : ∀ x u x', P.step x u x' → (env x).withinEnvelope → (env x').withinEnvelope)
    (C : OverlapHandoffCoupling) (n W : Nat) (hW : 1 ≤ W)
    (hChain : ∀ g : Nat, n ≤ g → C.handoff g = true) :
    StationaryFourWallOlgViability P env C n W := by
  have hGfp := unified_four_wall_certifies_gfp P env hPos hInit hStationary
  have hOlg := (olg_transitive_scope_lifts_past_own_end C n hChain).2.2 W hW
  exact ⟨hGfp.2.1, hGfp.2.2, hOlg.1, hOlg.2⟩

/-! ## Section 3: Sharp Phase Boundaries & Non-Trivial Obstructions -/

/-- Concrete two-carrier plant (`Bool × Bool` state-action arena) with `floor = 2`,
unit step draw (`1`) on matching actions, and infeasible mismatched actions. -/
def foldWitnessPlant : GenerativeViability.Core.Plant Bool Bool where
  next x _ := x
  stepDraw _ _ := 1
  renewal _ _ := 2
  infeasible x a := match x with
    | false => a
    | true => !a
  floor := 2

/-- Fine separating partition on `Bool` (`false ↦ 0`, `true ↦ 1`, `boundarySize = 2`). -/
def foldWitnessPart : GenerativeViability.Core.Partition Bool where
  obs b := if b then 1 else 0
  boundarySize := 2

/-- Interface upkeep equal to `O.boundarySize` (evaluates to `2` on `foldWitnessPart`, `1` on
single-class partitions). -/
def foldWitnessIface (O : GenerativeViability.Core.Partition Bool) : Nat :=
  O.boundarySize

/-- Single-class partition of `foldWitnessPlant` with `boundarySize = 1` for exact burden `1 + 1 = 2`
when paired with a uniform plant. -/
def uniformFoldPlant : GenerativeViability.Core.Plant Bool Bool where
  next x _ := x
  stepDraw _ _ := 1
  renewal _ _ := 2
  infeasible _ _ := false
  floor := 2

def uniformFoldPart : GenerativeViability.Core.Partition Bool where
  obs _ := 0
  boundarySize := 1

theorem uniformFoldPlant_burden :
    GenerativeViability.Core.worstTotalBurden [false, true] [false, true]
      uniformFoldPlant.stepDebit foldWitnessIface uniformFoldPart = .fin (1 + 1) := rfl

theorem foldWitnessPlant_burden :
    GenerativeViability.Core.worstTotalBurden [false, true] [false, true]
      foldWitnessPlant.stepDebit foldWitnessIface foldWitnessPart = .fin (1 + 2) := rfl

/-- Concrete viable state (`loss = 0`) for the counting-proxy flood witness. -/
def naiveSafeState : TradeoffState := ⟨1, 0, 2, 1⟩

/-- Concrete floor-breaching state (`loss = 1`) for the counting-proxy flood witness. -/
def naiveBreachState : TradeoffState := ⟨1, 1, 1, 2⟩

/-- Concrete four-wall envelope passing the naive two-wall check (`4 ≤ 6`) yet breaching the
unified four-wall inequality under lag (`2 + 1 + 1 + 2 * 2 + 0 = 8 > 6`). -/
def naiveLagBreachedEnvelope : FourWallEnvelope where
  floor := 2
  reserve := 6
  coarseDraw := 1
  ifaceDraw := 1
  lagSteps := 2
  lagRate := 2
  pooledDeficit := 0

set_option genInjectivity false in
/-- Constructive witness bundling BOTH ways naive feasibility fails genuine unified recurrence:
1. Counting/proxy flood & dictatorial flattening collapse (`OrderCondensation`): passes scalar
   `StrictOrder` acyclicity while swamping loss and collapsing `Viability.Kernel`, whereas
   `tradeVetoOrder` resists every proxy flood;
2. Naive two-wall feasibility (`floor + (coarseDraw + ifaceDraw) ≤ reserve`) + monotonic Level-2
   `virtueProxy` growth (`metaCaptureOrbit`) YET breaches `FourWallEnvelope.withinEnvelope`,
   destroys effective-reserve all-carrier `DiverseReinstantiation`, and stays Level-2 `Locked`
   with unbounded uncounted loss. -/
structure NaiveFeasibilityCollapseWitness : Prop where
  proxySwamped : ∀ P : Nat, naiveSafeState.proxy + 5 * naiveBreachState.loss + 1 ≤ P →
    hasLoss { naiveBreachState with proxy := P } ∧
    linearTradeoffPref 1 5 naiveSafeState { naiveBreachState with proxy := P }
  vetoResists : ResistsAllProxyFloods naiveSafeState naiveBreachState
  dictatorialAcyclicYetDrains :
    EvaluativeIndependence.StrictOrder (dictatorialFlatten triBundle.drive1Val) ∧
    ¬ Viability.Kernel (optProc triBundle .binge) (fun r => triBundle.floor ≤ r) 4
  twoWallNaivePasses : naiveLagBreachedEnvelope.floor +
    (naiveLagBreachedEnvelope.coarseDraw + naiveLagBreachedEnvelope.ifaceDraw) ≤
    naiveLagBreachedEnvelope.reserve
  fourWallFails : ¬ naiveLagBreachedEnvelope.withinEnvelope
  effectiveRecurrenceBroken : ¬ (∀ x, x ∈ [false, true] →
    DiverseReinstantiation
      (bipolarConeWeb uniformFoldPlant [false, true] [false, true] foldWitnessIface uniformFoldPart
        (fun _ => effectiveConeReserve naiveLagBreachedEnvelope))
      Prod.fst (fun t _ => Witnesses.isEvenNat t) x)
  level2MetaCaptured : ∀ t : Nat,
    t ≤ (metaCaptureOrbit (fun _ => true) 1 0 t).1.2 ∧
    RuleCapture.Locked boolLePreorder (fun g => g = true) metaClosedRule
      ((metaCaptureOrbit (fun _ => true) 1 0 t).1.1, (metaCaptureOrbit (fun _ => true) 1 0 t).2)

/-- **Obstruction 1 — Meta-Capture & Counting Collapse Inside Naive Feasibility
(`meta_capture_and_counting_collapse_inside_naive_feasibility`, `0` axioms):**
Constructively witnesses how both counting-only proxies (even with faithful seeing) and naive
two-wall + Level-2 virtue-proxy checks pass local criteria while collapsing either order
condensation or the unified four-wall envelope and destroying all-carrier `DiverseReinstantiation`. -/
theorem meta_capture_and_counting_collapse_inside_naive_feasibility :
    NaiveFeasibilityCollapseWitness := by
  have hSwamp := linear_tradeoff_swamped_by_proxy_flood 1 5 (Nat.zero_lt_succ 0)
    naiveSafeState naiveBreachState rfl (Nat.zero_lt_succ 0)
  have hVeto := (veto_guarded_order_strict_and_resists_proxy_flood
    floorViable paretoAbove paretoAbove_strictOrder naiveSafeState naiveBreachState rfl
    (Nat.zero_lt_succ 0)).2.2
  have hDict := dictatorial_flattening_smooth_yet_drains_floor 4
  have hTwoPasses : naiveLagBreachedEnvelope.floor +
      (naiveLagBreachedEnvelope.coarseDraw + naiveLagBreachedEnvelope.ifaceDraw) ≤
      naiveLagBreachedEnvelope.reserve :=
    Nat.le_add_right 4 2
  have hFourFails : ¬ naiveLagBreachedEnvelope.withinEnvelope :=
    fun hEnv => Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_succ 6)) hEnv
  have hNoDiv : ¬ (∀ x, x ∈ [false, true] →
      DiverseReinstantiation
        (bipolarConeWeb uniformFoldPlant [false, true] [false, true] foldWitnessIface uniformFoldPart
          (fun _ => effectiveConeReserve naiveLagBreachedEnvelope))
        Prod.fst (fun t _ => Witnesses.isEvenNat t) x) := by
    intro hDiv
    have hEnv := (fourWall_withinEnvelope_iff_all_diverse_effective
      uniformFoldPlant (xs := [false, true]) (fun h => nomatch h) [false, true] foldWitnessIface
      uniformFoldPart naiveLagBreachedEnvelope rfl (Nat.zero_lt_succ 1) uniformFoldPlant_burden).mpr hDiv
    exact hFourFails hEnv
  have hMeta : ∀ t : Nat,
      t ≤ (metaCaptureOrbit (fun _ => true) 1 0 t).1.2 ∧
      RuleCapture.Locked boolLePreorder (fun g => g = true) metaClosedRule
        ((metaCaptureOrbit (fun _ => true) 1 0 t).1.1, (metaCaptureOrbit (fun _ => true) 1 0 t).2) := by
    intro t
    have hL2 := scalarizing_awakening_recreates_level2_closed_capture (fun _ => true) 1 0 t
    rw [Nat.zero_add] at hL2
    exact ⟨hL2.1, hL2.2.1⟩
  exact ⟨hSwamp, hVeto, ⟨hDict.1, hDict.2.2.2⟩, hTwoPasses, hFourFails, hNoDiv, hMeta⟩

set_option genInjectivity false in
/-- Outcome bundle for the endogenous scope contraction feedback trap. -/
structure ContractionFeedbackTrapOutcome (cfg : CouplingTrapModel) (H : HysteresisModel)
    (pSeq : Nat → Nat) (hInitState : HystState) (shockThreshold : Nat)
    (s₀ : CapturedMindState) (E : FourWallEnvelope) : Prop where
  linkSevered : (coEvolveTrapStep cfg ⟨true, cfg.initRes⟩).coupled = false
  extZeroReturn : ZeroReturnAtAllHorizons (severedTrapFormation cfg) .ext
  scopeContracted : EvaluativeIndependence.ScopeLt
    (fun (_ : Unit) (_ : Nat) (x : EvoNode) =>
      x ∈ (severedTrapFormation cfg).items ∧ (severedTrapFormation cfg).EndoRelevantAt 1 x)
    (fun (_ : Unit) (_ : Nat) (x : EvoNode) =>
      x ∈ (coupledTrapFormation cfg).items ∧ (coupledTrapFormation cfg).EndoRelevantAt 1 x)
  hysteresisLockedOut : ∀ t : Nat, ¬ WideEquilibrium H (hystOrbit H pSeq hInitState t)
  lateShockFailsKernel : ¬ Viability.Kernel (painShockProc shockThreshold) (fun s => H.floor ≤ s.reserve) s₀
  fourWallBreached : ¬ E.withinEnvelope ∧ E.remainingReserve < E.floor

/-- **Obstruction 2 — Endogenous Scope Contraction Feedback Trap (`endogenous_contraction_feedback_trap`, `0` axioms):**
When interface/lag pressure pushes four-wall slack negative (`E.headroom < E.totalDraw`), short-horizon
severing beats sustaining (`CouplingTrapModel`), hysteresis blocks rebuilding, and post-contraction
drain hits `NoReturnAt` before pain-shock (`T_nr ≤ shockThreshold`), endogenous coupling contraction
severs `.ext`, locks out `WideEquilibrium`, collapses late-shock `Viability.Kernel`, and breaches `E`. -/
theorem endogenous_contraction_feedback_trap
    (cfg : CouplingTrapModel) (H : HysteresisModel) (pSeq : Nat → Nat) (hInitState : HystState)
    (hCoupFalse : hInitState.coupled = false)
    (hHystRegime : H.horizon < H.freeRideLag ∨ H.cSever < H.severThresh ∨ ∀ t, pSeq t ≤ H.pertBound)
    (T_nr shockThreshold : Nat) (s₀ : CapturedMindState)
    (hLock : s₀.locked = true) (hLoss0 : s₀.lossAccrued = 0)
    (hNoRet : OrderCondensation.NoReturnAt H.floor T_nr s₀) (hPast : T_nr ≤ shockThreshold)
    (E : FourWallEnvelope) (hPos : 0 < E.floor) (hInitE : E.floor ≤ E.reserve)
    (hExceed : E.headroom < E.totalDraw) :
    ContractionFeedbackTrapOutcome cfg H pSeq hInitState shockThreshold s₀ E := by
  have hTrap := endogenous_decoupling_wall_building_trap cfg
  have hHyst := hysteresis_irreversible_contraction_wall H hInitState pSeq hCoupFalse hHystRegime cfg.initRes
  have hLate := pain_shock_awakening_past_no_return_fails_viability
    H.floor T_nr shockThreshold s₀ hLock hLoss0 hNoRet hPast
  have hBr := breach_from_headroom_exceeded E hPos hInitE hExceed
  exact ⟨hTrap.1.2, hTrap.2.1.1, hTrap.2.2, hHyst.2.1, hLate.2.2, hBr⟩

set_option genInjectivity false in
/-- Outcome bundle for seeing-to-condensation widening restoration. -/
structure WideningRestorationOutcome {Agent X Act : Type}
    (M : RecipNetworkModel Agent) (sSeed : NetState Agent) (initRes : Nat)
    (floor t_wake : Nat) (sMind : CapturedMindState) (locus : OpenLocusValueState)
    (P : GenerativeViability.Core.Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (E_wide : FourWallEnvelope) : Prop where
  wideScopeLocked : ModalLocked (netStepRel M) (fun st => M.floor ≤ st.res) (WideLockInvariant M)
  spreadOneStep : WideLockInvariant M (netStep M sSeed)
  extEnteredScope : (wideLockedFormation M.floor initRes (M.bRecip - M.cSustain)).EndoRelevantAt 1 .ext
  increasingInOwn : Weighting.IncreasingInOwn evoItems evoWideScope
    (RevealedPref (horizonViabilityPolicy (wideLockedFormation M.floor initRes (M.bRecip - M.cSustain)) 1))
  earlyAwakeRestored : EarlyAwakeningViableAndOpen floor
    (mirrorStep (deidentify { sMind with reserve := sMind.reserve - t_wake }))
  openLocusRestored : LivingLocusViableAndOpen floor locus
  diverseRestored : ∀ x, x ∈ xs →
    DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O (fun _ => effectiveConeReserve E_wide))
      Prod.fst (fun t _ => Witnesses.isEvenNat t) x

/-- **Positive Phase Law — Seeing-to-Condensation Widening Restoration (`seeing_to_condensation_widening_restoration`, `0` axioms):**
When assortative reciprocation clears `cSustain + rSever < bRecip`, early de-identification +
mirroring occurs before `NoReturnAt` with `0 < residualDrive`, `OpenLocusValueInvariant` holds, and
the widened four-wall envelope clears `E_wide.withinEnvelope`, wide scope locks into `Modal.Gfp`,
awakening & `OPEN_LOCUS` restore `Viability.Kernel` + `OpenFuture`, and all-carrier
`DiverseReinstantiation` is restored. -/
theorem seeing_to_condensation_widening_restoration {Agent X Act : Type}
    (M : RecipNetworkModel Agent) (hAssort : AssortativeClosed M)
    (sSeed : NetState Agent) (hSeedRes : M.floor ≤ sSeed.res)
    (hSeedIface : ∀ a, M.inWide a = true → M.hasAssortativeInterface sSeed.coupled a = true)
    (initRes : Nat) (hInitRes : M.floor ≤ initRes)
    (floor T_nr t_wake : Nat) (sMind : CapturedMindState)
    (hNoRet : OrderCondensation.NoReturnAt floor T_nr sMind)
    (hFloorPre : floor ≤ sMind.reserve - t_wake)
    (hResPos : 0 < sMind.residualDrive)
    (locus : OpenLocusValueState) (hLocus : OpenLocusValueInvariant floor locus)
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (E_wide : FourWallEnvelope)
    (hFloor : E_wide.floor = P.floor) (hPos : 0 < E_wide.floor)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O =
      .fin (E_wide.coarseDraw + E_wide.ifaceDraw))
    (hWideEnv : E_wide.withinEnvelope) :
    WideningRestorationOutcome M sSeed initRes floor t_wake sMind locus P xs acts ifaceDraw O E_wide := by
  have hRecip := endogenous_reciprocation_spread_and_lock_threshold M hAssort sSeed hSeedRes hSeedIface
    initRes hInitRes
  have hEarly := early_awakening_before_no_return_restores_viability_and_open_future
    floor T_nr t_wake sMind hNoRet hFloorPre hResPos
  have hOpen := open_locus_value_invariant_prevents_meta_capture floor locus hLocus
  have hDiv := (fourWall_withinEnvelope_iff_all_diverse_effective P hNe acts ifaceDraw O E_wide
    hFloor hPos hBurden).mp hWideEnv
  exact ⟨hRecip.1.1, hRecip.1.2, hRecip.2.1.1, hRecip.2.2, hEarly.2, ⟨hOpen.1, hOpen.2.1⟩, hDiv⟩

/-- Concrete overstretched envelope failing four-wall headroom (`totalDraw = 9 > 8 = headroom`). -/
def trappedOverstretchedEnvelope : FourWallEnvelope where
  floor := 2
  reserve := 10
  coarseDraw := 3
  ifaceDraw := 3
  lagSteps := 2
  lagRate := 1
  pooledDeficit := 1

/-- Concrete widened balanced envelope clearing all four walls (`2 + 1 + 2 + 1 * 1 + 1 = 7 ≤ 10`). -/
def widenedBalancedEnvelope : FourWallEnvelope where
  floor := 2
  reserve := 10
  coarseDraw := 1
  ifaceDraw := 2
  lagSteps := 1
  lagRate := 1
  pooledDeficit := 1

theorem widenedBalancedEnvelope_within : widenedBalancedEnvelope.withinEnvelope :=
  Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))

/-- Concrete captured mind state starting with `reserve = 4`, `residualDrive = 1`, `locked = true`. -/
def contrastMindInit : CapturedMindState where
  reserve := 4
  proxy := 0
  lossAccrued := 0
  locked := true
  selfIdentifiesWithProxy := true
  residualDrive := 1

/-- Concrete living `OPEN_LOCUS` value state with `reserve = 5`, `scalarClosed = false`. -/
def contrastLocusLive : OpenLocusValueState where
  status := .liveCondensation
  reserve := 5
  lossAccrued := 0
  scalarClosed := false

/-- **Concrete Phase Contrast Witness (`contraction_trap_vs_widening_restoration_witness`, `0` axioms):**
Constructively inhabits BOTH sides of the scope-condensation-four-wall phase boundary on concrete
`Nat` parameters (`wallTrapWitnessModel` / `hystWitnessModel` / `trappedOverstretchedEnvelope` vs.
`evoRecipNetwork` / `widenedBalancedEnvelope`). -/
theorem contraction_trap_vs_widening_restoration_witness (pSeq : Nat → Nat)
    (hSmall : ∀ t, pSeq t ≤ 1) :
    ContractionFeedbackTrapOutcome wallTrapWitnessModel hystWitnessModel pSeq ⟨false, 4⟩ 4
      contrastMindInit trappedOverstretchedEnvelope ∧
    WideningRestorationOutcome evoRecipNetwork ⟨evoCoreScope, 4⟩ 4 2 1 contrastMindInit
      contrastLocusLive foldWitnessPlant [false, true] [false, true] foldWitnessIface
      foldWitnessPart widenedBalancedEnvelope := by
  have hTrap := endogenous_contraction_feedback_trap wallTrapWitnessModel hystWitnessModel pSeq
    ⟨false, 4⟩ rfl (Or.inr (Or.inr hSmall)) 3 4 contrastMindInit rfl rfl
    (Nat.lt_succ_self 1) (Nat.le_succ 3) trappedOverstretchedEnvelope
    (Nat.zero_lt_succ 1) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8)))
    (Nat.lt_succ_self 8)
  have hSeedIface : ∀ a, evoRecipNetwork.inWide a = true →
      evoRecipNetwork.hasAssortativeInterface evoCoreScope a = true := by
    intro a ha
    cases a with
    | center => rfl
    | localFeeder => rfl
    | ext => rfl
    | oneWay => exact Bool.noConfusion ha
  have hLocusInv : OpenLocusValueInvariant 2 contrastLocusLive :=
    ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)), rfl, fun h => LivingLocusStatus.noConfusion h⟩
  have hRestore := seeing_to_condensation_widening_restoration evoRecipNetwork
    evoRecipNetwork_assortativeClosed ⟨evoCoreScope, 4⟩
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))) hSeedIface 4
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))) 2 3 1 contrastMindInit
    (Nat.lt_succ_self 1) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
    (Nat.zero_lt_succ 0) contrastLocusLive hLocusInv
    foldWitnessPlant (xs := [false, true]) (fun h => nomatch h) [false, true] foldWitnessIface
    foldWitnessPart widenedBalancedEnvelope rfl (Nat.zero_lt_succ 1) foldWitnessPlant_burden
    widenedBalancedEnvelope_within
  exact ⟨hTrap, hRestore⟩

/-! ## Section 4: Exact Carrier-Independence & Structural Recurrence Lift -/

/-- **Plural Role-Recurrence Carrier Translation (`roleDiverseReinstantiation_rename`, `0` axioms):**
Strengthens `StructuralRecurrence.roleClassUnceasing_rename` to full `RoleDiverseReinstantiation`:
any constant carrier bijection `(old, new)` preserves plural role-class reinstantiation identically. -/
theorem roleDiverseReinstantiation_rename {F F' C Ctx : Type}
    (W : Becoming.Web F C) (E : Becoming.«际» F) (ctx : Nat → F → Ctx)
    (old : F' → F) (new : F → F')
    (old_new : ∀ f, old (new f) = f) (new_old : ∀ x, new (old x) = x)
    (x₀ : F') :
    RoleDiverseReinstantiation
        (W.reidentify (Becoming.Reidentify.rename old new old_new new_old))
        (fun x y => E (old x) (old y)) (fun t y => ctx t (old y)) x₀ ↔
      RoleDiverseReinstantiation W E ctx (old x₀) := by
  constructor
  · intro hDiv N
    match hDiv N with
    | ⟨t₁, t₂, y₁, y₂, hLe₁, hLe₂, hE₁, hE₂, hA₁, hA₂, hNe⟩ =>
      exact ⟨t₁, t₂, old y₁, old y₂, hLe₁, hLe₂, hE₁, hE₂, hA₁, hA₂, hNe⟩
  · intro hDiv N
    match hDiv N with
    | ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, hE₁, hE₂, hA₁, hA₂, hNe⟩ =>
      have hE₁' : E (old x₀) (old (new f₁)) :=
        Eq.subst (motive := fun z => E (old x₀) z) (old_new f₁).symm hE₁
      have hE₂' : E (old x₀) (old (new f₂)) :=
        Eq.subst (motive := fun z => E (old x₀) z) (old_new f₂).symm hE₂
      have hA₁' : (W.reidentify (Becoming.Reidentify.rename old new old_new new_old)).Arises t₁ (new f₁) :=
        Eq.subst (motive := fun z => W.Arises t₁ z) (old_new f₁).symm hA₁
      have hA₂' : (W.reidentify (Becoming.Reidentify.rename old new old_new new_old)).Arises t₂ (new f₂) :=
        Eq.subst (motive := fun z => W.Arises t₂ z) (old_new f₂).symm hA₂
      have hNe' : ctx t₁ (old (new f₁)) ≠ ctx t₂ (old (new f₂)) := by
        rw [old_new f₁, old_new f₂]
        exact hNe
      exact ⟨t₁, t₂, new f₁, new f₂, hLe₁, hLe₂, hE₁', hE₂', hA₁', hA₂', hNe'⟩

/-- **Order-Condensation Translation Invariance (`reflectiveCondensation_preserved_under_translation`, `0` axioms):**
Any translation `φ : α → β` preserving `floorOk` and both drive valuations preserves
`OrderCondensation.reflectiveCondensation` (`VetoGuardedOrder`) identically in both directions. -/
theorem reflectiveCondensation_preserved_under_translation {α β : Type}
    (B₁ : DriveBundle α) (B₂ : DriveBundle β) (φ : α → β)
    (hFloor : ∀ x, B₁.floorOk x ↔ B₂.floorOk (φ x))
    (hD1 : ∀ x, B₂.drive1Val (φ x) = B₁.drive1Val x)
    (hD2 : ∀ x, B₂.drive2Val (φ x) = B₁.drive2Val x)
    (x y : α) :
    reflectiveCondensation B₁ x y ↔ reflectiveCondensation B₂ (φ x) (φ y) := by
  unfold reflectiveCondensation VetoGuardedOrder bundlePareto
  rw [hD1 x, hD1 y, hD2 x, hD2 y]
  constructor
  · intro h
    cases h with
    | inl hVeto => exact Or.inl ⟨fun hfx => hVeto.1 ((hFloor x).mpr hfx), (hFloor y).mp hVeto.2⟩
    | inr hPar => exact Or.inr ⟨(hFloor x).mp hPar.1, (hFloor y).mp hPar.2.1, hPar.2.2⟩
  · intro h
    cases h with
    | inl hVeto => exact Or.inl ⟨fun hfx => hVeto.1 ((hFloor x).mp hfx), (hFloor y).mpr hVeto.2⟩
    | inr hPar => exact Or.inr ⟨(hFloor x).mpr hPar.1, (hFloor y).mpr hPar.2.1, hPar.2.2⟩

set_option genInjectivity false in
/-- Bundled carrier-independence lift across role re-identification, absorbing seat simulation,
and drive-bundle order-condensation translation. -/
structure CarrierIndependenceLiftResult {X Act F' S' A' Q' B' α β : Type}
    (S : ScopeOrderFourWallSystem X Act)
    (old : F' → X × Bool) (new : X × Bool → F')
    (old_new : ∀ f, old (new f) = f) (new_old : ∀ y, new (old y) = y)
    (P' : Process S' A') (R' : Process Q' B')
    (guardS : S' → Prop) (s0 : S')
    (B₁ : DriveBundle α) (B₂ : DriveBundle β) (φ : α → β) : Prop where
  liftedRoleDiverse : ∀ y₀ : F', (old y₀).1 ∈ S.xs →
    RoleDiverseReinstantiation
      ((bipolarConeWeb S.plant S.xs S.acts S.ifaceDraw S.part (fun _ => effectiveConeReserve S.env)).reidentify
        (Becoming.Reidentify.rename old new old_new new_old))
      (fun u v => (old u).1 = (old v).1)
      (fun t _ => Witnesses.isEvenNat t) y₀
  liftedGfpViable : Gfp (guardBoxOp (procStepRel P') guardS) s0 ∧
    (∀ s', (∃ as, Trace P' s0 as s') → guardS s')
  condensationInvariance : ∀ x y : α,
    reflectiveCondensation B₁ x y ↔ reflectiveCondensation B₂ (φ x) (φ y)
  sourceGfpReserve : S.env.floor ≤ S.env.remainingReserve

/-- **Grand Carrier-Independence & Structural Recurrence Lift (`unified_cone_carrier_independence_lift`, `0` axioms):**
Once `S : ScopeOrderFourWallSystem X Act` clears `UnifiedThresholdCleared S`, ANY role-preserving
carrier translation `(old, new)`, ANY absorbing-radius `ApproxSeatSim` from a four-wall-viable
reference process `R'` into an alternative carrier process `P'`, and ANY floor/drive-preserving
translation `φ` preserve plural `RoleDiverseReinstantiation`, eternal `Modal.Gfp` viability, and
second-order `reflectiveCondensation`. -/
theorem unified_cone_carrier_independence_lift {X Act F' S' A' Q' B' α β : Type}
    (S : ScopeOrderFourWallSystem X Act) (hStartLocked : S.mind.locked = true)
    (hClr : UnifiedThresholdCleared S)
    (old : F' → X × Bool) (new : X × Bool → F')
    (old_new : ∀ f, old (new f) = f) (new_old : ∀ y, new (old y) = y)
    {P' : Process S' A'} {R' : Process Q' B'}
    (sim : ApproxSeatSim natOrderedScale P' R')
    {guardS : S' → Prop} {guardQ : Q' → Prop}
    (hGuardTransfer : ∀ s q, guardQ q → sim.fwd.near s q sim.radius → guardS s)
    {s0 : S'} {q0 : Q'} {r0 : Nat}
    (hq0 : Gfp (guardBoxOp (procStepRel R') guardQ) q0)
    (hNear : sim.fwd.near s0 q0 r0) (hr0 : r0 ≤ sim.radius)
    (B₁ : DriveBundle α) (B₂ : DriveBundle β) (φ : α → β)
    (hFloor : ∀ x, B₁.floorOk x ↔ B₂.floorOk (φ x))
    (hD1 : ∀ x, B₂.drive1Val (φ x) = B₁.drive1Val x)
    (hD2 : ∀ x, B₂.drive2Val (φ x) = B₁.drive2Val x) :
    CarrierIndependenceLiftResult S old new old_new new_old P' R' guardS s0 B₁ B₂ φ := by
  have hSust := (unified_scope_order_fourWall_cone_iff S hStartLocked).mpr hClr
  have hRoleDiv : ∀ y₀ : F', (old y₀).1 ∈ S.xs →
      RoleDiverseReinstantiation
        ((bipolarConeWeb S.plant S.xs S.acts S.ifaceDraw S.part (fun _ => effectiveConeReserve S.env)).reidentify
          (Becoming.Reidentify.rename old new old_new new_old))
        (fun u v => (old u).1 = (old v).1)
        (fun t _ => Witnesses.isEvenNat t) y₀ := by
    intro y₀ hy₀
    have hBase : RoleDiverseReinstantiation
        (bipolarConeWeb S.plant S.xs S.acts S.ifaceDraw S.part (fun _ => effectiveConeReserve S.env))
        (fun u v => u.1 = v.1)
        (fun t _ => Witnesses.isEvenNat t) (old y₀) := by
      intro N
      match hSust.allCarrierDiverse (old y₀).1 hy₀ N with
      | ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, hCls₁, hCls₂, hA₁, hA₂, hNe⟩ =>
        exact ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, hCls₁.symm, hCls₂.symm, hA₁, hA₂, hNe⟩
    exact (roleDiverseReinstantiation_rename
      (bipolarConeWeb S.plant S.xs S.acts S.ifaceDraw S.part (fun _ => effectiveConeReserve S.env))
      (fun u v => u.1 = v.1) (fun t _ => Witnesses.isEvenNat t)
      old new old_new new_old y₀).mpr hBase
  have hGfp := approxSeat_absorbing_preserves_gfp sim hGuardTransfer hq0 hNear hr0
  have hCond := reflectiveCondensation_preserved_under_translation B₁ B₂ φ hFloor hD1 hD2
  have hPost : S.env.floor ≤ S.env.remainingReserve :=
    Eq.subst (motive := fun r => S.env.floor ≤ r) S.env.remainingReserve_eq_seq_sub
      ((unified_four_wall_headroom_iff S.env S.floor_pos S.floor_le_res).mp hClr.fourWallClear)
  exact ⟨hRoleDiv, hGfp, hCond, hPost⟩

/-! ## Section 5: Dual Boundary Preservation (`验 ⊭` & `独 ⊭`) -/

set_option genInjectivity false in
/-- Snapshot of a coupled Scope–Condensation–FourWall trajectory at step `t`. -/
structure CoupledFoldSnapshot where
  coupled : Bool
  env : FourWallEnvelope
  locus : OpenLocusValueState
  mind : CapturedMindState

/-- Coupled step-level viability predicate requiring wide coupling, four-wall clearance,
`OPEN_LOCUS` invariance, and unlocked awakening guard simultaneously. -/
def CoupledFoldViableAt (floor : Nat) (st : CoupledFoldSnapshot) : Prop :=
  (st.coupled = true ∧ st.env.withinEnvelope) ∧
  (OpenLocusValueInvariant floor st.locus ∧ awakeViableGuard floor st.mind)

/-- Eternal coupled cone viability along a trajectory `tr : Nat → CoupledFoldSnapshot`. -/
def EternallyFoldViable (floor : Nat) (tr : Nat → CoupledFoldSnapshot) : Prop :=
  ∀ t : Nat, CoupledFoldViableAt floor (tr t)

/-- Finite prefix of a coupled trajectory over steps `0 .. T - 1`. -/
def foldPrefix : Nat → (Nat → CoupledFoldSnapshot) → List CoupledFoldSnapshot
  | 0, _ => []
  | T + 1, tr => tr T :: foldPrefix T tr

/-- Healthy coupled snapshot inside all four walls, wide coupling, unlocked mind, and `OPEN_LOCUS`. -/
def healthyFoldSnap : CoupledFoldSnapshot where
  coupled := true
  env := widenedBalancedEnvelope
  locus := contrastLocusLive
  mind := { reserve := 5, proxy := 0, lossAccrued := 0, locked := false,
            selfIdentifiesWithProxy := false, residualDrive := 1 }

/-- Breached snapshot exhibiting late decoupling, Level-2 meta-capture, and four-wall lag breach. -/
def breachedFoldSnap : CoupledFoldSnapshot where
  coupled := false
  env := { floor := 2, reserve := 10, coarseDraw := 1, ifaceDraw := 2,
           lagSteps := 5, lagRate := 2, pooledDeficit := 1 }
  locus := { status := .collapsedCapture, reserve := 1, lossAccrued := 5, scalarClosed := true }
  mind := { reserve := 1, proxy := 5, lossAccrued := 5, locked := true,
            selfIdentifiesWithProxy := true, residualDrive := 0 }

/-- Eternally viable coupled trajectory. -/
def eternalFoldTrace (_ : Nat) : CoupledFoldSnapshot := healthyFoldSnap

/-- Coupled trajectory identical to `eternalFoldTrace` on every `t < T` and breaching at `T`. -/
def lateBreachFoldTrace (T t : Nat) : CoupledFoldSnapshot :=
  if Nat.blt t T then healthyFoldSnap else breachedFoldSnap

theorem foldPrefix_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T → foldPrefix k eternalFoldTrace = foldPrefix k (lateBreachFoldTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hHead : eternalFoldTrace k = lateBreachFoldTrace T k := by
      unfold eternalFoldTrace lateBreachFoldTrace
      rw [(CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hkLt]
      rfl
    have hTail := foldPrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show eternalFoldTrace k :: foldPrefix k eternalFoldTrace =
      lateBreachFoldTrace T k :: foldPrefix k (lateBreachFoldTrace T)
    rw [hHead, hTail]

set_option genInjectivity false in
/-- Bundled epistemic boundary result (`验 ⊭`) for finite-prefix non-certification of the unified
Scope–Condensation–FourWall cone. -/
structure FiniteTraceNonCertificationResult (T : Nat) : Prop where
  prefixIdentical : foldPrefix T eternalFoldTrace = foldPrefix T (lateBreachFoldTrace T)
  eternalViable : EternallyFoldViable 2 eternalFoldTrace
  lateBreached : ¬ EternallyFoldViable 2 (lateBreachFoldTrace T)
  soundRefuterMissesBreach : ∀ refutes : List CoupledFoldSnapshot → Bool,
    (∀ tr, EternallyFoldViable 2 tr → refutes (foldPrefix T tr) = false) →
    refutes (foldPrefix T (lateBreachFoldTrace T)) = false
  noExactPrefixCertificate : ∀ cert : (Nat → CoupledFoldSnapshot) → Prop,
    Closed (fun a b => foldPrefix T a = foldPrefix T b) cert →
    ¬ ((∀ tr, EternallyFoldViable 2 tr → cert tr) ∧ (∀ tr, cert tr → EternallyFoldViable 2 tr))

/-- **Epistemic Boundary (`验 ⊭`, `finite_prefix_cannot_certify_unified_fold`, `0` axioms):**
For ANY finite horizon `T : Nat`, `eternalFoldTrace` and `lateBreachFoldTrace T` agree on every
step `< T`, yet the latter suffers simultaneous decoupling, Level-2 meta-capture, and four-wall
breach at step `T`; hence no sound finite-prefix refuter detects it and no prefix-closed certificate
is both complete and sound for eternal unified cone viability. -/
theorem finite_prefix_cannot_certify_unified_fold (T : Nat) :
    FiniteTraceNonCertificationResult T := by
  have hAgree : foldPrefix T eternalFoldTrace = foldPrefix T (lateBreachFoldTrace T) :=
    foldPrefix_agree_before T T (Nat.le_refl T)
  have hYes : EternallyFoldViable 2 eternalFoldTrace := fun _ =>
    ⟨⟨rfl, widenedBalancedEnvelope_within⟩,
     ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)), rfl, fun h => LivingLocusStatus.noConfusion h⟩,
      ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)), rfl, rfl⟩⟩⟩
  have hNo : ¬ EternallyFoldViable 2 (lateBreachFoldTrace T) := by
    intro hAll
    have hAtT := hAll T
    have hBlt : Nat.blt T T = false :=
      (CoreHelpers.natBlt_false_iff (a := T) (b := T)).mpr (Nat.le_refl T)
    have hEq : lateBreachFoldTrace T T = breachedFoldSnap := by
      unfold lateBreachFoldTrace
      rw [hBlt]
      rfl
    rw [hEq] at hAtT
    exact Bool.noConfusion hAtT.1.1
  refine ⟨hAgree, hYes, hNo, ?_, ?_⟩
  · intro refutes hSound
    exact Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad foldPrefix T hAgree hYes
      refutes hSound
  · intro cert hClosed
    exact (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => foldPrefix T a = foldPrefix T b)
      (TailProp := EternallyFoldViable 2) hAgree hYes hNo cert hClosed).2.2

/-- Concrete constructive `ScopeOrderFourWallSystem` inhabiting the unified cone. -/
def canonicalFoldSystem : ScopeOrderFourWallSystem Bool Bool where
  plant := foldWitnessPlant
  xs := [false, true]
  xs_ne := fun h => nomatch h
  acts := [false, true]
  ifaceDraw := foldWitnessIface
  part := foldWitnessPart
  env := widenedBalancedEnvelope
  floor_eq := rfl
  floor_pos := Nat.zero_lt_succ 1
  floor_le_res := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8))
  burden_eq := foldWitnessPlant_burden
  tower := canonicalOpenTower
  formation := wideLockedFormation 2 4 3
  mind := { reserve := 10, proxy := 0, lossAccrued := 0, locked := true,
            selfIdentifiesWithProxy := true, residualDrive := 1 }
  mind_res_eq := rfl
  locus := contrastLocusLive
  locus_res_eq := rfl

theorem canonicalFoldSystem_clears_threshold :
    UnifiedThresholdCleared canonicalFoldSystem :=
  ⟨widenedBalancedEnvelope_within,
   Nat.zero_lt_succ 0,
   ⟨rfl, fun h => LivingLocusStatus.noConfusion h⟩,
   reciprocation_spread_witness.2.2.1⟩

theorem canonicalFoldSystem_sustained :
    UnifiedSustainedViability canonicalFoldSystem :=
  (unified_scope_order_fourWall_cone_iff canonicalFoldSystem rfl).mpr
    canonicalFoldSystem_clears_threshold

set_option genInjectivity false in
/-- Complete dynamical witness combining unified Scope–Condensation–FourWall sustained viability,
`MeetsL4` capability, and `ModalLocked` wide-scope reciprocation. -/
structure CompleteUnifiedFoldWitness : Type 1 where
  sys : ScopeOrderFourWallSystem Bool Bool
  profile : VitalityProfile
  net : RecipNetworkModel EvoNode

/-- Predicate asserting complete dynamical achievement across all four mainlines. -/
def HoldsCompleteUnifiedFold (w : CompleteUnifiedFoldWitness) : Prop :=
  (UnifiedSustainedViability w.sys ∧ MeetsL4 w.profile) ∧
  ModalLocked (netStepRel w.net) (fun st => w.net.floor ≤ st.res) (WideLockInvariant w.net)

/-- Concrete inhabited witness satisfying `HoldsCompleteUnifiedFold`. -/
def canonicalCompleteFoldWitness : CompleteUnifiedFoldWitness where
  sys := canonicalFoldSystem
  profile := reflectiveSymbiosisSystem.toVitalityProfile
  net := evoRecipNetwork

theorem canonicalCompleteFoldWitness_holds :
    HoldsCompleteUnifiedFold canonicalCompleteFoldWitness :=
  ⟨⟨canonicalFoldSystem_sustained, reflectiveSymbiosisSystem_l4⟩,
   reciprocation_spread_witness.2.1⟩

/-- **Normative Boundary 1 (`独 ⊭`, `unified_fold_not_entails_towardLife`, `0` axioms):**
Even complete endogenous scope widening, second-order order condensation, strict four-wall
viability, `MeetsL4`, and plural `DiverseReinstantiation` (`HoldsCompleteUnifiedFold`) remain
`ParamIndep` of `StructuralRecurrence.Orientation` and NEVER entail `Orientation.towardLife` (`向〔生〕`). -/
theorem unified_fold_not_entails_towardLife :
    ¬ (∀ (w : CompleteUnifiedFoldWitness) (o : Orientation),
        HoldsCompleteUnifiedFold w → o = Orientation.towardLife) :=
  ParamIndep.cannot_entail
    (D := CompleteUnifiedFoldWitness) (V := Orientation)
    (law := fun w (_ : Orientation) => HoldsCompleteUnifiedFold w)
    (paramIndep_of_dynamics HoldsCompleteUnifiedFold)
    (Target := fun o => o = Orientation.towardLife)
    (d := canonicalCompleteFoldWitness)
    (v := Orientation.towardLife) (v₀ := Orientation.againstLife)
    canonicalCompleteFoldWitness_holds
    (fun hEq => Orientation.noConfusion hEq)

set_option genInjectivity false in
/-- Bundled normative non-entailment result (`独 ⊭`) covering `ExternalStance.towardOpenness` and
`Becoming.Unrestricted` for the complete unified fold. -/
structure NormativeBoundaryResult : Prop where
  opennessNotEntailed : ¬ (∀ (w : CompleteUnifiedFoldWitness) (s : ExternalStance),
    HoldsCompleteUnifiedFold w → s = ExternalStance.towardOpenness)
  unrestrictedNotEntailed : ¬ (∀ (w : CompleteUnifiedFoldWitness)
    (sig : MindBearerItem → Nat → MindBearerItem → Prop),
    HoldsCompleteUnifiedFold w → Becoming.Unrestricted sig)

/-- **Normative Boundary 2 (`独 ⊭`, `unified_fold_not_entails_openness_and_unrestricted`, `0` axioms):**
`HoldsCompleteUnifiedFold` likewise never entails `BipolarOpenTower.ExternalStance.towardOpenness`
or `Becoming.Unrestricted` (`ParamIndep.cannot_entail`). -/
theorem unified_fold_not_entails_openness_and_unrestricted :
    NormativeBoundaryResult := by
  have hOpen : ¬ (∀ (w : CompleteUnifiedFoldWitness) (s : ExternalStance),
      HoldsCompleteUnifiedFold w → s = ExternalStance.towardOpenness) :=
    ParamIndep.cannot_entail
      (D := CompleteUnifiedFoldWitness) (V := ExternalStance)
      (law := fun w (_ : ExternalStance) => HoldsCompleteUnifiedFold w)
      (paramIndep_of_dynamics HoldsCompleteUnifiedFold)
      (Target := fun s => s = ExternalStance.towardOpenness)
      (d := canonicalCompleteFoldWitness)
      (v := ExternalStance.towardOpenness) (v₀ := ExternalStance.againstOpenness)
      canonicalCompleteFoldWitness_holds
      (fun hEq => ExternalStance.noConfusion hEq)
  let boundedSig : MindBearerItem → Nat → MindBearerItem → Prop :=
    fun _ _ g => match g with
      | .center => True
      | .reciprocal => True
      | .oneWayBearer => False
  have hFailUnr : ¬ Becoming.Unrestricted boundedSig :=
    fun hUnr => hUnr (.center, 0, .oneWayBearer)
  have hUnr : ¬ (∀ (w : CompleteUnifiedFoldWitness)
      (sig : MindBearerItem → Nat → MindBearerItem → Prop),
      HoldsCompleteUnifiedFold w → Becoming.Unrestricted sig) :=
    ParamIndep.cannot_entail
      (D := CompleteUnifiedFoldWitness)
      (V := MindBearerItem → Nat → MindBearerItem → Prop)
      (law := fun w (_ : MindBearerItem → Nat → MindBearerItem → Prop) => HoldsCompleteUnifiedFold w)
      (paramIndep_of_dynamics HoldsCompleteUnifiedFold)
      (Target := Becoming.Unrestricted)
      (d := canonicalCompleteFoldWitness)
      (v := boundedSig) (v₀ := boundedSig)
      canonicalCompleteFoldWitness_holds
      hFailUnr
  exact ⟨hOpen, hUnr⟩

end UnificationFrontiers.ScopeOrderFourWallFold
