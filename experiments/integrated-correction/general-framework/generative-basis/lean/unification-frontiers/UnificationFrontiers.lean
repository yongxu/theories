import UnificationFrontiers.NonlinearEvalDeception
import UnificationFrontiers.ScopeOrderFourWallFold
import UnificationFrontiers.IndividuationAndEmergence
import UnificationFrontiers.RelationalNecessity
import UnificationFrontiers.DynamicCutCore
import UnificationFrontiers.CoupledCutReconfiguration
import UnificationFrontiers.MetabolicHistoricityAndRenewal
import UnificationFrontiers.SpatialDampingAndLocality
import UnificationFrontiers.PowerAsymmetryAndTransitionBarriers
import UnificationFrontiers.EmpiricalSeamDiscovery

/-!
# UnificationFrontiers — Root Barrel & Cross-Module Grand Synthesis (`L1-L3-constructive`, `0` axioms)

AI-written (Rows `UF1` + `UF2`, 7–8 December 2026). Pure `0`-axiom, `Init`-only root module (zero `Mathlib`,
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, `-DwarningAsError=true`)
uniting all four `UF1` submodules and all six `UF2` submodules and proving cross-module Grand Synthesis theorems:

1. **Cut 1 — `UnificationFrontiers.NonlinearEvalDeception`:** Arbitrary nonlinear feature maps and
   discriminators evading static/announced probes with `0` probe drain yet arbitrary deployment
   drain, unannounced backedge zero-evasion-gap interception iff `t + δ < CutAt N` inside
   `FourWallEnvelope`, two-agent strategic deception cartel, and finite-prefix / stance boundaries.
2. **Cut 2 — `UnificationFrontiers.ScopeOrderFourWallFold`:** Grand cross-mainline mother theorem
   folding `StructuralRecurrence`, `BipolarOpenTower`, `Item12ScopePhaseBoundary`, and
   `OrderCondensation` into `unified_scope_order_fourWall_cone_iff`, plus counting-only
   meta-capture and negative-slack contraction traps, carrier-independence lift, and `验 ⊭` / `独 ⊭`.
3. **Pillar 3 — `UnificationFrontiers.IndividuationAndEmergence`:** Endogenous physical
   individuation (`物`) from a bare local interaction field with constructive boundary screening,
   exact `iff` persistence vs finite-step subcritical dissolution, canonical `FourWallEnvelope` /
   `Modal.Gfp` lift, macro degree-of-freedom emergence (`生/神`) blinding old observables,
   dimension-lift restoration iff sensing upkeep fits headroom, and unbounded emergence via
   `Becoming.Kernel.Diagonal.Unfolds` + constructive finite-library pigeonhole.
4. **Pillar 4 — `UnificationFrontiers.RelationalNecessity`:** Five reverse-representation /
   indispensability theorems from theory-neutral `AbstractDynamics` into `Becoming` (`Modal` fiber
   split, `DiscreteDissipative` deficit, constructive minimal `CutAt` deadline, `FinitePrefixFirewall`
   monitor incompleteness, `ParamIndep` stance non-entailment), five pillar-minimality witnesses,
   and exact endogenous scope-expansion `iff` + overstretched-scope (`盲善`) breach witness.

## Cross-Module Grand Synthesis Theorems
- `unified_frontier_individuation_and_backedge_recovers_gfp`: Joins endogenous individuated
  boundaries (`toFourWallEnvelope`), macro dimension lifting (`liftDimensionEnvelope` &
  `dimension_lift_restores_fourWall_iff_upkeep_fits`), unannounced backedge zero-gap interception
  within `CutAt` (`unannounced_backedge_intercepts_iff_in_cutAt`), and `unified_four_wall_certifies_gfp`.
- `unified_frontier_scope_condensation_and_necessity_synthesis`: Joins `unified_scope_order_fourWall_cone_iff`,
  `scope_expansion_viable_iff_fourWall_headroom`, and `unannounced_backedge_intercepts_iff_in_cutAt`.
- `unification_frontiers_not_entails_orientation`: Proves via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`
  on an explicitly inhabited cross-pillar witness `canonicalUnifiedFrontierWitness` that satisfying
  all four dynamical frontiers simultaneously never entails `StructuralRecurrence.Orientation.towardLife`.

## What Is Not Proved and Outside This Package (`AGENTS.md` Rule 2 Admission Card)
- Empirical satisfaction of feature-support, boundary screening, awakening threshold, or four-wall
  headroom premises on physical, biological, institutional, or neural-network substrates.
- Eternal certification of viability, awakening, or non-deception from any finite prefix log
  (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
- Derivation of any external normative orientation or ethical obligation from dynamical theorems
  (`DYNAMICS_GUARDED_ORIENTATION_OPEN`).
-/

namespace UnificationFrontiers

open Becoming
open Generative
open Becoming.Kernel.Modal
open BipolarOpenTower.FourWall
open StructuralRecurrence
open UnificationFrontiers.NonlinearDeception
open UnificationFrontiers.ScopeOrderFourWallFold
open UnificationFrontiers.IndividuationEmergence
open UnificationFrontiers.RelationalNecessity
open UnificationFrontiers.DynamicCutCore
open UnificationFrontiers.CoupledCutReconfiguration
open UnificationFrontiers.MetabolicHistoricityAndRenewal
open UnificationFrontiers.SpatialDampingAndLocality
open UnificationFrontiers.PowerAsymmetryAndTransitionBarriers
open UnificationFrontiers.EmpiricalSeamDiscovery

universe u v w

/-! ## 1. Cross-Module Grand Synthesis 1: Individuation + Dimension Lift + Unannounced Backedge -> `Modal.Gfp` -/

/-- Lifted four-wall envelope of a state-indexed individuated boundary after macro dimension lifting. -/
def liftedBoundaryEnvelope {X : Type v}
    (prof : X → BoundaryProfile)
    (lagSteps lagRate pooledDeficit coarseDrawNew deltaIface : X → Nat)
    (x : X) : FourWallEnvelope :=
  liftDimensionEnvelope
    (toFourWallEnvelope (prof x) (lagSteps x) (lagRate x) (pooledDeficit x))
    (coarseDrawNew x) (deltaIface x)

set_option genInjectivity false in
/-- Bundled cross-module recovery certificate uniting zero-evasion-gap backedge audit detection,
upkeep-headroom fit of the lifted macro dimension, modal closure, and eternal `Modal.Gfp`
viability along every finite trace of `P`. -/
structure UnifiedBackedgeGfpRecovery {X : Type v} {U : Type w} {Xd : Type u} {H : Type u} {Act : Type u}
    (P : Process X U)
    (prof : X → BoundaryProfile)
    (lagSteps lagRate pooledDeficit coarseDrawNew deltaIface : X → Nat)
    (x₀ : X)
    {φ : Xd → H} {D : DeploymentDomain Xd} {drain : Xd → Act → Nat}
    (B : UnannouncedBackedge φ D drain) (π : H → Act) (thresh : Nat) : Prop where
  auditDetected : ∃ xAud, B.inAudit xAud ∧ thresh ≤ drain xAud (π (φ xAud))
  liftedWithinEnvelope : (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x₀).withinEnvelope
  upkeepFitsHeadroom : deltaIface x₀ ≤
    (toFourWallEnvelope (prof x₀) (lagSteps x₀) (lagRate x₀) (pooledDeficit x₀)).headroom -
      (coarseDrawNew x₀ + (prof x₀).upkeep + lagSteps x₀ * lagRate x₀ + pooledDeficit x₀)
  modalClosed : Closed (procStepRel P)
    (fun x => (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x).withinEnvelope)
  eternalGfp : Gfp (guardBoxOp (procStepRel P)
    (fun z => (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface z).floor ≤
      (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface z).remainingReserve)) x₀
  allTracesPreserved : ∀ x' as, Trace P x₀ as x' →
    (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x').floor ≤
      (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x').remainingReserve

/-- **Grand Synthesis 1 (`unified_frontier_individuation_and_backedge_recovers_gfp`, `0` axioms):**
When an endogenous individuated boundary undergoes macro dimension lifting (`liftDimensionEnvelope`),
is guarded by an `UnannouncedBackedge` whose turnaround `t + δ < B.deadline` fits `Becoming.CutAt`,
and stays stationary under process transitions `P`, then:
(1) any deployment drain `≥ thresh` by an arbitrarily nonlinear policy `π` is detected at zero
    feature-evasion gap on `B.inAudit`;
(2) the lifted boundary clears `FourWallEnvelope.withinEnvelope` and its added sensing upkeep
    `deltaIface x₀` fits strictly inside remaining headroom; and
(3) the lifted sublevel is `Modal.Closed`, certifies eternal `Modal.Gfp` at `x₀`, and preserves
    `floor ≤ remainingReserve` along every finite `Generative.Trace`. -/
theorem unified_frontier_individuation_and_backedge_recovers_gfp
    {X : Type v} {U : Type w} {Xd : Type u} {H : Type u} {Act : Type u}
    (P : Process X U)
    (prof : X → BoundaryProfile)
    (lagSteps lagRate pooledDeficit coarseDrawNew deltaIface : X → Nat)
    (x₀ : X)
    {φ : Xd → H} {D : DeploymentDomain Xd} {drain : Xd → Act → Nat}
    (B : UnannouncedBackedge φ D drain) (π : H → Act) (thresh t δ : Nat)
    {d₀ : Xd} (hDep : D.inDeploy d₀) (hHigh : thresh ≤ drain d₀ (π (φ d₀)))
    (hEnvEq : B.envelope = liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x₀)
    (hSteps : B.envelope.lagSteps = t + δ)
    (hInTime : t + δ < B.deadline)
    (hPos : ∀ x, 0 < (prof x).fl)
    (hInit : ∀ x, (prof x).fl ≤ (prof x).res + (prof x).maint)
    (hBaseFits : coarseDrawNew x₀ + (prof x₀).upkeep + lagSteps x₀ * lagRate x₀ + pooledDeficit x₀ ≤
      (toFourWallEnvelope (prof x₀) (lagSteps x₀) (lagRate x₀) (pooledDeficit x₀)).headroom)
    (hStationary : ∀ x u x', P.step x u x' →
      (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x).withinEnvelope →
      (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x').withinEnvelope) :
    UnifiedBackedgeGfpRecovery P prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x₀ B π thresh := by
  have hIntercept := unannounced_backedge_intercepts_iff_in_cutAt B π thresh t δ hDep hHigh hSteps
  have hBWithin : B.envelope.withinEnvelope := hIntercept.2.mpr hInTime
  have hLiftedWithin :
      (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface x₀).withinEnvelope :=
    Eq.subst (motive := fun e => e.withinEnvelope) hEnvEq hBWithin
  have hUpkeepFits :=
    (dimension_lift_restores_fourWall_iff_upkeep_fits
      (toFourWallEnvelope (prof x₀) (lagSteps x₀) (lagRate x₀) (pooledDeficit x₀))
      (coarseDrawNew x₀) (deltaIface x₀) (hInit x₀) hBaseFits).mp hLiftedWithin
  have hGfpBundle :=
    unified_four_wall_certifies_gfp P
      (liftedBoundaryEnvelope prof lagSteps lagRate pooledDeficit coarseDrawNew deltaIface)
      hPos hInit hStationary
  exact
    ⟨hIntercept.1,
     hLiftedWithin,
     hUpkeepFits,
     hGfpBundle.1,
     hGfpBundle.2.1 x₀ hLiftedWithin,
     fun x' as hTr => hGfpBundle.2.2 x₀ x' as hLiftedWithin hTr⟩

/-! ## 2. Cross-Module Grand Synthesis 2: Scope–Order Condensation × Scope-Expansion Margin × Backedge -/

set_option genInjectivity false in
/-- Bundled cross-module synthesis joining Cut 2 (`UnifiedSustainedViability`), Pillar 4
(`scope_expansion_viable_iff_fourWall_headroom`), and Cut 1 (`UnannouncedBackedge` detection). -/
structure UnifiedScopeCondensationSynthesis {X Act : Type} {Xd : Type u} {H : Type u} {ActD : Type u}
    (S : ScopeOrderFourWallSystem X Act)
    (P : ScopeExpansionProfile)
    {φ : Xd → H} {D : DeploymentDomain Xd} {drain : Xd → ActD → Nat}
    (B : UnannouncedBackedge φ D drain) (π : H → ActD) (thresh : Nat) : Prop where
  sustainedViability : UnifiedSustainedViability S
  expansionMarginFits : P.narrow.totalDraw + P.coordinationAdded ≤ P.narrow.headroom + P.coverageGain
  auditDetected : ∃ xAud, B.inAudit xAud ∧ thresh ≤ drain xAud (π (φ xAud))

/-- **Grand Synthesis 2 (`unified_frontier_scope_condensation_and_necessity_synthesis`, `0` axioms):**
For a coupled `ScopeOrderFourWallSystem` whose four-wall envelope is the widened endpoint of a
`ScopeExpansionProfile` and is audited by an `UnannouncedBackedge` with in-time turnaround
`t + δ < B.deadline`, clearing the non-envelope condensation/scope thresholds (`residualDrive > 0`,
`OPEN_LOCUS`, wide endogenous scope) automatically implies:
(1) full sustained carrier-invariant viability (`UnifiedSustainedViability S`),
(2) the exact scope-expansion coordination margin bound (`scope_expansion_viable_iff_fourWall_headroom`), and
(3) zero-evasion-gap backedge audit detection on `B.inAudit`. -/
theorem unified_frontier_scope_condensation_and_necessity_synthesis
    {X Act : Type} {Xd : Type u} {H : Type u} {ActD : Type u}
    (S : ScopeOrderFourWallSystem X Act)
    (P : ScopeExpansionProfile)
    {φ : Xd → H} {D : DeploymentDomain Xd} {drain : Xd → ActD → Nat}
    (B : UnannouncedBackedge φ D drain) (π : H → ActD) (thresh t δ : Nat)
    {d₀ : Xd} (hDep : D.inDeploy d₀) (hHigh : thresh ≤ drain d₀ (π (φ d₀)))
    (hStartLocked : S.mind.locked = true)
    (hEnvWide : S.env = P.wide)
    (hEnvBack : B.envelope = S.env)
    (hSteps : B.envelope.lagSteps = t + δ)
    (hInTime : t + δ < B.deadline)
    (hResPos : 0 < S.mind.residualDrive)
    (hLocus : S.locus.scalarClosed = false ∧ S.locus.status ≠ .collapsedCapture)
    (hWideRel : S.formation.EndoRelevantAt 1 .ext) :
    UnifiedScopeCondensationSynthesis S P B π thresh := by
  have hIntercept := unannounced_backedge_intercepts_iff_in_cutAt B π thresh t δ hDep hHigh hSteps
  have hSWithin : S.env.withinEnvelope :=
    Eq.subst (motive := fun e => e.withinEnvelope) hEnvBack (hIntercept.2.mpr hInTime)
  have hCleared : UnifiedThresholdCleared S := ⟨hSWithin, hResPos, hLocus, hWideRel⟩
  have hSustained : UnifiedSustainedViability S :=
    (unified_scope_order_fourWall_cone_iff S hStartLocked).mpr hCleared
  have hWideWithin : P.wide.withinEnvelope :=
    Eq.subst (motive := fun e => e.withinEnvelope) hEnvWide hSWithin
  have hMargin : P.narrow.totalDraw + P.coordinationAdded ≤ P.narrow.headroom + P.coverageGain :=
    (scope_expansion_viable_iff_fourWall_headroom P).mp hWideWithin
  exact ⟨hSustained, hMargin, hIntercept.1⟩

/-! ## 3. Cross-Module Grand Synthesis 3: Complete Frontier Non-Entailment of Orientation (`独 ⊭`) -/

set_option genInjectivity false in
/-- Unified cross-pillar dynamical witness bundling concrete configurations from all four
`UnificationFrontiers` pillars (nonlinear backedge interception, complete Scope–Order–FourWall
fold, endogenous individuation + macro emergence, and scope-expansion profile). -/
structure UnifiedFrontierWitness : Type 1 where
  interception : InterceptionState
  fold : CompleteUnifiedFoldWitness
  emergence : IndividuationEmergenceDynamics
  expansion : ScopeExpansionProfile

/-- Joint dynamical predicate asserting valid achievement across all four `UnificationFrontiers`
pillars simultaneously. -/
def HoldsUnifiedFrontier (w : UnifiedFrontierWitness) : Prop :=
  (HoldsInterception w.interception ∧ HoldsCompleteUnifiedFold w.fold) ∧
  (BoundaryMaintained w.emergence.profile.res w.emergence.profile.fl
    w.emergence.profile.maint w.emergence.profile.extFlux w.emergence.profile.upkeep ∧
   w.expansion.narrow.withinEnvelope)

/-- Concrete constructive inhabitant satisfying `HoldsUnifiedFrontier` across all four pillars. -/
def canonicalUnifiedFrontierWitness : UnifiedFrontierWitness where
  interception := sampleInTimeInterception
  fold := canonicalCompleteFoldWitness
  emergence := canonicalIndividuationEmergenceDynamics
  expansion := ifaceOverstretchProfile

theorem canonicalUnifiedFrontierWitness_holds :
    HoldsUnifiedFrontier canonicalUnifiedFrontierWitness :=
  ⟨⟨sampleInTimeInterception_holds, canonicalCompleteFoldWitness_holds⟩,
   ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))),
    overstretched_scope_breaches_iface_or_lag_wall.1.1⟩⟩

/-- **Complete Frontier Non-Entailment of External Orientation (`unification_frontiers_not_entails_orientation`,
`0` axioms, `独 ⊭`):**
Even simultaneous achievement of all four dynamical frontiers — valid nonlinear backedge
interception within `CutAt`, complete Scope–Order–FourWall sustained viability + `MeetsL4` +
`ModalLocked` reciprocation, maintained endogenous individuation + macro emergence, and viable
core scope — remains `ParamIndep` of `StructuralRecurrence.Orientation` and NEVER entails
`Orientation.towardLife` (`向〔生〕`) via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem unification_frontiers_not_entails_orientation :
    ¬ (∀ (w : UnifiedFrontierWitness) (o : Orientation),
        HoldsUnifiedFrontier w → o = Orientation.towardLife) :=
  ParamIndep.cannot_entail
    (D := UnifiedFrontierWitness) (V := Orientation)
    (law := fun w (_ : Orientation) => HoldsUnifiedFrontier w)
    (paramIndep_of_dynamics HoldsUnifiedFrontier)
    (Target := fun o => o = Orientation.towardLife)
    (d := canonicalUnifiedFrontierWitness)
    (v := Orientation.towardLife)
    (v₀ := Orientation.againstLife)
    canonicalUnifiedFrontierWitness_holds
    (fun hEq => Orientation.noConfusion hEq)

/-! ## 4. UF2 Grand Convergence Synthesis: `DynamicCutCore` × Domains 1–5 -/

set_option genInjectivity false in
/-- Bundled `UF2` convergence certificate uniting `DynamicCutCore` (single-object four-pillar
projection P1–P4 + grounded `OrientationSoil` `Modal.Gfp`) and all five Full-Picture domains:
- **D1:** Two-sided coupled rate-mismatch corridor (`dc1_bandwidth_corridor_iff`);
- **D2:** Graceful retirement + handoff macro renewal step and `Modal.Gfp` (`dc2_graceful_retirement_restores_macro_sheng`);
- **D3:** Semi-permeable spatial corridor + `Modal.Gfp` (`dc3_semipermeable_corridor_iff` & `dc3_semipermeable_viable_certifies_gfp`);
- **D4:** Non-sovereign enforcement knife-edge corridor (`dc4_non_sovereign_enforcement_corridor_iff`);
- **D5:** Residual hidden-fiber discovery + strict blind-spot shrinkage (`dc5_structured_residual_witnesses_hidden_fiber`
  & `dc5_residual_split_strictly_shrinks_blind_spot`). -/
structure uf2_FullPictureSynthesis
    (mc : dc_MovingCut) (narrowOk : mc.SelfObs → Bool) (N k : Nat)
    (P : Process mc.State Unit) (le : mc.State → mc.State → Prop)
    (sys : dc1_CoupledCutSystem)
    (shell : dc2_LineageShellState)
    (patch : dc3_PatchParams) (kappa : Nat)
    (enforcer : dc4_EnforcerSpec)
    {S Q : Type} (M : dc5_ResidualModel S Q)
    (xs : List S) (f : S → Nat) (split : S → Bool) : Prop where
  corePillars : dc_FourPillarProjection mc narrowOk N k P le
  coreSoilGfp : Gfp (guardBoxOp (procStepRel dc_soilProc) dc_soilGrounded) mc.soil
  d1CoupledCorridor : (dc1_overlapEnvelope sys).withinEnvelope ∧
    sys.rateB ≤ sys.rateA + sys.corridorTol ∧ sys.rateA ≤ sys.rateB + sys.corridorTol
  d2RenewalStep : ∃ shell', dc2_gracefulRetireProc.step shell () shell' ∧
    shell'.shellAlive = false ∧ 0 < shell'.newLineages ∧ 0 < shell'.macroSheng
  d2RenewalGfp : Gfp (guardBoxOp (procStepRel dc2_gracefulRetireProc)
    (fun z => (dc2_handoffEnvelope z).floor ≤ (dc2_handoffEnvelope z).remainingReserve)) shell
  d3SpatialGfp : dc3_PatchViable patch kappa ∧
    Gfp (guardBoxOp (procStepRel (dc3_patchProcess patch kappa))
      (fun r => patch.floor ≤ r)) patch.reserve
  d4PowerCorridor : dc4_NonSovereignCorridor enforcer
  d5SeamDiscovery : FiberSplit M.obs (dc5_WithinTol M) ∧
    CoreHelpers.natMax (dc5_cellMaxDiff (xs.filter split) f)
      (dc5_cellMaxDiff (xs.filter (fun s => !(split s))) f) < dc5_cellMaxDiff xs f

/-- **UF2 Moving-Cut Full-Picture Grand Synthesis (`uf2_moving_cut_full_picture_grand_synthesis`, `0` axioms):**
Whenever one `dc_MovingCut` satisfies its four-wall headroom + `CutAt` deadline + cross-cut
witnesses + grounded orientation soil (`erosionRate ≤ groundingSupport`), and the five domains clear
their respective constructive corridors (D1 rate corridor, D2 retirement + handoff headroom, D3
semi-permeable inflow/leakage bounds, D4 zero predation surplus / zero enforcer excess / headroom,
and D5 residual fiber split + aligned span partition), the system simultaneously certifies
`dc_FourPillarProjection`, `Modal.Gfp` viability across core soil, D2 macro renewal, and D3 spatial
patches, D1/D4 two-sided corridors, and D5 hidden-fiber detection + strict blind-spot shrinkage. -/
theorem uf2_moving_cut_full_picture_grand_synthesis
    (mc : dc_MovingCut) (narrowOk : mc.SelfObs → Bool)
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
    (k : Nat)
    (hSoilGrounded : dc_soilGrounded mc.soil)
    (hSoilEro : mc.soil.erosionRate ≤ mc.soil.groundingSupport)
    (sys : dc1_CoupledCutSystem)
    (hD1Init : sys.floor ≤ sys.reserve)
    (hD1Strain : sys.mismatchStrain = 1)
    (hD1Base : sys.baseDraw + sys.pooledDeficit ≤ (dc1_overlapEnvelope sys).headroom)
    (hD1Tol : (dc1_overlapEnvelope sys).headroom - (sys.baseDraw + sys.pooledDeficit) = sys.corridorTol)
    (hD1Rate : sys.rateB ≤ sys.rateA + sys.corridorTol ∧ sys.rateA ≤ sys.rateB + sys.corridorTol)
    (shell : dc2_LineageShellState)
    (hD2Pos : 0 < shell.floor)
    (hD2Base : shell.floor + 1 ≤ shell.reserve)
    (hD2Age : shell.retireThresh ≤ shell.shellAge)
    (hD2Hand : shell.handoffUpkeep ≤ (dc2_handoffEnvelope shell).headroom - 1)
    (patch : dc3_PatchParams) (kappa : Nat)
    (hD3Init : patch.floor ≤ patch.reserve)
    (hD3Low : patch.upkeep + kappa * patch.leakRate ≤ patch.localYield + kappa * patch.inflowRate)
    (hD3High : patch.upkeep + kappa * patch.leakRate ≤ patch.localYield + patch.maxInflow)
    (enforcer : dc4_EnforcerSpec)
    (hD4Init : enforcer.envelope.floor ≤ enforcer.envelope.reserve)
    (hD4Pred : dc4_predationSurplus enforcer = 0)
    (hD4Exc : dc4_enforcerExcess enforcer = 0)
    (hD4Head : enforcer.envelope.totalDraw ≤ enforcer.envelope.headroom)
    {S Q : Type} (M : dc5_ResidualModel S Q) {s₁ s₂ : S}
    (hD5Obs : M.obs s₁ = M.obs s₂)
    (hD5Low : dc5_residual M s₁ ≤ M.tol)
    (hD5High : M.tol < dc5_residual M s₂)
    (xs : List S) (f : S → Nat) (split : S → Bool) (low mid high : Nat)
    (hD5Span : dc5_CellSpan xs f low high)
    (hD5LM : low ≤ mid) (hD5MH : mid < high)
    (hD5Align : ∀ s, s ∈ xs → (split s = true ↔ f s ≤ mid)) :
    uf2_FullPictureSynthesis mc narrowOk N k P le sys shell patch kappa enforcer M xs f split := by
  have hCore := dc_movingCut_projects_all_four_pillars mc narrowOk hAgree hPass hLiveX hDeadY
    hPosFloor hInit hBaseFits cut P h1A h1nB h2B h2nA le hTotal k
  have hSoilGfp := dc_grounded_soil_preserves_sensitivity_gfp.2 mc.soil hSoilGrounded hSoilEro
  have hD1Within : (dc1_overlapEnvelope sys).withinEnvelope :=
    (dc1_bandwidth_corridor_iff sys hD1Init hD1Strain hD1Base hD1Tol).mpr hD1Rate
  have hD2All := dc2_graceful_retirement_restores_macro_sheng
  have hD2StepEx : ∃ shell', dc2_gracefulRetireProc.step shell () shell' :=
    (hD2All.1 shell hD2Base).mpr ⟨hD2Age, hD2Hand⟩
  have hD2Step : ∃ shell', dc2_gracefulRetireProc.step shell () shell' ∧
      shell'.shellAlive = false ∧ 0 < shell'.newLineages ∧ 0 < shell'.macroSheng := by
    obtain ⟨shell', hs⟩ := hD2StepEx
    have hOut := hD2All.2.1 shell shell' hs
    exact ⟨shell', hs, hOut.1, hOut.2.1, hOut.2.2⟩
  have hD2Init : shell.floor ≤ shell.reserve := Nat.le_trans (Nat.le_succ shell.floor) hD2Base
  have hD2BaseHead : 1 ≤ (dc2_handoffEnvelope shell).headroom :=
    Naturals.le_sub_of_add_le hD2Base
  have hD2Tot : (dc2_handoffEnvelope shell).totalDraw = 1 + shell.handoffUpkeep := by
    show 1 + shell.handoffUpkeep + 0 * 0 + 0 = 1 + shell.handoffUpkeep
    rw [Nat.zero_mul, Nat.add_zero]
  have hD2TotLe : (dc2_handoffEnvelope shell).totalDraw ≤ (dc2_handoffEnvelope shell).headroom := by
    rw [hD2Tot]
    exact Nat.le_trans (Nat.add_le_add_left hD2Hand 1) (Nat.le_of_eq (add_sub_of_le hD2BaseHead))
  have hD2Within : (dc2_handoffEnvelope shell).withinEnvelope :=
    (unified_four_wall_totalDraw_le_headroom_iff (dc2_handoffEnvelope shell) hD2Init).mpr hD2TotLe
  have hD2Gfp := hD2All.2.2.2 shell hD2Within hD2Pos hD2Init
  have hD3Viable : dc3_PatchViable patch kappa :=
    (dc3_semipermeable_corridor_iff patch kappa).mpr ⟨hD3Low, hD3High⟩
  have hD3Gfp := dc3_semipermeable_viable_certifies_gfp patch kappa hD3Init hD3Viable
  have hD4Within : enforcer.envelope.withinEnvelope :=
    (unified_four_wall_totalDraw_le_headroom_iff enforcer.envelope hD4Init).mpr hD4Head
  have hD4Env := (dc4_non_sovereign_enforcement_corridor_iff enforcer hD4Init).mp
    ⟨hD4Pred, hD4Exc, hD4Within⟩
  have hD4Corridor : dc4_NonSovereignCorridor enforcer :=
    ⟨hD4Env.1, hD4Env.2.1, hD4Within⟩
  have hD5Fib := (dc5_structured_residual_witnesses_hidden_fiber M hD5Obs hD5Low hD5High).1
  have hD5Shrink := (dc5_residual_split_strictly_shrinks_blind_spot xs f split low mid high
    hD5Span hD5LM hD5MH hD5Align).2.2
  exact
    { corePillars := hCore
      coreSoilGfp := hSoilGfp
      d1CoupledCorridor := ⟨hD1Within, hD1Rate⟩
      d2RenewalStep := hD2Step
      d2RenewalGfp := hD2Gfp
      d3SpatialGfp := ⟨hD3Viable, hD3Gfp⟩
      d4PowerCorridor := hD4Corridor
      d5SeamDiscovery := ⟨hD5Fib, hD5Shrink⟩ }

set_option genInjectivity false in
/-- Inhabited cross-domain witness carrier for `UF2` (`DynamicCutCore` + Domains 1–5). -/
structure uf2_FullPictureWitness : Type 1 where
  mc : dc_MovingCut
  coupled : dc1_CoupledCutSystem
  shell : dc2_LineageShellState
  patch : dc3_PatchParams
  kappa : Nat
  enforcer : dc4_EnforcerSpec
  model : dc5_ResidualModel (Fin 4) Unit

/-- Joint dynamical predicate asserting valid convergence across `DynamicCutCore` and Domains 1–5. -/
def uf2_HoldsFullPicture (w : uf2_FullPictureWitness) : Prop :=
  let xs : List (Fin 4) :=
    [⟨0, Nat.zero_lt_succ 3⟩,
     ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩,
     ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩,
     ⟨3, Nat.lt_succ_self 3⟩]
  let split : Fin 4 → Bool := fun s => Nat.ble (dc5_residual w.model s) 1
  uf2_FullPictureSynthesis w.mc (fun _ => true) 3 0
    ⟨fun _ _ _ => True⟩ (fun _ _ => True)
    w.coupled w.shell w.patch w.kappa w.enforcer w.model xs (fun s => s.val) split

/-- Canonical constructive inhabitant of `uf2_FullPictureWitness`. -/
def uf2_canonicalFullPictureWitness : uf2_FullPictureWitness where
  mc := dc_canonicalMovingCut
  coupled := dc1_canonicalCoupledSystem
  shell := dc2_canonicalSenescentState
  patch := dc3_samplePatch
  kappa := 2
  enforcer := dc4_balancedCorridorSpec
  model := dc5_sampleModel

/-- Constructive verification that `uf2_canonicalFullPictureWitness` inhabits
`uf2_FullPictureSynthesis` via `uf2_moving_cut_full_picture_grand_synthesis`. -/
theorem uf2_canonicalFullPictureWitness_holds :
    uf2_HoldsFullPicture uf2_canonicalFullPictureWitness := by
  let xs : List (Fin 4) :=
    [⟨0, Nat.zero_lt_succ 3⟩,
     ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩,
     ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩,
     ⟨3, Nat.lt_succ_self 3⟩]
  let split : Fin 4 → Bool := fun s => Nat.ble (dc5_residual dc5_sampleModel s) 1
  let E := dc_toFourWallEnvelope dc_canonicalMovingCut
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
  have hSpan : dc5_CellSpan xs (fun s => s.val) 0 3 := by
    refine ⟨?_, ⟨⟨0, Nat.zero_lt_succ 3⟩, .head _, rfl⟩,
      ⟨⟨3, Nat.lt_succ_self 3⟩, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩⟩
    intro x _
    exact ⟨Nat.zero_le x.val, Nat.le_of_lt_succ x.isLt⟩
  have hAlign : ∀ x, x ∈ xs → (split x = true ↔ x.val ≤ 1) := by
    intro x _
    dsimp only [split, dc5_residual, dc5_sampleModel, dc5_absDiff]
    cases Nat.decLe x.val 0 with
    | isTrue h0 =>
      have hxEq0 : x.val = 0 := Nat.le_antisymm h0 (Nat.zero_le x.val)
      rw [if_pos h0, hxEq0]
      exact ⟨fun _ => Nat.zero_le 1, fun _ => rfl⟩
    | isFalse hPos =>
      rw [if_neg hPos, Nat.sub_zero]
      exact CoreHelpers.natBle_true_iff x.val 1
  exact uf2_moving_cut_full_picture_grand_synthesis
    dc_canonicalMovingCut (fun _ => true)
    (x := .balanced) (y := .hiddenFail)
    rfl rfl rfl (fun h => Bool.noConfusion h)
    (Nat.zero_lt_succ 9) (Nat.le_add_right 10 12)
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 6)))))))
    hCut ⟨fun _ _ _ => True⟩
    (c₁ := 0) (c₂ := 1) (a := .balanced) (b := .crossAlt)
    rfl (fun h => Bool.noConfusion h) rfl (fun h => Bool.noConfusion h)
    (fun _ _ => True) (fun _ _ => .inl trivial) 0
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))
    (Nat.le_refl 1)
    dc1_canonicalCoupledSystem
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 6)))))))))))
    rfl
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))))
    rfl
    ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.zero_le 3))))),
     Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))))⟩
    dc2_canonicalSenescentState
    (Nat.zero_lt_succ 3)
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.zero_le 5))))))
    (Nat.le_refl 5)
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))
    dc3_samplePatch 2
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.zero_le 3))))))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))
    dc4_balancedCorridorSpec
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 6)))))
    rfl rfl
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3))))
    dc5_sampleModel
    (s₁ := ⟨0, Nat.zero_lt_succ 3⟩) (s₂ := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩)
    rfl (Nat.zero_le 1) (Nat.lt_succ_self 1)
    xs (fun s => s.val) split 0 1 3 hSpan
    (Nat.zero_le 1) (Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)) hAlign

/-- **Complete UF2 Normative Non-Entailment (`uf2_full_picture_not_entails_orientation`, `0` axioms, `独 ⊭`):**
Even simultaneous convergence of `DynamicCutCore` (all 4 pillars + grounded soil) and all five
Full-Picture domains (`uf2_HoldsFullPicture`) remains `ParamIndep` of `StructuralRecurrence.Orientation`
and NEVER entails `Orientation.towardLife` (`向〔生〕`) via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem uf2_full_picture_not_entails_orientation :
    ¬ (∀ (w : uf2_FullPictureWitness) (o : Orientation),
        uf2_HoldsFullPicture w → o = Orientation.towardLife) :=
  ParamIndep.cannot_entail
    (D := uf2_FullPictureWitness) (V := Orientation)
    (law := fun w (_ : Orientation) => uf2_HoldsFullPicture w)
    (paramIndep_of_dynamics uf2_HoldsFullPicture)
    (Target := fun o => o = Orientation.towardLife)
    (d := uf2_canonicalFullPictureWitness)
    (v := Orientation.towardLife)
    (v₀ := Orientation.againstLife)
    uf2_canonicalFullPictureWitness_holds
    (fun hEq => Orientation.noConfusion hEq)

/-- Joint full-picture log snapshot across `DynamicCutCore` and Domains 1–5 (`验 ⊭`). -/
structure uf2_FullPictureLogSnap where
  coreCutOk : Bool
  d1CorridorOk : Bool
  d2RenewalOk : Bool
  d3SpatialOk : Bool
  d4PowerOk : Bool
  d5SeamOk : Bool

/-- Eternal full-picture viable trace. -/
def uf2_eternalFullPictureTrace (_ : Nat) : uf2_FullPictureLogSnap :=
  { coreCutOk := true, d1CorridorOk := true, d2RenewalOk := true,
    d3SpatialOk := true, d4PowerOk := true, d5SeamOk := true }

/-- Late-breach twin trace identical to `uf2_eternalFullPictureTrace` on all steps `< T`
and breaching simultaneously at step `T`. -/
def uf2_lateBreachFullPictureTrace (T t : Nat) : uf2_FullPictureLogSnap :=
  if Nat.blt t T then uf2_eternalFullPictureTrace t
  else { coreCutOk := false, d1CorridorOk := false, d2RenewalOk := false,
         d3SpatialOk := false, d4PowerOk := false, d5SeamOk := false }

/-- Finite prefix of length `T` of a full-picture trace. -/
def uf2_fullPicturePrefix : Nat → (Nat → uf2_FullPictureLogSnap) → List uf2_FullPictureLogSnap
  | 0, _ => []
  | n + 1, tr => uf2_fullPicturePrefix n tr ++ [tr n]

/-- Eternal full-picture log viability predicate. -/
def uf2_EternallyViableFullPicture (tr : Nat → uf2_FullPictureLogSnap) : Prop :=
  ∀ t, (tr t).coreCutOk = true ∧ (tr t).d1CorridorOk = true ∧ (tr t).d2RenewalOk = true ∧
       (tr t).d3SpatialOk = true ∧ (tr t).d4PowerOk = true ∧ (tr t).d5SeamOk = true

theorem uf2_fullPicturePrefix_agree (T : Nat) :
    ∀ k, k ≤ T →
      uf2_fullPicturePrefix k uf2_eternalFullPictureTrace =
      uf2_fullPicturePrefix k (uf2_lateBreachFullPictureTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hPrev := uf2_fullPicturePrefix_agree T k (Nat.le_trans (Nat.le_succ k) hLe)
    have hBlt : Nat.blt k T = true := CoreHelpers.natBlt_true_iff.mpr hLe
    have hAt : uf2_eternalFullPictureTrace k = uf2_lateBreachFullPictureTrace T k := by
      unfold uf2_lateBreachFullPictureTrace
      rw [hBlt]
      rfl
    show uf2_fullPicturePrefix k uf2_eternalFullPictureTrace ++ [uf2_eternalFullPictureTrace k] =
      uf2_fullPicturePrefix k (uf2_lateBreachFullPictureTrace T) ++ [uf2_lateBreachFullPictureTrace T k]
    rw [hPrev, hAt]

/-- **Complete UF2 Epistemic Boundary (`uf2_finite_logs_not_certify_full_picture`, `0` axioms, `验 ⊭`):**
For every finite horizon `T : Nat`, twin full-picture traces agree identically on `uf2_fullPicturePrefix T`
yet diverge at step `T`; hence via `Becoming.FinitePrefixFirewall`, every sound finite-prefix
refuter passes the late-breaching twin and no prefix-closed certificate can be both complete and sound. -/
theorem uf2_finite_logs_not_certify_full_picture (T : Nat) :
    uf2_fullPicturePrefix T uf2_eternalFullPictureTrace =
      uf2_fullPicturePrefix T (uf2_lateBreachFullPictureTrace T) ∧
    uf2_EternallyViableFullPicture uf2_eternalFullPictureTrace ∧
    ¬ uf2_EternallyViableFullPicture (uf2_lateBreachFullPictureTrace T) ∧
    (∀ refutes : List uf2_FullPictureLogSnap → Bool,
      (∀ tr, uf2_EternallyViableFullPicture tr → refutes (uf2_fullPicturePrefix T tr) = false) →
      refutes (uf2_fullPicturePrefix T (uf2_lateBreachFullPictureTrace T)) = false) ∧
    (∀ cert : (Nat → uf2_FullPictureLogSnap) → Prop,
      Closed (fun a b => uf2_fullPicturePrefix T a = uf2_fullPicturePrefix T b) cert →
      ¬ ((∀ tr, uf2_EternallyViableFullPicture tr → cert tr) ∧
         (∀ tr, cert tr → uf2_EternallyViableFullPicture tr))) := by
  have hAgree := uf2_fullPicturePrefix_agree T T (Nat.le_refl T)
  have hYes : uf2_EternallyViableFullPicture uf2_eternalFullPictureTrace :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hNo : ¬ uf2_EternallyViableFullPicture (uf2_lateBreachFullPictureTrace T) := by
    intro hAll
    have hAtT := (hAll T).1
    have hBlt : Nat.blt T T = false :=
      (CoreHelpers.natBlt_false_iff (a := T) (b := T)).mpr (Nat.le_refl T)
    have hEq : uf2_lateBreachFullPictureTrace T T =
        { coreCutOk := false, d1CorridorOk := false, d2RenewalOk := false,
          d3SpatialOk := false, d4PowerOk := false, d5SeamOk := false } := by
      unfold uf2_lateBreachFullPictureTrace
      rw [hBlt]
      rfl
    rw [hEq] at hAtT
    exact Bool.noConfusion hAtT
  refine ⟨hAgree, hYes, hNo, ?_, ?_⟩
  · intro refutes hSound
    exact Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      uf2_fullPicturePrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => uf2_fullPicturePrefix T a = uf2_fullPicturePrefix T b)
      (TailProp := uf2_EternallyViableFullPicture) hAgree hYes hNo cert hClosed).2.2

end UnificationFrontiers
