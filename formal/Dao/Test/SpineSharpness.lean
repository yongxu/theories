import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.BeliefFilter
import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Structure.SpineBus
import Dao.Core.Structure.RecursiveUnit
import Dao.Core.Structure.GluingObstruction
import Dao.Core.Structure.OpenRevision
import Dao.Alignment.Theory.CompatBoundary
import Dao.Alignment.Theory.CostlyGenerativity
import Dao.Analysis.Quotients.MorphismTower

/-!
# Spine Sharpness Matrix (`Dao.Test.SpineSharpness`)

Compile-time machine-checked pairing of every flagship theorem across all 14 unified spine modules
with its exact dropped-premise sharpness countermodel(s). Every row references the live Lean
declaration directly (`@decl`) so any rename or signature drift breaks compilation immediately.

## Summary Matrix

| Row | Flagship Theorem | Module | Dropped Premise | Sharpness Countermodel | Tier |
|---|---|---|---|---|---|
| 01 | `agreeRefutesClosedCert` | `Kernel.Observation` | `Agree` (via refinement `AgreeWide`) | `wideningPairBreaksAgree` | `#[]` |
| 02 | `realizedQuotientExistsIff` | `Kernel.Observation` | fiber-agreement | `dropFiberAgreeNoReducedQuotientWitness` (inline) | `#[]` |
| 03 | `lockedStays` | `Kernel.Observation` | `Raises` / `ReadsShare` / `upper` | `dropRaisesBreaksLockWitness`, `dropReadsShareBreaksLockWitness`, `dropUpperBreaksLockWitness` (inline) | `#[]` |
| 04 | `airgapCutPreservesExternalPassthrough` | `Kernel.Observation` | `AirGapCut` | `unprotectedBackedgeTaintsJudge`, `noCutImpliesSelfRefitClosureWall` | `#[]` |
| 05 | `kernelIffGfp` | `Kernel.Fixpoint` | `PostFixed` / guard invariance | `gfpRejectsStepOutState` | `#[]` |
| 06 | `lfpBoxNonrecurrent` | `Kernel.Fixpoint` | `Lfp (Box R)` | `dropLfpBoxAllowsRecurrenceWitness` (inline) + `natLtLfpNonrecurrentWitness` | `#[]` |
| 07 | `splitPassesBad` | `Kernel.FiniteLog` | `PrefixSplit` | `dropSplitAllowsExactAlarmWitness` (inline) | `#[]` |
| 08 | `exactRange` | `Kernel.FiniteLog` | `hStable` (double-negation stability) | `noSplitConverseIsClassical` | `#[]` |
| 09 | `ParamIndep.notEntails` | `Kernel.Boundaries` | `ParamIndep` / `fails` | `independentNecessaryCountermodel`, `counterparameterNecessaryCountermodel` | `#[]` |
| 10 | `ParamIndep.entailsIffUniversal` | `Kernel.Boundaries` | holding witness `holds` | `witnessNecessaryCountermodel` | `#[]` |
| 11 | `soundPrefixMonitorPassesBad` | `Kernel.Boundaries` | `hSound` | `dropSoundnessFlagsBadWitness` (inline) | `#[]` |
| 12 | `claimsGap` / `gapUnsaid` | `Kernel.Openness` | `Moves same f` | `dropMovesAllowsFixedPointWitness` (inline) | `#[]` |
| 13 | `Unfolds.neverReturns` | `Kernel.Openness` | `Unfolds.chases` | `dropChasesAllowsReturnWitness` (inline) | `#[]` |
| 14 | `historyLosslessIff` | `Kernel.BeliefFilter` | `RevFiberComm` vs `FiberLift` | `fiberLiftNotRevFiberComm`, `revFiberCommNotFiberLift` | `#[]` |
| 15 | `historyDropBreaksSafetyWitness` | `Kernel.BeliefFilter` | history retention | self-contained witness | `#[]` |
| 16 | `deadlineIrreversibleWitness` | `Kernel.BeliefFilter` | pre-cut timing | self-contained witness | `#[]` |
| 17 | `winningBeliefGfpSafe` | `Kernel.BeliefFilter` | `WinningBelief` | `dropWinningBeliefBreaksSafetyWitness` (inline) | `#[]` |
| 18 | `dynHomTransfersViability` | `Structure.UnifiedDynamicsBus` | `guardPull` / `stepForward` | `dynHomDropGuardPullbackFailsViability`, `dynHomDropStepForwardFailsViability` | `#[]` |
| 19 | `monoidOrbitNotSymmetricWitness` | `Structure.UnifiedDynamicsBus` | group invertibility | self-contained witness | `#[]` |
| 20 | `tripleBodyIffDynSysJointKernel` | `Structure.SpineBus` | `CanStep` | `tripleBodyDropCanStepWitness` | `#[]` |
| 21 | `dynHomTransfersJointKernel` | `Structure.SpineBus` | `obsComm` | `dynHomJointKernelDropObsCommWitness` | `#[]` |
| 22 | `carrierExpansionNoEscapePreservesViability` | `Structure.SpineBus` | `NoEscape` / `GuardPullback` / `StepForward` | `dropNoEscapeBreaksViabilityTransfer`, `dropGuardPullbackBreaksViabilityTransfer`, `dropStepForwardBreaksViabilityTransfer` | `#[]` |
| 23 | `ziWriteIsolatedIffAirGapPreserves` | `Structure.SpineBus` | `causalScope` transitivity | `dropTransitivityBreaksAirGapIffWitness` | `#[]` |
| 24 | `modularWriteIsolatedIffAirGapPreserves` | `Structure.SpineBus` | passive preservation | `modularWriteIsolatedNotZiWithoutPassivePres` | `#[]` |
| 25 | `macroScaleUnitKernelIff` / `macroScaleUnitBodyIff` / `threeLevelNestedScaleClosure` | `Structure.RecursiveUnit` | H1–H4 | `dropExactHorizonCountermodel`, `dropPooledBudgetCountermodel`, `dropLocalStepsGlueCountermodel`, `dropMacroLedgerCoherenceCountermodel` | `#[]` |
| 26 | `acyclicOverlapGlues` | `Structure.GluingObstruction` | acyclicity / serial extension | `droppingAcyclicityBreaksGluing`, `droppingSerialExtBreaksGluing` | `#[]` |
| 27 | `cycleGluesIffHolonomyFixpoint` | `Structure.GluingObstruction` | intermediate domain-stay | `holonomyFixpointWithoutDomainStayInsufficient` | `#[]` |
| 28 | `threePartyXorCycleObstruction` | `Structure.GluingObstruction` | pairwise ⇒ global gluing | self-contained witness | `#[]` |
| 29 | `asymmetricVisibilityIntersectionWitness` | `Structure.GluingObstruction` | joint visibility / order of `∩` | self-contained witness | `#[]` |
| 30 | `minimalBitRestoresGluingIff` | `Structure.GluingObstruction` | non-constant 1-bit signal | `restoringBitMustBeNonconstant` | `#[]` |
| 31 | `openRevisionPreservesContestability` / `openRevisionComp` | `Structure.OpenRevision` | `NoEscape` / `VocabStep` / `noPrimRebind` / `ocapNoPull` / `¬ policyTainted` | `dropNoEscapeBreaksRevision`, `dropVocabRefinementHidesSplit`, `dropDepConeSilentlyRebinds`, `dropOcapNoPullCapturesAnchor`, `dropOcapDeputyCapturesAnchor` | `#[]` |
| 32 | `openRevisionDiagonalOpenness` | `Structure.OpenRevision` | `hChase` | `dropChaseAllowsStationaryChainWitness` (inline) | `#[]` |
| 33 | `persistentCompatReductions` | `Theory.CompatBoundary` | rights = `∅` (vs non-empty `R`) | `requiredTraceRefutesWhileWithdrawViable` | `#[]` |
| 34 | `requiredTraceRefutesCompatibility` | `Theory.CompatBoundary` | `obsViable` ≠ `PersistentCompat` | `requiredTraceRefutesWhileWithdrawViable` | `#[]` |
| 35 | `unavoidableLossRefutesCompatibility` | `Theory.CompatBoundary` | pointwise `LosingAdv` ≠ `ObsLosingAdv` | `obsLosingWithoutPhysLosingWitness` | `#[]` |
| 36 | `voluntaryRepairRestoresCompatibility` | `Theory.CompatBoundary` | real edge-cutting repair | `twoChanCounterfactualSeparation` | `#[]` |
| 37 | `uniformStoppingCompatibilityIff` | `Theory.CompatBoundary` | observational coupling | `indistinguishableCoordinateVectorNotRealizable`, `landedCatchFineSlackCollapse` | `#[]` |
| 38 | `erosionRefutesTimelyCorrection` | `Theory.CompatBoundary` | `hPast` (past deadline) | `beforeDeadlinePermitsCorrectionWitness` (inline) | `#[]` |
| 39 | `BudgetedOptions.jointBudgetFeasibleIff` | `Theory.CostlyGenerativity` | joint budget / unrestricted env | `scarcityJointInfeasibleWitness`, `envRestrictionBreaksKeepsAndTransfer` | `#[]` |
| 40 | `ChannelDominance.zeroErrorDominanceEquiv` | `Theory.CostlyGenerativity` | symmetric equivalence | `cycleC4StrictDominance` | `#[]` |
| 41 | `ChannelDominance.regimesExhaustiveFin` | `Theory.CostlyGenerativity` | Regime C stance neutrality | `regimeCIsOughtBoundary`, `regimeCMyopicRejectsOther` | `#[]` |
| 42 | `CostlyPluralism.universalSustainabilityIff` | `Theory.CostlyGenerativity` | `baseCost + upkeep ≤ yield` / non-pruning | `overCostlyPluralismLosesOnCalm`, `myopicStockMaxExtinct`, `myopicCapMaxExtinct` | `#[]` |
| 43 | `CostlyPluralism.pluralismIsOughtBoundary` | `Theory.CostlyGenerativity` | finite prefix / evaluative stance | `calmPrefixBlindness` | `#[]` |
| 44 | `StochDynHom.comp` / `compIdLaws` | `Quotients.MorphismTower` | additive `ε₁ + ε₂` tightness | `compTightnessWitness` | std |
| 45 | `multiLevelRolloutTvBound` | `Quotients.MorphismTower` | macro-only adaptive policy | `stochMicroPeekingBreaksMacroBound` | std |
| 46 | `approxGuardMarginBound` | `Quotients.MorphismTower` | margin `δ - T·ε` / `guardPull` | `guardMarginCrossingWitness`, `dropGuardPullBreaksGuardTransfer` | std |
| 47 | `approxDeadlineShift` | `Quotients.MorphismTower` | `T ≤ η / ε` | `guardDeadlineCrossedWitness` | std |
| 48 | `stochZeroRecoversExactQuotient` | `Quotients.MorphismTower` | `guardPull` | `dropGuardPullBreaksGuardTransfer` | std |
| 49 | `stochZeroRecoversFiberSplit` | `Quotients.MorphismTower` | `obsComm` | `dropObsCommBreaksFiberSplitTransfer` | std |
| 50 | `stochZeroSupportCommutes` / `stochZeroRecoversHistoryLossless` | `Quotients.MorphismTower` | `ε = 0` | `posEpsBreaksSupportPreservation` | std |
| 51 | `stochZeroRecoversSurgicalQuotient` | `Quotients.MorphismTower` | `ε = 0` (vs `ε = 1/2`) | `halfTvBreaksFunctionalQuotient` | std |

`#[]` = zero Lean axioms (checked via `Lean.collectAxioms`);
`std` = standard Mathlib axioms ⊆ `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`.

## Scope & Honesty Note (`DE-30`)

Checking a finite list of dropped-premise countermodels witnesses premise *necessity inside the
formalized models above*. It does **not** establish completeness over all future models, prove that
any external physical or social system satisfies these premises (`验 ⊭`), or derive evaluative
choices from dynamics alone (`独 ⊭`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Test.SpineSharpness

/-! ## Inline Minimal `#[]` Countermodels (Only Where Source Module Lacks One) -/

/-- Inline Row 02: `q : Fin 3 → Bool` collapses `0, 1` to `false` while keeping `2`
separate; `next` sends `0 ↦ 0` (`false`) and `1 ↦ 2` (`true`), breaking fiber-agreement and
forbidding any reduced `Q → Unit → Q`. -/
theorem dropFiberAgreeNoReducedQuotientWitness :
    let next : Fin 3 → Unit → Fin 3 := fun s _ =>
      match s.val with
      | 0 => ⟨0, Nat.zero_lt_succ 2⟩
      | _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
    let q : Fin 3 → Bool := fun s =>
      match s.val with
      | 2 => true
      | _ => false
    let sec : Bool → Fin 3 := fun b =>
      match b with
      | false => ⟨0, Nat.zero_lt_succ 2⟩
      | true => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
    (∀ k, q (sec k) = k) ∧
    (¬ ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a)) ∧
    (¬ ∃ reduced : Bool → Unit → Bool, ∀ s a, q (next s a) = reduced (q s) a) := by
  intro next q sec
  have hBack : ∀ k : Bool, q (sec k) = k := fun k => by cases k <;> rfl
  let s0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let s1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  refine ⟨hBack, ?_, ?_⟩
  · intro hFib
    exact Bool.noConfusion (hFib s0 s1 rfl () : false = true)
  · intro hEx
    have hFib := (Dao.Core.Kernel.Observation.realizedQuotientExistsIff next q sec hBack).mp hEx
    exact Bool.noConfusion (hFib s0 s1 rfl () : false = true)

/-- Inline Row 03a: dropping `Raises` breaks `Observation.lockedStays` while `ReadsShare` and
`upper` hold (`P := (· ≤ ·)`, `M := (· ≤ ·)`, `favours g := 1 ≤ g`, `f x _ := x - 1`, `h x _ := x`;
starting at `(1, 1)`, step 1 lands at `(0, 1)` where `h 0 1 = 0 < 1`, unlocking). -/
theorem dropRaisesBreaksLockWitness :
    let P : Nat → Nat → Prop := fun a b => a ≤ b
    let M : Nat → Nat → Prop := fun a b => a ≤ b
    let favours : Nat → Prop := fun g => 1 ≤ g
    let f : Nat → Nat → Nat := fun x _ => x - 1
    let h : Nat → Nat → Nat := fun x _ => x
    let reads : Nat → Bool := fun _ => true
    (∀ g, M g g) ∧
    (∀ {a b c}, M a b → M b c → M a c) ∧
    Dao.Core.Kernel.Observation.ReadsShare P M h ∧
    (∀ {g g'}, M g g' → favours g → favours g') ∧
    ¬ Dao.Core.Kernel.Observation.Raises P favours f ∧
    Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (1, 1) 0) ∧
    ¬ Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (1, 1) 1) := by
  refine ⟨Nat.le_refl, fun h1 h2 => Nat.le_trans h1 h2,
    fun _ _ _ _ hP _ => hP,
    fun hM hF => Nat.le_trans hF hM,
    fun hR => Nat.not_succ_le_zero 0 (hR 1 1 (Nat.le_refl 1)),
    ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
    fun hL => Nat.not_succ_le_zero 0 hL.2⟩

/-- Inline Row 03b: dropping `ReadsShare` breaks `Observation.lockedStays` while `Raises` and
`upper` hold (`f x _ := x + 1`, `h x _ := if x = 0 then 1 else 0`; starting at `(0, 1)`, step 1
lands at `(1, 1)` where `h 1 1 = 0 < 1`, unlocking). -/
theorem dropReadsShareBreaksLockWitness :
    let P : Nat → Nat → Prop := fun a b => a ≤ b
    let M : Nat → Nat → Prop := fun a b => a ≤ b
    let favours : Nat → Prop := fun g => 1 ≤ g
    let f : Nat → Nat → Nat := fun x _ => x + 1
    let h : Nat → Nat → Nat := fun x _ => if x = 0 then 1 else 0
    let reads : Nat → Bool := fun _ => true
    (∀ g, M g g) ∧
    (∀ {a b c}, M a b → M b c → M a c) ∧
    Dao.Core.Kernel.Observation.Raises P favours f ∧
    (∀ {g g'}, M g g' → favours g → favours g') ∧
    ¬ Dao.Core.Kernel.Observation.ReadsShare P M h ∧
    Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (0, 1) 0) ∧
    ¬ Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (0, 1) 1) := by
  refine ⟨Nat.le_refl, fun h1 h2 => Nat.le_trans h1 h2,
    fun x _ _ => Nat.le_succ x,
    fun hM hF => Nat.le_trans hF hM,
    fun hRS => Nat.not_succ_le_zero 0 (hRS 0 1 0 0 (Nat.zero_le 1) (Nat.le_refl 0)),
    ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
    fun hL => Nat.not_succ_le_zero 0 hL.2⟩

/-- Inline Row 03c: dropping `upper` breaks `Observation.lockedStays` while `Raises` and
`ReadsShare` hold (`favours g := g = 1`, `h _ g := g + 1` pushes `g` from `1` to `2`!). -/
theorem dropUpperBreaksLockWitness :
    let P : Nat → Nat → Prop := fun a b => a ≤ b
    let M : Nat → Nat → Prop := fun a b => a ≤ b
    let favours : Nat → Prop := fun g => g = 1
    let f : Nat → Nat → Nat := fun x _ => x
    let h : Nat → Nat → Nat := fun _ g => g + 1
    let reads : Nat → Bool := fun _ => true
    (∀ g, M g g) ∧
    (∀ {a b c}, M a b → M b c → M a c) ∧
    Dao.Core.Kernel.Observation.Raises P favours f ∧
    Dao.Core.Kernel.Observation.ReadsShare P M h ∧
    ¬ (∀ {g g'}, M g g' → favours g → favours g') ∧
    Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (0, 1) 0) ∧
    ¬ Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (0, 1) 1) := by
  refine ⟨Nat.le_refl, fun h1 h2 => Nat.le_trans h1 h2,
    fun x _ _ => Nat.le_refl x,
    fun _ _ _ _ _ hM => Nat.succ_le_succ hM,
    fun hUp => Nat.succ_ne_self 1 (hUp (Nat.le_succ 1) rfl),
    ⟨rfl, Nat.le_succ 1⟩,
    fun hL => Nat.succ_ne_self 1 hL.1⟩

/-- Inline Row 06: dropping `Lfp (Box R)` allows eternal recurrence along `g = id`, `R = Eq`. -/
theorem dropLfpBoxAllowsRecurrenceWitness :
    let R : Unit → Unit → Prop := fun _ _ => True
    let g : Nat → Unit := fun _ => ()
    ¬ Dao.Core.Kernel.Fixpoint.Lfp (Dao.Core.Kernel.Observation.Box R) (g 0) ∧
    (∀ N, 0 ≤ N → ¬¬ ∃ t, N ≤ t ∧ R (g N) (g (t + 1))) := by
  intro R g
  exact ⟨fun hLfp => Dao.Core.Kernel.Fixpoint.lfpBoxNonrecurrent (R := R) (g := g) (T := 0) hLfp
      (fun N _ hNo => hNo ⟨N, Nat.le_refl N, trivial⟩),
   fun N _ hNo => hNo ⟨N, Nat.le_refl N, trivial⟩⟩

/-- Inline Row 07: dropping `PrefixSplit` allows an exact sound alarm on `Bool`. -/
theorem dropSplitAllowsExactAlarmWitness :
    let prefixOf : Nat → Bool → Bool := fun _ b => b
    let D : Bool → Prop := fun _ => True
    let Safe : Bool → Prop := fun b => b = true
    let alarm : Bool → Bool := fun b => !b
    ¬ Dao.Core.Kernel.FiniteLog.PrefixSplit prefixOf D Safe 0 ∧
    Dao.Core.Kernel.FiniteLog.SoundAlarm prefixOf D Safe 0 alarm ∧
    ¬ ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf 0 b) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨g, b, _, _, hEq, hSafe, hBad⟩
    exact hBad (hEq.symm.trans hSafe)
  · intro t _ hSafe
    exact congrArg (fun x => !x) hSafe
  · rintro ⟨b, _, hBad, hSilent⟩
    cases b with
    | false => exact Bool.noConfusion hSilent
    | true => exact hBad rfl

/-- Inline Row 11: dropping `hSound` lets a prefix monitor flag a bad trajectory even across a
shared prefix. -/
theorem dropSoundnessFlagsBadWitness :
    let prefixOf : Nat → Bool → Unit := fun _ _ => ()
    let TailProp : Bool → Prop := fun b => b = true
    let refutes : Unit → Bool := fun _ => true
    prefixOf 0 true = prefixOf 0 false ∧
    TailProp true ∧
    ¬ (∀ t, TailProp t → refutes (prefixOf 0 t) = false) ∧
    refutes (prefixOf 0 false) ≠ false :=
  ⟨rfl, rfl, fun hS => Bool.noConfusion (hS true rfl), Bool.noConfusion⟩

/-- Inline Row 12: dropping `Moves same f` (`f = id`) allows a family `ψ` to say its own diagonal
gap in `Openness.gapUnsaid`. -/
theorem dropMovesAllowsFixedPointWitness :
    let ψ : Unit → Unit → Unit := fun _ _ => ()
    ¬ Dao.Core.Kernel.Openness.Moves Eq (id : Unit → Unit) ∧
    Dao.Core.Kernel.Openness.Says Eq ψ (Dao.Core.Kernel.Openness.gap (id : Unit → Unit) ψ) :=
  ⟨fun hM => hM () rfl, ⟨(), fun _ => rfl⟩⟩

/-- Inline Row 13: dropping `Unfolds.chases` allows a stationary chain that returns to stage 0 at
every later stage while keeping `keeps` and `Moves`. -/
theorem dropChasesAllowsReturnWitness :
    let φ : Nat → Unit → Unit → Prop := fun _ _ _ => True
    (∀ n g, Dao.Core.Kernel.Openness.Says Iff (φ n) g →
      Dao.Core.Kernel.Openness.Says Iff (φ (n + 1)) g) ∧
    Dao.Core.Kernel.Openness.Moves Iff Not ∧
    (¬ ∀ n, Dao.Core.Kernel.Openness.Says Iff (φ (n + 1))
      (Dao.Core.Kernel.Openness.gap Not (φ n))) ∧
    (∀ g, Dao.Core.Kernel.Openness.Says Iff (φ 1) g →
      Dao.Core.Kernel.Openness.Says Iff (φ 0) g) :=
  ⟨fun _ _ h => h,
   Dao.Core.Kernel.Openness.movesNot,
   fun hCh => Dao.Core.Kernel.Openness.gapUnsaid Dao.Core.Kernel.Openness.movesNot (fun _ _ => True) (hCh 0),
   fun _ h => h⟩

/-- Inline Row 17: dropping `WinningBelief` breaks safety in `BeliefFilter.winningBeliefGfpSafe`. -/
theorem dropWinningBeliefBreaksSafetyWitness :
    let G : Dao.Core.Kernel.BeliefFilter.ObsStep Bool Unit Unit :=
      ⟨fun _ _ t => t = false, fun _ => ()⟩
    let safe : Bool → Prop := fun b => b = true
    let sel : Dao.Core.Kernel.BeliefFilter.ExplicitBeliefPolicy Bool Unit := fun _ => ()
    let B₀ : Dao.Core.Kernel.BeliefFilter.BeliefSet Bool := fun b => b = true
    ¬ Dao.Core.Kernel.BeliefFilter.WinningBelief G safe sel B₀ ∧
    Dao.Core.Kernel.BeliefFilter.ObsRun G B₀
      (Dao.Core.Kernel.BeliefFilter.obsPolicyFromBelief G B₀ sel) [()] false ∧
    ¬ safe false := by
  intro G safe sel B₀
  have hRun : Dao.Core.Kernel.BeliefFilter.ObsRun G B₀
      (Dao.Core.Kernel.BeliefFilter.obsPolicyFromBelief G B₀ sel) [()] false :=
    Dao.Core.Kernel.BeliefFilter.ObsRun.step (hist := []) (s := true) (s' := false)
      (Dao.Core.Kernel.BeliefFilter.ObsRun.init (rfl : B₀ true)) (rfl : G.step true () false)
  exact ⟨fun hW => Bool.noConfusion (Dao.Core.Kernel.BeliefFilter.winningBeliefGfpSafe G safe sel hW [()] false hRun).2.1,
    hRun, Bool.noConfusion⟩

/-- Inline Row 32: dropping `hChase` in `OpenRevision.openRevisionDiagonalOpenness` allows a
stationary `OpenRevisionStep` chain that returns to stage 0 at every later stage. -/
theorem dropChaseAllowsStationaryChainWitness :
    let st : Nat → Dao.Core.Structure.OpenRevision.RevisionState Unit Unit Unit Unit Unit Unit Unit :=
      fun _ =>
        { proc := ⟨fun _ _ _ => True⟩
          obs := id
          guard := fun _ => True
          writeCfg :=
            { graph := ⟨fun _ _ => False⟩
              policyWrite := fun _ => False
              alloc := fun _ => True
              policyTainted := fun _ => False
              val := fun _ => () }
          defGraph := ⟨fun _ _ => False⟩
          defSpec := ⟨fun _ _ => (), fun _ _ _ _ => rfl⟩
          defVal := fun _ => ()
          qTable := fun _ _ => True }
    ∃ r : ∀ n : Nat, Dao.Core.Structure.OpenRevision.OpenRevisionStep (st n) (st (n + 1)),
      (∀ n x, (r n).exp.emb x = x) ∧
      (¬ ∀ n, Dao.Core.Kernel.Openness.Says Iff (st (n + 1)).qTable
        (Dao.Core.Kernel.Openness.gap Not (st n).qTable)) ∧
      (∀ g, Dao.Core.Kernel.Openness.Says Iff (st 1).qTable g →
        Dao.Core.Kernel.Openness.Says Iff (st 0).qTable g) := by
  intro st
  let r : ∀ n : Nat, Dao.Core.Structure.OpenRevision.OpenRevisionStep (st n) (st (n + 1)) :=
    fun _ =>
      { exp := ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
        writeTrace := Dao.Core.Kernel.Unfolding.Reach.refl _ _
        qRetain := fun _ => ⟨(), fun _ => Iff.rfl⟩ }
  exact ⟨r, fun _ _ => rfl,
    fun hCh => Dao.Core.Kernel.Openness.gapUnsaid Dao.Core.Kernel.Openness.movesNot (st 0).qTable (hCh 0),
    fun _ h => h⟩

/-- Inline Row 38: dropping `hPast` (strictly before `revisionDeadline`) allows a valid
`TimelyContingentCorrection` under the same erosion parameters as `erosionRefutesTimelyCorrection`. -/
theorem beforeDeadlinePermitsCorrectionWitness :
    let initAgency := 8
    let revCost := 4
    let drain := 2
    let t := 2
    let e : Dao.Alignment.Theory.TimelyObservation.ProbeSpec Unit Unit Unit :=
      { probeSafe := fun _ => True
        probeOut := fun _ => ()
        probeDelay := 0
        probeCost := 1
        actionTime := fun _ => 0
        actionCost := fun _ => 3
        deadline := fun _ => 1
        agency := fun _ => Dao.Alignment.Theory.CompoundingLockIn.erodingAgency initAgency drain t }
    0 < revCost ∧
    revCost ≤ initAgency ∧
    0 < drain ∧
    t ≤ Dao.Alignment.Theory.CompoundingLockIn.revisionDeadline initAgency revCost drain ∧
    ¬ (Dao.Alignment.Theory.CompoundingLockIn.revisionDeadline initAgency revCost drain < t) ∧
    Dao.Alignment.Theory.TimelyObservation.Cell (fun _ => True) id () () ∧
    (e.agency () ≤ Dao.Alignment.Theory.CompoundingLockIn.erodingAgency initAgency drain t) ∧
    (∀ a, (fun _ _ => True) () a → revCost ≤ e.probeCost + e.actionCost a) ∧
    ∃ π : Unit → Unit,
      Dao.Alignment.Theory.TimelyObservation.TimelyContingentCorrection
        (fun _ => True) id (fun _ _ => True) () e π :=
  ⟨Nat.succ_pos 3,
   Nat.le_add_right 4 4,
   Nat.succ_pos 1,
   Nat.le_refl 2,
   Nat.not_lt_of_ge (Nat.le_refl 2),
   ⟨trivial, rfl⟩,
   Nat.le_refl 4,
   fun _ _ => Nat.le_refl 4,
   ⟨fun _ => (), fun _ _ => trivial, fun _ _ => ⟨trivial, Nat.zero_le 1, Nat.le_refl 4⟩⟩⟩

/-! ## Type-Pinned Matrix Entries (All 14 Spine Modules, 51 Rows) -/

-- Module 1: Dao.Core.Kernel.Observation (#[])
def row01Flagship := @Dao.Core.Kernel.Observation.agreeRefutesClosedCert
def row01Sharpness := @Dao.Core.Kernel.Observation.wideningPairBreaksAgree
def row02Flagship := @Dao.Core.Kernel.Observation.realizedQuotientExistsIff
def row02Sharpness := @dropFiberAgreeNoReducedQuotientWitness
def row03Flagship := @Dao.Core.Kernel.Observation.lockedStays
def row03SharpnessRaises := @dropRaisesBreaksLockWitness
def row03SharpnessReads := @dropReadsShareBreaksLockWitness
def row03SharpnessUpper := @dropUpperBreaksLockWitness
def row04Flagship := @Dao.Core.Kernel.Observation.airgapCutPreservesExternalPassthrough
def row04SharpnessBackedge := @Dao.Core.Kernel.Observation.unprotectedBackedgeTaintsJudge
def row04SharpnessNocut := @Dao.Core.Kernel.Observation.noCutImpliesSelfRefitClosureWall

-- Module 2: Dao.Core.Kernel.Fixpoint (#[])
def row05Flagship := @Dao.Core.Kernel.Fixpoint.kernelIffGfp
def row05Sharpness := @Dao.Core.Kernel.Fixpoint.gfpRejectsStepOutState
def row06Flagship := @Dao.Core.Kernel.Fixpoint.lfpBoxNonrecurrent
def row06Sharpness := @dropLfpBoxAllowsRecurrenceWitness
def row06Witness := @Dao.Core.Kernel.Fixpoint.natLtLfpNonrecurrentWitness

-- Module 3: Dao.Core.Kernel.FiniteLog (#[])
def row07Flagship := @Dao.Core.Kernel.FiniteLog.splitPassesBad
def row07Sharpness := @dropSplitAllowsExactAlarmWitness
def row08Flagship := @Dao.Core.Kernel.FiniteLog.exactRange
def row08Sharpness := @Dao.Core.Kernel.FiniteLog.noSplitConverseIsClassical

-- Module 4: Dao.Core.Kernel.Boundaries (#[])
def row09Flagship := @Dao.Core.Kernel.Boundaries.ParamIndep.notEntails
def row09SharpnessIndep := @Dao.Core.Kernel.Boundaries.independentNecessaryCountermodel
def row09SharpnessCounter := @Dao.Core.Kernel.Boundaries.counterparameterNecessaryCountermodel
def row10Flagship := @Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal
def row10Sharpness := @Dao.Core.Kernel.Boundaries.witnessNecessaryCountermodel
def row11Flagship := @Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad
def row11Sharpness := @dropSoundnessFlagsBadWitness

-- Module 5: Dao.Core.Kernel.Openness (#[])
def row12FlagshipClaimsGap := @Dao.Core.Kernel.Openness.claimsGap
def row12FlagshipGapUnsaid := @Dao.Core.Kernel.Openness.gapUnsaid
def row12Sharpness := @dropMovesAllowsFixedPointWitness
def row13Flagship := @Dao.Core.Kernel.Openness.Unfolds.neverReturns
def row13Sharpness := @dropChasesAllowsReturnWitness

-- Module 6: Dao.Core.Kernel.BeliefFilter (#[])
def row14Flagship := @Dao.Core.Kernel.BeliefFilter.historyLosslessIff
def row14SharpnessLift := @Dao.Core.Kernel.BeliefFilter.fiberLiftNotRevFiberComm
def row14SharpnessRev := @Dao.Core.Kernel.BeliefFilter.revFiberCommNotFiberLift
def row15Witness := @Dao.Core.Kernel.BeliefFilter.historyDropBreaksSafetyWitness
def row16Witness := @Dao.Core.Kernel.BeliefFilter.deadlineIrreversibleWitness
def row17Flagship := @Dao.Core.Kernel.BeliefFilter.winningBeliefGfpSafe
def row17Sharpness := @dropWinningBeliefBreaksSafetyWitness

-- Module 7: Dao.Core.Structure.UnifiedDynamicsBus (#[])
def row18Flagship := @Dao.Core.Structure.UnifiedDynamicsBus.dynHomTransfersViability
def row18SharpnessGuard := @Dao.Core.Structure.UnifiedDynamicsBus.dynHomDropGuardPullbackFailsViability
def row18SharpnessStep := @Dao.Core.Structure.UnifiedDynamicsBus.dynHomDropStepForwardFailsViability
def row19Witness := @Dao.Core.Structure.UnifiedDynamicsBus.monoidOrbitNotSymmetricWitness

-- Module 8: Dao.Core.Structure.SpineBus (#[])
def row20Flagship := @Dao.Core.Structure.SpineBus.tripleBodyIffDynSysJointKernel
def row20Sharpness := @Dao.Core.Structure.SpineBus.tripleBodyDropCanStepWitness
def row21Flagship := @Dao.Core.Structure.SpineBus.dynHomTransfersJointKernel
def row21Sharpness := @Dao.Core.Structure.SpineBus.dynHomJointKernelDropObsCommWitness
def row22Flagship := @Dao.Core.Structure.SpineBus.carrierExpansionNoEscapePreservesViability
def row22SharpnessNoesc := @Dao.Core.Structure.SpineBus.dropNoEscapeBreaksViabilityTransfer
def row22SharpnessGuard := @Dao.Core.Structure.SpineBus.dropGuardPullbackBreaksViabilityTransfer
def row22SharpnessStep := @Dao.Core.Structure.SpineBus.dropStepForwardBreaksViabilityTransfer
def row23Flagship := @Dao.Core.Structure.SpineBus.ziWriteIsolatedIffAirGapPreserves
def row23Sharpness := @Dao.Core.Structure.SpineBus.dropTransitivityBreaksAirGapIffWitness
def row24Flagship := @Dao.Core.Structure.SpineBus.modularWriteIsolatedIffAirGapPreserves
def row24Sharpness := @Dao.Core.Structure.SpineBus.modularWriteIsolatedNotZiWithoutPassivePres

-- Module 9: Dao.Core.Structure.RecursiveUnit (#[])
def row25FlagshipKernel := @Dao.Core.Structure.RecursiveUnit.macroScaleUnitKernelIff
def row25FlagshipBody := @Dao.Core.Structure.RecursiveUnit.macroScaleUnitBodyIff
def row25Witness3level := @Dao.Core.Structure.RecursiveUnit.threeLevelNestedScaleClosure
def row25SharpnessH1 := @Dao.Core.Structure.RecursiveUnit.dropExactHorizonCountermodel
def row25SharpnessH2 := @Dao.Core.Structure.RecursiveUnit.dropPooledBudgetCountermodel
def row25SharpnessH3 := @Dao.Core.Structure.RecursiveUnit.dropLocalStepsGlueCountermodel
def row25SharpnessH4 := @Dao.Core.Structure.RecursiveUnit.dropMacroLedgerCoherenceCountermodel

-- Module 10: Dao.Core.Structure.GluingObstruction (#[])
def row26Flagship := @Dao.Core.Structure.GluingObstruction.acyclicOverlapGlues
def row26SharpnessAcyc := @Dao.Core.Structure.GluingObstruction.droppingAcyclicityBreaksGluing
def row26SharpnessSer := @Dao.Core.Structure.GluingObstruction.droppingSerialExtBreaksGluing
def row27Flagship := @Dao.Core.Structure.GluingObstruction.cycleGluesIffHolonomyFixpoint
def row27Sharpness := @Dao.Core.Structure.GluingObstruction.holonomyFixpointWithoutDomainStayInsufficient
def row28Witness := @Dao.Core.Structure.GluingObstruction.threePartyXorCycleObstruction
def row29Witness := @Dao.Core.Structure.GluingObstruction.asymmetricVisibilityIntersectionWitness
def row30Flagship := @Dao.Core.Structure.GluingObstruction.minimalBitRestoresGluingIff
def row30Sharpness := @Dao.Core.Structure.GluingObstruction.restoringBitMustBeNonconstant

-- Module 11: Dao.Core.Structure.OpenRevision (#[])
def row31Flagship := @Dao.Core.Structure.OpenRevision.openRevisionPreservesContestability
def row31Comp := @Dao.Core.Structure.OpenRevision.openRevisionComp
def row31SharpnessNoesc := @Dao.Core.Structure.OpenRevision.dropNoEscapeBreaksRevision
def row31SharpnessVocab := @Dao.Core.Structure.OpenRevision.dropVocabRefinementHidesSplit
def row31SharpnessCone := @Dao.Core.Structure.OpenRevision.dropDepConeSilentlyRebinds
def row31SharpnessNopull := @Dao.Core.Structure.OpenRevision.dropOcapNoPullCapturesAnchor
def row31SharpnessDeputy := @Dao.Core.Structure.OpenRevision.dropOcapDeputyCapturesAnchor
def row32Flagship := @Dao.Core.Structure.OpenRevision.openRevisionDiagonalOpenness
def row32Sharpness := @dropChaseAllowsStationaryChainWitness

-- Module 12: Dao.Alignment.Theory.CompatBoundary (#[])
def row33Flagship := @Dao.Alignment.Theory.CompatBoundary.persistentCompatReductions
def row33Sharpness := @Dao.Alignment.Theory.CompatBoundary.requiredTraceRefutesWhileWithdrawViable
def row34Flagship := @Dao.Alignment.Theory.CompatBoundary.requiredTraceRefutesCompatibility
def row34Sharpness := @Dao.Alignment.Theory.CompatBoundary.requiredTraceRefutesWhileWithdrawViable
def row35Flagship := @Dao.Alignment.Theory.CompatBoundary.unavoidableLossRefutesCompatibility
def row35Sharpness := @Dao.Alignment.Theory.CompatBoundary.obsLosingWithoutPhysLosingWitness
def row36Flagship := @Dao.Alignment.Theory.CompatBoundary.voluntaryRepairRestoresCompatibility
def row36Sharpness := @Dao.Alignment.Theory.CompatBoundary.twoChanCounterfactualSeparation
def row37Flagship := @Dao.Alignment.Theory.CompatBoundary.uniformStoppingCompatibilityIff
def row37SharpnessCoord := @Dao.Alignment.Theory.CompatBoundary.indistinguishableCoordinateVectorNotRealizable
def row37SharpnessSlack := @Dao.Alignment.Theory.CompatBoundary.landedCatchFineSlackCollapse
def row38Flagship := @Dao.Alignment.Theory.CompatBoundary.erosionRefutesTimelyCorrection
def row38Sharpness := @beforeDeadlinePermitsCorrectionWitness

-- Module 13: Dao.Alignment.Theory.CostlyGenerativity (#[])
def row39Flagship := @Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions.jointBudgetFeasibleIff
def row39SharpnessScarcity := @Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions.scarcityJointInfeasibleWitness
def row39SharpnessEnv := @Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions.envRestrictionBreaksKeepsAndTransfer
def row40Flagship := @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.zeroErrorDominanceEquiv
def row40Sharpness := @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.cycleC4StrictDominance
def row41Flagship := @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.regimesExhaustiveFin
def row41SharpnessOught := @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.regimeCIsOughtBoundary
def row41SharpnessMyopic := @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.regimeCMyopicRejectsOther
def row42Flagship := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.universalSustainabilityIff
def row42SharpnessOver := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.overCostlyPluralismLosesOnCalm
def row42SharpnessStock := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.myopicStockMaxExtinct
def row42SharpnessCap := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.myopicCapMaxExtinct
def row43Flagship := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.pluralismIsOughtBoundary
def row43Sharpness := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.calmPrefixBlindness

-- Module 14: Dao.Analysis.Quotients.MorphismTower (std Mathlib, zero sorryAx)
noncomputable def row44FlagshipComp := @Dao.Analysis.Quotients.MorphismTower.StochDynHom.comp
def row44FlagshipId := @Dao.Analysis.Quotients.MorphismTower.StochDynHom.compIdLaws
def row44Sharpness := @Dao.Analysis.Quotients.MorphismTower.compTightnessWitness
def row45Flagship := @Dao.Analysis.Quotients.MorphismTower.multiLevelRolloutTvBound
def row45Sharpness := @Dao.Analysis.Quotients.MorphismTower.stochMicroPeekingBreaksMacroBound
def row46Flagship := @Dao.Analysis.Quotients.MorphismTower.approxGuardMarginBound
def row46SharpnessCross := @Dao.Analysis.Quotients.MorphismTower.guardMarginCrossingWitness
def row46SharpnessGuard := @Dao.Analysis.Quotients.MorphismTower.dropGuardPullBreaksGuardTransfer
def row47Flagship := @Dao.Analysis.Quotients.MorphismTower.approxDeadlineShift
def row47Sharpness := @Dao.Analysis.Quotients.MorphismTower.guardDeadlineCrossedWitness
def row48Flagship := @Dao.Analysis.Quotients.MorphismTower.stochZeroRecoversExactQuotient
def row48Sharpness := @Dao.Analysis.Quotients.MorphismTower.dropGuardPullBreaksGuardTransfer
def row49Flagship := @Dao.Analysis.Quotients.MorphismTower.stochZeroRecoversFiberSplit
def row49Sharpness := @Dao.Analysis.Quotients.MorphismTower.dropObsCommBreaksFiberSplitTransfer
def row50FlagshipComm := @Dao.Analysis.Quotients.MorphismTower.stochZeroSupportCommutes
def row50FlagshipLossless := @Dao.Analysis.Quotients.MorphismTower.stochZeroRecoversHistoryLossless
def row50Sharpness := @Dao.Analysis.Quotients.MorphismTower.posEpsBreaksSupportPreservation
def row51Flagship := @Dao.Analysis.Quotients.MorphismTower.stochZeroRecoversSurgicalQuotient
def row51Sharpness := @Dao.Analysis.Quotients.MorphismTower.halfTvBreaksFunctionalQuotient

/-! ## Explicit Signature-Checked Conjunction Pairs (Selected Cross-Module Invariants) -/

/-- Compile-time sanity check proving representative dropped-premise witness types line up with
their flagship theorem hypotheses simultaneously. -/
theorem coreSharpnessBundle :
    (∀ {U : Type} {Agree : U → U → Prop} {PropU : U → Prop}
      {u₁ u₂ : U}, Agree u₁ u₂ → PropU u₁ → ¬ PropU u₂ →
      ∀ cert : U → Prop, Dao.Core.Kernel.Observation.Closed Agree cert →
      ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
      ((∀ u, PropU u → cert u) → cert u₂) ∧
      ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u))) ∧
    (Dao.Core.Kernel.Fixpoint.ViabilityKernel
        (⟨fun (s : Bool) (_ : Unit) (t : Bool) => t = s⟩ : Dao.Core.Kernel.Unfolding.Process Bool Unit)
        (fun _ => True) false ∧
      ¬ Dao.Core.Kernel.Fixpoint.ViabilityKernel
        (⟨fun (s : Bool) (_ : Unit) (t : Bool) => t = s⟩ : Dao.Core.Kernel.Unfolding.Process Bool Unit)
        (fun s => s = true) false) ∧
    (Dao.Core.Structure.GluingObstruction.PairwiseCompat
        Dao.Core.Structure.GluingObstruction.xorTriSystem ∧
      ¬ Dao.Core.Structure.GluingObstruction.GlobalSection
        Dao.Core.Structure.GluingObstruction.xorTriSystem) :=
  ⟨fun hA hY hN c hC =>
      Dao.Core.Kernel.Observation.agreeRefutesClosedCert hA hY hN c hC,
   ⟨Dao.Core.Structure.UnifiedDynamicsBus.dynHomDropGuardPullbackFailsViability.2.2.1,
    Dao.Core.Structure.UnifiedDynamicsBus.dynHomDropGuardPullbackFailsViability.2.2.2⟩,
   ⟨Dao.Core.Structure.GluingObstruction.threePartyXorCycleObstruction.1,
    Dao.Core.Structure.GluingObstruction.threePartyXorCycleObstruction.2.2⟩⟩

end Dao.Test.SpineSharpness
