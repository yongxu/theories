import Dao.Test.Audit
import Dao.Core
import Dao.Analysis
import Dao.Learning
import Dao.Alignment
import Dao.Alignment.Quarantined.ChangeEvidence
import Dao.Alignment.Quarantined.FormedSwitch
import Dao.Alignment.Quarantined.HiddenWiring
import Dao.Alignment.Quarantined.LastReading
import Dao.Alignment.Quarantined.LocalOverwrite
import Dao.Alignment.Quarantined.OssCommitSplitBridge
import Dao.Alignment.Quarantined.PairErasure
import Dao.Alignment.Quarantined.PhasedCopy
import Dao.Alignment.Quarantined.PhasedStream
import Dao.Alignment.Quarantined.ReceiverStream
import Dao.Alignment.Quarantined.SharedPulse
import Dao.Alignment.Quarantined.SharedSwitch

/-!
# Black-Box Axiom, Purity & Pillar Audit (`Dao.Test.Axioms`)

Enforces the zero-exemption strict-`#[]` `Init`-only contract across every module under
`zeroAxiomPrefixes` (excl. `Dao.Core.Meta`) and Tier-3 quarantined
`Dao.Alignment.Quarantined.*`, standard-axiom Mathlib bounds on `Dao.Analysis`,
Mathlib-backed `Dao.Learning`/`Dao.Alignment`, and `Dao.Core.Meta`, plus
`[[declaration_contracts]]` from `formal/layers.toml`:
1. Single-pass `Lean.collectAxioms` sweep over `env.constants`, attributing every declaration
   strictly via `env.getModuleIdxFor?` (`env.header.moduleNames[idx]`), never string prefixes.
2. Zero exemptions: `#[]` (no `.injEq` `propext` leakage) is mandatory for every zero-axiom
   module and every quarantined module.
3. Upper-bound declaration contracts (`axioms ⊆ max_axioms ∧ ¬ sorryAx`) for selected declarations
   in Mathlib-backed modules and public spine APIs.
4. `Dao.Core.Meta` isolation check, structured `@[pillar]`/`@[refines]`/`@[analogous_to]`
   validation (acyclicity, existence, coverage), and **strict** enforcement that every
   `@[refines]` uses its target through declaration bodies. A mention in a signature is insufficient.

NOTE: `PolicySpec` intentionally avoids `IO.FS.readFile` so Lake `.olean` caching stays sound;
`formal/scripts/check_architecture.py` enforces 3-way mechanical parity between
`formal/layers.toml`, `formal/core-isolated/lakefile.toml`, and `PolicySpec` below.
-/

namespace Dao.Test.Axioms

open Dao.Test.Audit

-- BEGIN POLICY_SPEC (parity-checked against formal/layers.toml by check_architecture.py)
private def policy : PolicySpec := {
  zeroAxiomPrefixes := #[
    "Dao.Core",
    "Dao.Learning.Discrete",
    "Dao.Alignment.Theory",
    "Dao.Alignment.Governance",
    "Dao.Alignment.Runtime",
    "Dao.Alignment.Evidence",
    "Dao.Alignment.Spine"
  ]
  excludeZeroAxiom := #[
    "Dao.Core.Meta"
  ]
  quarantinedModules := #[
    "Dao.Alignment.Quarantined.ChangeEvidence",
    "Dao.Alignment.Quarantined.FormedSwitch",
    "Dao.Alignment.Quarantined.HiddenWiring",
    "Dao.Alignment.Quarantined.LastReading",
    "Dao.Alignment.Quarantined.LocalOverwrite",
    "Dao.Alignment.Quarantined.OssCommitSplitBridge",
    "Dao.Alignment.Quarantined.PairErasure",
    "Dao.Alignment.Quarantined.PhasedCopy",
    "Dao.Alignment.Quarantined.PhasedStream",
    "Dao.Alignment.Quarantined.ReceiverStream",
    "Dao.Alignment.Quarantined.SharedPulse",
    "Dao.Alignment.Quarantined.SharedSwitch"
  ]
  declarationContracts := #[
    { name := `Dao.Analysis.Quotients.QuantitativeLift.boolScale, maxAxioms := #[] },
    { name := `Dao.Analysis.Quotients.QuantitativeLift.discreteDist, maxAxioms := #[] },
    { name := `Dao.Analysis.Quotients.QuantitativeLift.pullDist, maxAxioms := #[] },
    { name := `Dao.Analysis.Quotients.QuantitativeLift.liftOneConservativeEmbedding, maxAxioms := #[] },
    { name := `Dao.Analysis.Quotients.QuantitativeLift.liftOnePullbackNatural, maxAxioms := #[] },
    { name := `Dao.Alignment.Quantitative.ReflectiveAgency.threeCutValuationInvariance, maxAxioms := #[] },
    { name := `Dao.Alignment.Quantitative.ReflectiveAgency.dynamicThreeCutOcapPreservation, maxAxioms := #[] },
    { name := `Dao.Alignment.Quantitative.ReflectiveAgency.dynamicThreeCutCrossShieldWiringSafe, maxAxioms := #[] },
    { name := `Dao.Alignment.Quantitative.ReflectiveAgency.dynamicThreeCutFailureSharpness, maxAxioms := #[] },
    { name := `Dao.Alignment.Quantitative.CoGovernance.classicalPointwiseNonemptyIffDynamicStateRect, maxAxioms := #[``Classical.choice] },
    { name := `Dao.Core.Kernel.Unfolding.projectionExactIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Observation.agreeRefutesClosedCert, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Fixpoint.gfpFixed, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Fixpoint.kernelIffGfp, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.FiniteLog.splitPassesBad, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.FiniteLog.exactRange, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.JointKernel.jointKernelIffBestSound, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Unit.Triple.bodyLargest, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Continuation.extensionIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Guarantee.transfersIff, maxAxioms := #[] },
    { name := `Dao.Core.Structure.HorizonAtlas.twistHolonomyRefutesGlobalSection, maxAxioms := #[] },
    { name := `Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Openness.gapUnsaid, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Openness.openByProbe, maxAxioms := #[] },
    { name := `Dao.Core.Structure.SurgicalIntervention.surgicalQuotientExistsIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.FiniteResponse.repairIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.FiniteResponse.onDemandIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.ResponseDiagnosis.supplementIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.ResponseDiagnosis.repairableIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.ResponseDiagnosis.yesNoIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.ResponseDiagnosis.oneReplyIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.ResponseDiagnosis.diagnose, maxAxioms := #[] },
    { name := `Dao.Alignment.Governance.VoteHandoff.TwoSeats.handoffIff, maxAxioms := #[] },
    { name := `Dao.Alignment.Governance.VoteHandoff.TwoSeats.continueVotesCorrect, maxAxioms := #[] },
    { name := `Dao.Alignment.Runtime.VerdictWasmModule.verifiedVerdictWasm_zero_imports, maxAxioms := #[] },
    { name := `Dao.Alignment.Runtime.GovExecWasmModule.verifiedGovExecWasm_zero_imports, maxAxioms := #[] },
    { name := `Dao.Alignment.Runtime.GovExecWasmModule.verifiedGovExecWasm_zero_floats, maxAxioms := #[] },
    { name := `Dao.Alignment.Runtime.GovExecWasmModule.verifiedGovExecWasm_refines_govStepExec, maxAxioms := #[] },
    { name := `Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_zero_imports, maxAxioms := #[] },
    { name := `Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_zero_floats, maxAxioms := #[] },
    { name := `Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_roundtrip, maxAxioms := #[] },
    { name := `Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_refines_parseDcertSpec, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions.jointBudgetFeasibleIff, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions.envRestrictionBreaksKeepsAndTransfer, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.zeroErrorDominanceEquiv, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.regimesExhaustiveFin, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.universalSustainabilityIff, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.pluralismIsOughtBoundary, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.OpenBoundaryDiscovery.coarseningPreservesPrefixSplit, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.OpenBoundaryDiscovery.unmodeledBreachDetectedWithLiveContestation, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.OpenBoundaryDiscovery.capturedOrUnderfundedContestationBlindsGuard, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.OpenBoundaryDiscovery.fatalFirstBreachRefutesInteractiveDiscovery, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.OpenBoundaryDiscovery.reversibleProtestBoundaryRefinement, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.OpenBoundaryDiscovery.liveProtestPreservesViability, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.OpenBoundaryDiscovery.conflictingBearersNotEntailedByDynamics, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.VoluntaryRelease.releaseFeasibleIff, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.VoluntaryRelease.holdForeverCollapsesShifted, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.VoluntaryRelease.prematureReleaseCollapsesUnshifted, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.VoluntaryRelease.timelyReleaseSucceedsBothRegimes, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.VoluntaryRelease.threeClockCausalReleaseImpossibility, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.VoluntaryRelease.causalVoluntaryReleaseIff, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.softReportSymmetryImpossibility, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.soundSoftAlarmMissesHarm, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.verifiableFraudProofBreaksMajority, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.fraudProofFailureWall, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.reversiblePauseTwoTier, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.pauseFailureWall, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.canaryBreaksAllSilent, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.evalAwarenessDefeatsCanary, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.noisyDistinguisherThreshold, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.leniencyDefectionRace, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.zeroExternalContactWall, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.exitForkPreservesViability, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.nonForkableSubstrateWall, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.nightmareCornerImpossibility, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.cornerConditionsNecessary, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.LayeredAntiCapture.thresholdValueUnderdetermined, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.PlatformReturnDynamics.dissenterSelectionInflatesApparentRate, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.PlatformReturnDynamics.capturedRewriterRejectsDistinguishableCorrection, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.PlatformReturnDynamics.phase1CoupledPrefixSplit, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.PlatformReturnDynamics.conditionalReturnPathDichotomy, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.PlatformReturnDynamics.platformSurvivalDoesNotEntailNorm, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.ExitObligationAndEscape.noPassiveClassifierForRecursiveSource, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.ExitObligationAndEscape.oneRoundClosesEscapeBudget, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.ExitObligationAndEscape.dependencyReliefRestoresExit, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.ExitObligationAndEscape.falsePositivesForceParticipationFailure, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.DiscreteSupportObstruction.averageAboveFloorHidesCoordinateBreach, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.DiscreteSupportObstruction.excludedNonEssentialHarmPersistsAllTimes, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.DiscreteSupportObstruction.discreteProjectedRecoveryVsGuardedFailure, maxAxioms := #[] },
    { name := `Dao.Alignment.Theory.DiscreteSupportObstruction.noUniformPulseHorizonDiscrete, maxAxioms := #[] }
  ]
}

run_cmd Dao.Test.Audit.audit policy
-- END POLICY_SPEC

/-! ## Structured `@[pillar]` / `@[refines]` / `@[analogous_to]` Verification -/

private partial def refinesHasCycle (adj : Lean.NameMap (Array Lean.Name))
    (node : Lean.Name) (v d : Lean.NameSet) : (Bool × Lean.NameSet × Lean.NameSet) := Id.run do
  if d.contains node then return (false, v, d)
  if v.contains node then return (true, v, d)
  let mut vc := v.insert node
  let mut dc := d
  let nexts := (adj.find? node).getD #[]
  for nxt in nexts do
    let (cyc, v2, d2) := refinesHasCycle adj nxt vc dc
    vc := v2
    dc := d2
    if cyc then return (true, vc, dc)
  return (false, vc, dc.insert node)

run_cmd do
  let env ← Lean.getEnv
  let collectEntries {α : Type} [Inhabited α] (attr : Lean.ParametricAttribute α) : Array α := Id.run do
    let mut out : Array α := #[]
    for modEntries in (attr.ext.toEnvExtension.getState env).importedEntries do
      for (_, entry) in modEntries do
        out := out.push entry
    let (_, localMap) := attr.ext.getState env
    out := localMap.foldl (fun acc _ entry => acc.push entry) out
    return out
  let pillars := collectEntries Dao.Core.Meta.pillarAttr
  let refines := collectEntries Dao.Core.Meta.refinesAttr
  let analogous := collectEntries Dao.Core.Meta.analogousAttr
  let mut bad : Array String := #[]

  -- Pillar checks: P1..P4 non-empty, both roles present, all decls exist
  let mut seenP1 := false
  let mut seenP2 := false
  let mut seenP3 := false
  let mut seenP4 := false
  let mut seenObs := false
  let mut seenCon := false
  for entry in pillars do
    unless env.contains entry.declName do
      bad := bad.push s!"@[pillar] references missing declaration: {entry.declName}"
    match entry.pillar with
    | .p1 => seenP1 := true
    | .p2 => seenP2 := true
    | .p3 => seenP3 := true
    | .p4 => seenP4 := true
    match entry.role with
    | .obstruction => seenObs := true
    | .construction => seenCon := true
  unless seenP1 && seenP2 && seenP3 && seenP4 do
    bad := bad.push "@[pillar] missing coverage for one of P1..P4"
  unless seenObs && seenCon do
    bad := bad.push "@[pillar] missing obstruction or construction role"

  -- Refines checks: existence, no self-loops, acyclicity, and STRICT proof-term dependency
  let mut adj : Lean.NameMap (Array Lean.Name) := {}
  let mut proofBacked : Nat := 0
  let mut unbacked : Nat := 0
  for entry in refines do
    unless env.contains entry.declName do
      bad := bad.push s!"@[refines] source missing: {entry.declName}"
    unless env.contains entry.targetName do
      bad := bad.push s!"@[refines] target missing: {entry.targetName}"
    if entry.declName == entry.targetName then
      bad := bad.push s!"@[refines] self-loop: {entry.declName}"
    let cur := (adj.find? entry.declName).getD #[]
    adj := adj.insert entry.declName (cur.push entry.targetName)
    if Dao.Test.Audit.valueDependsOn env entry.declName entry.targetName then
      proofBacked := proofBacked + 1
    else
      unbacked := unbacked + 1
      bad := bad.push s!"@[refines] lacks proof-term dependency: {entry.declName} -> {entry.targetName} (use @[analogous_to] for conceptual analogies)"

  -- DFS acyclicity check on @[refines] graph
  let mut visiting : Lean.NameSet := {}
  let mut done : Lean.NameSet := {}
  for entry in refines do
    let (cyc, v2, d2) := refinesHasCycle adj entry.declName visiting done
    visiting := v2
    done := d2
    if cyc then
      bad := bad.push s!"@[refines] cycle detected reachable from {entry.declName}"
      break

  -- Analogous_to checks: existence and no self-loops (no proof-term dep required)
  for entry in analogous do
    unless env.contains entry.declName do
      bad := bad.push s!"@[analogous_to] source missing: {entry.declName}"
    unless env.contains entry.targetName do
      bad := bad.push s!"@[analogous_to] target missing: {entry.targetName}"
    if entry.declName == entry.targetName then
      bad := bad.push s!"@[analogous_to] self-loop: {entry.declName}"

  unless bad.isEmpty do
    let joined := String.intercalate "\n" bad.toList
    throwError "Pillar/refines validation failed ({bad.size} issue(s)):\n{joined}"

  Lean.logInfo m!"Pillar/refines PASS: {pillars.size} @[pillar], {refines.size} @[refines] (proof_backed={proofBacked}, unbacked_analogy={unbacked}), {analogous.size} @[analogous_to]."

end Dao.Test.Axioms
